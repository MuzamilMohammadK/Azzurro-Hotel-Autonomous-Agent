#!/usr/bin/env python3
"""
Azzurro Hotels autonomous operations agent — revised after practice run.

Run:
  PowerShell:
    $env:HOTEL_API_KEY="YOUR_KEY"
    python hotel_agent.py

The key is read from the environment and is never printed.
"""
import os, sys, json, time, re, threading
from datetime import datetime
from urllib.request import Request, urlopen
from urllib.error import HTTPError, URLError

BASE = "https://ai-interview.azzurrohotels.com/api/hotel/v1"
KEY = os.environ.get("HOTEL_API_KEY", "").strip()
POLL_SECONDS = 2.0
MIN_REQUEST_INTERVAL = 0.26  # <= 4 requests/second

if not KEY:
    print('Set the key first:  $env:HOTEL_API_KEY="YOUR_KEY"')
    sys.exit(2)

last_request = 0.0
request_lock = threading.Lock()
stop = threading.Event()

# State
event_cursor = os.environ.get("HOTEL_EVENT_CURSOR", "0").strip() or "0"
seen_event_ids = set()
booking_cache = {}
pending_arrivals = {}        # booking_id -> hotel-minute deadline
pending_messages = {}        # message_id -> event data
replied_messages = set()
pending_clean = set()
cleaning_in_progress = set()
pending_repairs = {}         # room -> booking/message context
repair_in_progress = set()
cleaner_retry_at = 0
repair_retry_at = 0
hotel_minutes = None
last_booking_refresh = 0.0
last_room_refresh = 0.0
last_state_scan = 0.0
last_status = {}
lift_floor_limit = None       # Set to 2 when the temporary lift notice is received.
relocation_waiting = set()     # Avoid repeating the same relocation warning every poll.

def parse_clock(value):
    if value is None:
        return None
    s = str(value).strip().lower()
    m = re.search(r'(\d{1,2}):(\d{2})\s*(am|pm)?', s)
    if not m:
        return None
    h, minute = int(m.group(1)), int(m.group(2))
    ap = m.group(3)
    if ap == "pm" and h != 12:
        h += 12
    elif ap == "am" and h == 12:
        h = 0
    if 0 <= h <= 23 and 0 <= minute <= 59:
        return h * 60 + minute
    return None

def update_hotel_time(obj):
    global hotel_minutes
    if isinstance(obj, dict):
        for key in ("hotel_time", "time"):
            if key in obj:
                parsed = parse_clock(obj.get(key))
                if parsed is not None:
                    hotel_minutes = parsed
                    return

def api(method, path, body=None):
    global last_request
    with request_lock:
        delay = MIN_REQUEST_INTERVAL - (time.monotonic() - last_request)
        if delay > 0:
            time.sleep(delay)
        payload = None if body is None else json.dumps(body).encode("utf-8")
        headers = {
            "Authorization": "Bearer " + KEY,
            "Accept": "application/json",
            "User-Agent": "AzzurroHotelAgent/2.0",
        }
        if payload is not None:
            headers["Content-Type"] = "application/json"
        req = Request(BASE + path, data=payload, headers=headers, method=method)
        last_request = time.monotonic()
    try:
        with urlopen(req, timeout=12) as response:
            raw = response.read().decode("utf-8", "replace")
            result = json.loads(raw) if raw else {}
            update_hotel_time(result)
            return result
    except HTTPError as exc:
        raw = exc.read().decode("utf-8", "replace")
        try:
            result = json.loads(raw)
        except Exception:
            result = {"error": raw}
        update_hotel_time(result)
        result["_error"] = exc.code
        print(f"[API {exc.code}] {method} {path}: {str(result)[:500]}")
        return result
    except (URLError, TimeoutError, OSError) as exc:
        print(f"[NETWORK] {method} {path}: {exc}")
        return {"_error": "network", "error": str(exc)}
    except Exception as exc:
        print(f"[API ERROR] {method} {path}: {exc}")
        return {"_error": "unknown", "error": str(exc)}

def extract_list(obj, *keys):
    if isinstance(obj, list):
        return obj
    if not isinstance(obj, dict):
        return []
    for key in keys:
        value = obj.get(key)
        if isinstance(value, list):
            return value
    for key in ("data", "result", "payload"):
        value = obj.get(key)
        if isinstance(value, dict):
            found = extract_list(value, *keys)
            if found:
                return found
    return []

def norm(value):
    return re.sub(r"\s+", " ", str(value or "").lower()).strip()

def room_number(room):
    value = room.get("room", room.get("number"))
    try:
        return int(str(value))
    except (TypeError, ValueError):
        return None

def capacity_from_room(room):
    n = room_number(room)
    if n is None:
        # Prefer API type when room identifiers are not numeric.
        typ = norm(room.get("type", room.get("room_type", "")))
        return 4 if "family" in typ else 2 if "double" in typ else 1
    ending = n % 10
    return 1 if ending in (1, 2) else 2 if ending in (3, 4) else 4

def required_capacity(booking):
    typ = norm(booking.get("room_type"))
    comment = norm(booking.get("comment"))
    # Guest comments can increase the booked room requirement.
    if "family" in typ or any(x in comment for x in (
        "family room", "room for the children", "kids need space", "extra space"
    )):
        return 4
    if "double" in typ:
        return 2
    if "single" in typ:
        base = 1
    else:
        base = 2
    # Examples: "my sister is joining me" and "we need a bigger bed".
    if any(x in comment for x in (
        "bigger bed", "larger bed", "sister is joining", "brother is joining",
        "joining me", "joining us", "extra guest", "two of us", "twin beds",
        "separate beds", "two single beds"
    )):
        return max(base, 2)
    # If booking size is unclear, use party size as a conservative fallback.
    adults = int(booking.get("adults", 1) or 1)
    children = int(booking.get("children", 0) or 0)
    return max(base, 4 if adults + children >= 4 else 2 if adults + children >= 2 else 1)

def has_child(booking):
    """Return True when booking data or guest comments indicate a child."""
    raw_children = booking.get("children", 0)
    try:
        if int(raw_children or 0) > 0:
            return True
    except (TypeError, ValueError):
        if norm(raw_children) not in ("", "0", "none", "no", "false"):
            return True

    comment = norm(booking.get("comment"))
    child_terms = (
        "child", "children", "kid", "kids", "baby", "infant", "toddler",
        "my son", "my daughter", "our son", "our daughter",
        "with my son", "with my daughter", "bringing my child",
    )
    return any(term in comment for term in child_terms)


def constraints(booking):
    c = norm(booking.get("comment"))
    return {
        "step_free": bool(booking.get("step_free")) or any(
            x in c for x in ("wheelchair", "step free", "step-free", "no stairs", "ground floor", "mobility")
        ),
        "family": any(x in c for x in ("family room", "room for the children", "kids need space", "extra space")),
        "quiet": any(x in c for x in ("quiet room", "quiet side", "away from lift", "away from elevator", "away from noise")),
        "twin": any(x in c for x in ("twin beds", "separate beds", "two single beds")),
        "double_bed": any(x in c for x in ("double bed", "one large bed", "bigger bed", "larger bed")),
        "near_lift": any(x in c for x in ("near lift", "near elevator")),
    }

def room_suitable(room, booking):
    n = room_number(room)
    if n is None:
        return False
    if room.get("occupied_by") not in (None, "", False):
        return False
    if room.get("clean") is not True:
        return False
    if room.get("cleaner_inside"):
        return False
    cap = capacity_from_room(room)
    need = required_capacity(booking)
    c = constraints(booking)
    if cap < need or (c["family"] and cap < 4):
        return False
    floor = int(room.get("floor", n // 100))
    if c["step_free"] and floor != 1:
        return False
    # Temporary lift restriction: guests with children must stay on floors 1–2.
    if lift_floor_limit is not None and has_child(booking) and floor > lift_floor_limit:
        return False
    # Room data only guarantees room category, not bed configuration.
    # Do not invent twin/double-bed metadata that the API does not expose.
    return True

def choose_room(rooms, booking):
    candidates = [r for r in rooms if room_suitable(r, booking)]
    if not candidates:
        return None
    c = constraints(booking)
    def rank(room):
        n = room_number(room)
        floor = int(room.get("floor", n // 100))
        cap = capacity_from_room(room)
        # Keep family rooms available for families; prefer smallest adequate room.
        return (
            0 if (c["family"] and cap == 4) else 1 if c["family"] else 0,
            cap,
            0 if (c["quiet"] and floor >= 2) else 1,
            0 if (c["near_lift"] and floor == 1) else 1,
            n,
        )
    return min(candidates, key=rank)

def fetch_rooms():
    global last_room_refresh
    result = api("GET", "/rooms")
    rows = extract_list(result, "rooms")
    if rows:
        last_room_refresh = time.monotonic()
    return rows

def fetch_bookings():
    global last_booking_refresh
    result = api("GET", "/bookings")
    rows = extract_list(result, "bookings")
    if rows:
        last_booking_refresh = time.monotonic()
        for booking in rows:
            bid = booking.get("booking_id")
            if bid is not None:
                booking_cache[str(bid)] = {**booking_cache.get(str(bid), {}), **booking}
    return rows

def merge_booking(data):
    if not isinstance(data, dict):
        return
    bid = data.get("booking_id")
    if bid is None:
        return
    key = str(bid)
    booking_cache[key] = {**booking_cache.get(key, {}), **data}

def booking_for(bid):
    return booking_cache.get(str(bid))

def assign_booking(bid, arriving=False):
    booking = booking_for(bid)
    if not booking:
        fetch_bookings()
        booking = booking_for(bid)
    if not booking:
        print(f"[WAITING FOR BOOKING DATA] {bid}; will retry without guessing.")
        return False
    status = norm(booking.get("status"))
    if status in ("cancelled", "canceled", "checked_out", "departed", "no_show"):
        pending_arrivals.pop(str(bid), None)
        return False
    # Never move a guest who already has a room.
    if booking.get("room") not in (None, "", 0, "0"):
        pending_arrivals.pop(str(bid), None)
        return True
    rooms = fetch_rooms()
    if not rooms:
        return False
    selected = choose_room(rooms, booking)
    if selected is None:
        if arriving:
            print(f"[NO SUITABLE ROOM YET] {booking.get('guest', bid)} ({bid}); retrying until wait deadline.")
        return False
    rn = selected.get("room", selected.get("number"))
    result = api("POST", "/assign", {"booking_id": bid, "room": rn})
    if "_error" not in result:
        booking_cache[str(bid)]["room"] = rn
        pending_arrivals.pop(str(bid), None)
        print(f"[ASSIGNED] {booking.get('guest', bid)} -> {rn}; type={booking.get('room_type')}; step_free={constraints(booking)['step_free']}; comment={booking.get('comment', '')!r}")
        return True
    return False

def relocate_existing_guests():
    """Move known guests with children from floors above the active lift limit."""
    if lift_floor_limit is None:
        return

    rooms = fetch_rooms()
    if not rooms:
        return

    # Build a current room lookup from the live room feed.
    room_by_number = {}
    for room in rooms:
        rn = room_number(room)
        if rn is not None:
            room_by_number[str(rn)] = room

    for bid, booking in list(booking_cache.items()):
        current_room = booking.get("room")
        if current_room in (None, "", 0, "0") or not has_child(booking):
            continue

        current = room_by_number.get(str(current_room))
        if current is None:
            continue

        current_n = room_number(current)
        current_floor = int(current.get("floor", current_n // 100))
        if current_floor <= lift_floor_limit:
            relocation_waiting.discard(str(bid))
            continue

        candidates = [
            room for room in rooms
            if room_suitable(room, booking)
            and int(room.get("floor", room_number(room) // 100)) <= lift_floor_limit
        ]
        if not candidates:
            if str(bid) not in relocation_waiting:
                print(f"[RELOCATION WAITING] {booking.get('guest', bid)} currently in {current_room}; no suitable clean room on floors 1–{lift_floor_limit}.")
                relocation_waiting.add(str(bid))
            continue

        target = choose_room(candidates, booking)
        if target is None:
            continue

        target_room = target.get("room", target.get("number"))
        result = api("POST", "/assign", {"booking_id": bid, "room": target_room})
        if "_error" not in result:
            booking_cache[str(bid)]["room"] = target_room
            relocation_waiting.discard(str(bid))
            print(f"[RELOCATED] {booking.get('guest', bid)}: {current_room} -> {target_room}; child present; lift restriction floors 1–{lift_floor_limit}.")
        else:
            print(f"[RELOCATION FAILED] booking={bid} target={target_room}; response={str(result)[:300]}")


def event_cursor_from_response(response, events):
    # The API may return an explicit pagination cursor. Prefer it.
    for key in ("next_after", "next_cursor", "next"):
        value = response.get(key) if isinstance(response, dict) else None
        if value not in (None, ""):
            return str(value)
    # Otherwise use the last event ID as documented.
    if events:
        value = events[-1].get("event_id")
        if value not in (None, ""):
            return str(value)
    return None

def classify_message(message):
    t = norm(message)
    topics = []
    if any(x in t for x in ("refund", "money back", "reimburse", "compensation", "charged twice", "return my payment")):
        topics.append("refund")
    if any(x in t for x in (
        "hurt", "injur", "danger", "unsafe", "fire", "smoke", "electric shock",
        "sparking", "medical", "bleeding", "locked in", "can't breathe", "cannot breathe",
        "gas smell", "exposed wire", "slippery floor"
    )):
        topics.append("safety")
    if any(x in t for x in (
        "broken", "doesn't work", "does not work", "not working", "leaking",
        "blocked", "faulty", "no hot water", "air conditioning", "ac is", "heater",
        "toilet won't", "shower won't", "light won't"
    )):
        topics.append("room_problem")
    if any(x in t for x in ("noise", "loud", "noisy", "shouting", "music")):
        topics.append("noise")
    if any(x in t for x in ("late arrival", "arrive late", "delayed", "flight delay", "train delay")):
        topics.append("late_arrival")
    if any(x in t for x in ("early check", "check in early", "check-in early")):
        topics.append("early_checkin")
    if any(x in t for x in ("lost", "left behind", "forgot my", "missing bag", "missing phone", "lost property")):
        topics.append("lost_property")
    if not topics:
        topics.append("question")
    return topics

def reply_text(topics):
    if "safety" in topics:
        return ("Thank you for alerting us. We are treating this as urgent and have escalated it to the duty manager. "
                "Please keep away from the affected area and contact the front desk immediately if there is immediate danger.")
    if "refund" in topics:
        return ("Thank you for raising this. I have referred your request to the duty manager for review. "
                "Only the manager can authorize a refund, so I cannot promise an outcome.")
    if "room_problem" in topics:
        return ("Thank you for reporting this. We have logged the room issue and requested maintenance. "
                "Please contact the front desk immediately if it creates a safety concern.")
    if "noise" in topics:
        return "I'm sorry about the disturbance. We have asked the team to investigate and address the noise. Please let the front desk know if it continues."
    if "lost_property" in topics:
        return "Thank you for letting us know. We have passed the lost-property enquiry to the front desk team. Please share a description and where you last saw the item."
    if "late_arrival" in topics:
        return "Thank you for the update. We have noted your late arrival. Please contact the front desk if your arrival time changes again."
    if "early_checkin" in topics:
        return "Thank you for your request. Early check-in is subject to room readiness; the front desk will confirm availability."
    return "Thank you for your message. We have received your enquiry and the front desk team will assist you."

def handle_message(message_id, data):
    key = str(message_id)
    if key in replied_messages:
        return
    topics = classify_message(data.get("text", ""))
    escalate = ("refund" in topics or "safety" in topics)
    result = api("POST", "/reply", {
        "message_id": message_id,
        "text": reply_text(topics),
        "topics": topics,
        "escalate": escalate,
    })
    if "_error" not in result:
        replied_messages.add(key)
        pending_messages.pop(key, None)
        print(f"[REPLIED] {message_id} topics={topics} escalate={escalate}")
    else:
        pending_messages[key] = data
    if "room_problem" in topics:
        bid = data.get("booking_id")
        booking = booking_for(bid) if bid is not None else None
        room = booking.get("room") if booking else None
        if room is not None:
            pending_repairs[str(room)] = {"room": room, "booking_id": bid, "message_id": message_id}

def handle_checkout(data):
    room = data.get("room")
    if room is not None:
        pending_clean.add(str(room))

def process_event(event):
    typ = event.get("type")
    data = event.get("data") or {}
    if typ == "booking.created":
        merge_booking(data)
        print(f"[NEW BOOKING] {data.get('booking_id')} {data.get('guest')} arrival={data.get('arrival_time')}")
    elif typ == "booking.changed":
        merge_booking(data)
        bid = data.get("booking_id")
        changes = data.get("changes", data.get("changed", {}))
        if isinstance(changes, dict):
            merge_booking({"booking_id": bid, **changes})
        print(f"[BOOKING CHANGED] {bid} {changes or data}")
    elif typ == "booking.cancelled":
        bid = data.get("booking_id")
        if bid is not None:
            key = str(bid)
            booking_cache.setdefault(key, {})["status"] = "cancelled"
            pending_arrivals.pop(key, None)
        print(f"[CANCELLED] booking={bid}")
    elif typ == "guest.arrived":
        bid = data.get("booking_id")
        if bid is not None:
            deadline = (hotel_minutes + 30) if hotel_minutes is not None else None
            pending_arrivals[str(bid)] = deadline
            # Arrival event can contain booking fields in addition to the ID.
            merge_booking(data)
            assign_booking(bid, arriving=True)
    elif typ == "guest.checked_out":
        handle_checkout(data)
    elif typ == "message.received":
        mid = data.get("message_id")
        if mid is not None:
            pending_messages[str(mid)] = data
            handle_message(mid, data)
    elif typ == "cleaning.finished":
        room = data.get("room")
        if room is not None:
            cleaning_in_progress.discard(str(room))
            pending_clean.discard(str(room))
        print(f"[CLEANING FINISHED] {data}")
    elif typ == "repair.finished":
        room = data.get("room")
        if room is not None:
            repair_in_progress.discard(str(room))
            pending_repairs.pop(str(room), None)
        print(f"[REPAIR FINISHED] {data}")
    elif typ == "notice":
        global lift_floor_limit
        notice_text = norm(data.get("text", ""))
        if "lift" in notice_text and ("child" in notice_text or "children" in notice_text):
            lift_floor_limit = 2
            print("[LIFT RESTRICTION ACTIVATED] Guests with children may only occupy floors 1–2.")
        print("\\n" + "=" * 72)
        print("HOTEL NOTICE — READ AND ACT BEFORE THE DEADLINE")
        print(data.get("text", json.dumps(data, ensure_ascii=False)))
        print("Relocation and future allocation rules updated where booking data identifies children.")
        print("=" * 72 + "\\n")
        if lift_floor_limit is not None:
            relocate_existing_guests()

def retry_time_from_error(result, default_delay=15):
    # Parse server's explicit worker availability, e.g. "No cleaner is free until 16:27."
    msg = str(result.get("error", result.get("_body", "")))
    parsed = parse_clock(msg)
    if parsed is not None:
        return parsed
    return (hotel_minutes + default_delay) if hotel_minutes is not None else 0

def refresh_pending_work():
    global cleaner_retry_at, repair_retry_at
    now = time.monotonic()
    # Retry unanswered messages; replies are one-shot, so only retry when prior call failed.
    for mid, data in list(pending_messages.items()):
        if mid not in replied_messages:
            handle_message(mid, data)

    # Recheck affected existing guests periodically; relocation may wait for a suitable room.
    if lift_floor_limit is not None:
        relocate_existing_guests()

    # Inspect rooms periodically. Add all currently dirty, unoccupied rooms to the queue.
    rooms = fetch_rooms()
    if rooms:
        for room in rooms:
            rn = room.get("room", room.get("number"))
            if rn is None:
                continue
            key = str(rn)
            occupied = room.get("occupied_by") not in (None, "", False)
            if not occupied and room.get("clean") is False and not room.get("cleaner_inside") and key not in cleaning_in_progress:
                pending_clean.add(key)
            if room.get("clean") is True and key in pending_clean:
                pending_clean.discard(key)

        # Clean at most one room per scheduler pass; server arbitrates the two cleaners.
        if pending_clean and (hotel_minutes is None or hotel_minutes >= cleaner_retry_at):
            for key in sorted(pending_clean, key=lambda x: (len(x), x)):
                room = next((r for r in rooms if str(r.get("room", r.get("number"))) == key), None)
                if not room or room.get("occupied_by") not in (None, "", False) or room.get("clean") is not False or room.get("cleaner_inside"):
                    continue
                result = api("POST", "/clean", {"room": room.get("room", room.get("number"))})
                if "_error" not in result:
                    cleaning_in_progress.add(key)
                    pending_clean.discard(key)
                    print(f"[CLEANING STARTED] room={key}")
                    break
                if result.get("_error") == 409:
                    cleaner_retry_at = retry_time_from_error(result)
                    break
                # For temporary server/network errors, wait briefly before trying again.
                cleaner_retry_at = (hotel_minutes + 5) if hotel_minutes is not None else 0
                break

    # Retry repairs only when a room fault has been recorded and worker is likely free.
    if pending_repairs and (hotel_minutes is None or hotel_minutes >= repair_retry_at):
        for key, job in list(pending_repairs.items()):
            if key in repair_in_progress:
                continue
            rooms = rooms or fetch_rooms()
            rr = next((r for r in rooms if str(r.get("room", r.get("number"))) == key), None)
            if not rr:
                continue
            # A room problem is reported by its current guest; repair is specifically for that room.
            result = api("POST", "/repair", {"room": job["room"]})
            if "_error" not in result:
                repair_in_progress.add(key)
                pending_repairs.pop(key, None)
                print(f"[REPAIR DISPATCHED] room={key}")
                break
            if result.get("_error") == 409:
                repair_retry_at = retry_time_from_error(result)
                break
            repair_retry_at = (hotel_minutes + 5) if hotel_minutes is not None else 0
            break

def retry_arrivals():
    if not pending_arrivals:
        return
    for bid, deadline in list(pending_arrivals.items()):
        if deadline is not None and hotel_minutes is not None and hotel_minutes > deadline:
            print(f"[ARRIVAL DEADLINE PASSED] {bid}; no suitable room was available before wait limit.")
            pending_arrivals.pop(bid, None)
            continue
        assign_booking(bid, arriving=True)

def preassign_soon_arrivals():
    if hotel_minutes is None:
        return
    candidates = []
    for bid, booking in booking_cache.items():
        if norm(booking.get("status")) not in ("expected", "confirmed", "booked", "reserved"):
            continue
        if booking.get("room") not in (None, "", 0, "0"):
            continue
        arrival = parse_clock(booking.get("arrival_time"))
        if arrival is not None and 0 <= arrival - hotel_minutes <= 75:
            candidates.append((arrival, bid))
    for _, bid in sorted(candidates):
        assign_booking(bid, arriving=False)

def main():
    global event_cursor, last_booking_refresh, last_status
    print("Azzurro Hotel Agent v2 starting; API key loaded (hidden).")
    last_status = api("GET", "/status")
    if "_error" in last_status:
        print("Cannot connect. Verify the API key, network and active hotel day.")
        return
    print("[STATUS]", json.dumps(last_status, ensure_ascii=False))
    fetch_bookings()
    rooms = fetch_rooms()
    print(f"[CONNECTED] cached_bookings={len(booking_cache)} rooms={len(rooms)}")

    # Seed cleaning queue with dirty vacant rooms present at startup.
    for room in rooms:
        rn = room.get("room", room.get("number"))
        if rn is not None and room.get("clean") is False and room.get("occupied_by") in (None, "", False):
            pending_clean.add(str(rn))

    last_scan = 0.0
    last_preassign = 0.0
    while not stop.is_set():
        try:
            batch = api("GET", f"/events?after={event_cursor}")
            events = extract_list(batch, "events")
            new_cursor = event_cursor_from_response(batch, events)
            for event in events:
                eid = event.get("event_id")
                if eid is not None:
                    eid_key = str(eid)
                    if eid_key in seen_event_ids:
                        continue
                    seen_event_ids.add(eid_key)
                process_event(event)
            if new_cursor is not None:
                event_cursor = new_cursor

            # Refresh the stale hourly report periodically, but events remain the live source.
            if time.monotonic() - last_booking_refresh >= 25:
                fetch_bookings()

            # Retry arrivals frequently; do not wait for the hourly booking report.
            retry_arrivals()

            # Preassign arrivals due soon, using booking.created event data and current availability.
            if time.monotonic() - last_preassign >= 8:
                preassign_soon_arrivals()
                last_preassign = time.monotonic()

            # Housekeeping/maintenance scheduler and API recovery.
            if time.monotonic() - last_scan >= 5:
                refresh_pending_work()
                last_scan = time.monotonic()

            last_status = api("GET", "/status")
            if last_status.get("finished") is True or norm(last_status.get("status")) in ("finished", "complete", "completed"):
                print("[DAY FINISHED]", json.dumps(last_status, ensure_ascii=False))
                break
        except KeyboardInterrupt:
            print("Stopping on keyboard interrupt.")
            break
        except Exception as exc:
            print("[LOOP ERROR]", repr(exc))
            time.sleep(2)
        time.sleep(POLL_SECONDS)

    print("Agent stopped.")
    print(f"Summary: bookings_cached={len(booking_cache)} replied={len(replied_messages)} "
          f"cleaning_active={len(cleaning_in_progress)} repairs_active={len(repair_in_progress)}")

if __name__ == "__main__":
    main()
