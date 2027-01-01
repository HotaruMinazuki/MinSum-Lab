"""Exhaustive shift splits and exact offline checks for seven files."""

from argparse import ArgumentParser
import json
from pathlib import Path

from .check_six_slots import audit_layers
from .seven_envelopes import check_top, verify
from .seven_slots import SevenSlots, cap, parameters


def audit():
    check_top()
    lv = parameters()
    stats = audit_layers(lv, cap, SevenSlots)
    cert = {str(k): verify(k) for k in range(3, 7)}
    return dict(counts=stats, bound=str(lv[7].cost), envelopes=cert)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    p = ArgumentParser()
    p.add_argument("--save", action="store_true")
    data = audit()
    path = Path(__file__).with_name("logs") / "seven_slots.json"
    if p.parse_args().save:
        path.write_text(
            json.dumps(data, sort_keys=True, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    else:
        assert data == json.loads(path.read_text(encoding="utf8"))
    print(data)
