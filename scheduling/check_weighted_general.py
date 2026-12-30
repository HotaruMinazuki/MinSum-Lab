"""Run the strong-model checks using the weighted joint screen."""
import json
import sys
sys.dont_write_bytecode = True
from check_general_strong import check
from general_strong import Weighted


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    assert Weighted.factor < 16
    print(json.dumps(check(policy=Weighted),indent=2))
