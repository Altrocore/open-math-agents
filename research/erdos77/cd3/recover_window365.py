"""Recover the 365-fold window from the certified 300-fold schedule.

First verify the original 300-fold row and the improved diagonal bank.
This script checks the changed prefix and the added integral interval.
"""

from fractions import Fraction as Q
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))
import verify_nested as nested
from verify_window365 import BASE, check_new_integral_interval, check_prefix


HOST = Q("1.24721611")
PREFIX = (
    ("0.000003350", "0.500009001", "added", 475),
    ("0.00004479", "0.500049001", "added", 478),
    ("0.000055", "0.499999001", "added", 381),
)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked.")
    data = json.loads((HERE / "nested.json").read_text())
    improved = json.loads((HERE / "improved_diagonal.json").read_text())
    old, = (row for row in data["scenarios"] if row["factor"] == 300)
    assert Q(old["a"]) < HOST < Q(improved["diagonal"]["exponent"])
    assert BASE < Q(old["base"])
    nested.bank = {"added": [entry["profile"] for entry in data["profiles"]]}
    heights = check_prefix(old, HOST, PREFIX)
    quadratics = check_new_integral_interval([*PREFIX, *old["rows"][1:]])
    print(f"Recovered 365-fold window with {heights} height checks and {quadratics} quadratic checks.")


if __name__ == "__main__":
    main()
