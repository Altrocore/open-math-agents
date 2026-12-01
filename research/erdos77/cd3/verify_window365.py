"""Verify the 365-fold extension of the accepted 300-fold CD3 schedule.

The three replacement cells and the additional integral interval are checked
in exact rational arithmetic. Run verify_nested.py for the underlying bank
and the unchanged part of the 300-fold schedule.
"""

from fractions import Fraction as Q
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))
import verify_nested as nested


HOST = Q("1.24721615")
BASE = Q("1.4142136")
FIRST_OLD_END = Q("0.000055")
PREFIX = (
    ("0.0000034", "0.500009001", "added", 475),
    ("0.000045", "0.500049001", "added", 478),
    ("0.000055", "0.499999001", "added", 381),
)


def check_prefix(old, host=HOST, prefix=PREFIX):
    old_end, old_density, _, _ = old["rows"][0]
    assert Q(old_end) == FIRST_OLD_END
    assert host > Q(old["a"])
    height = host
    left = Q(0)
    checked = 0
    for end, probability, kind, index in prefix:
        right, q = Q(end), Q(probability)
        assert left < right and 0 < q <= Q(old_density) < 1
        upper_cost = nested.log_interval(1 / q)[1]
        for x, bound in nested.witness_knots(kind, index, left, right, q):
            assert bound + Q(1, 10**10) < height - upper_cost * (x - left)
            checked += 1
        height -= upper_cost * (right - left)
        left = right
    assert left == FIRST_OLD_END
    old_height = Q(old["a"]) - left * nested.log_interval(1 / Q(old_density))[0]
    assert height > old_height
    return checked


def check_new_integral_interval(rows):
    first, last = Q(1, 365), Q(1, 300)
    assert BASE**2 > 2
    gain = nested.log_interval(BASE**2 / 2)[1] / 2
    left = area = integrated = Q(0)
    margins = []
    for end, probability, *_ in rows:
        right, q = Q(end), Q(probability)
        assert left < right and 0 < q < 1
        lower_cost = nested.log_interval(1 / (2 * q))[0]
        width = right - left
        if right >= first and left <= last:
            low, high = max(Q(0), first - left), min(width, last - left)
            points = [low, high]
            curvature = lower_cost - 2 * gain
            if curvature > 0:
                stationary = (2 * left * gain - integrated) / curvature
                if low < stationary < high:
                    points.append(stationary)
            margins.extend(
                area + integrated * x + lower_cost * x**2 / 2 - gain * (left + x)**2
                for x in points
            )
        area += width * integrated + lower_cost * width**2 / 2
        integrated += width * lower_cost
        left = right
        if left >= last:
            break
    assert left >= last and margins
    assert min(margins) > Q("6.72e-14")
    return len(margins)


def main():
    data = json.loads((HERE / "nested.json").read_text())
    old, = (scenario for scenario in data["scenarios"] if scenario["factor"] == 300)
    assert BASE < Q(old["base"])
    nested.bank = {"added": [entry["profile"] for entry in data["profiles"]]}
    heights = check_prefix(old)
    quadratics = check_new_integral_interval([*PREFIX, *old["rows"][1:]])
    print(f"365-fold window verified with {heights} height checks and {quadratics} quadratic checks.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O so certificate assertions are checked")
    main()
