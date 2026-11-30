"""Verify the Lu–Wang source integral for the planted-block exponent 0.52935."""

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from urllib.request import urlopen


COMMIT = "5ec98f470c43be747ea638f796d1494f9b4c0177"
URL = (
    "https://raw.githubusercontent.com/sichen-wang/diagonal-ramsey-numbers/"
    f"{COMMIT}/data/source.json"
)
SHA256 = "f3e4a4eaf3f778ae125466eb6d47647a38fd38430fdcdffe8c5f774f9718c08c"
BLOCK_EXPONENT = Fraction(52935, 100000)
CUTOFF = Fraction(33, 250)


def round_up(value, scale):
    """Round a rational toward positive infinity to a multiple of 1/scale."""
    return Fraction(-((-value.numerator * scale) // value.denominator), scale)


def log_bounds(value):
    """Enclose log(value) by the odd-power series in (value-1)/(value+1)."""
    if value <= 0:
        raise ValueError("a logarithm needs a positive argument")
    ratio = (value - 1) / (value + 1)
    partial = sum(
        2 * ratio ** (2 * j + 1) / (2 * j + 1) for j in range(120)
    )
    tail = 2 * abs(ratio) ** 241 / (241 * (1 - ratio**2))
    return partial - tail, partial + tail


def correction_bound(nodes, values, derivatives, cutoff=CUTOFF):
    total = Fraction(0)
    cells = 0
    for i, (left, right) in enumerate(zip(nodes, nodes[1:])):
        if left >= cutoff:
            break
        width = right - left
        upper = max(
            values[i],
            values[i] + width * derivatives[i] / 3,
            values[i + 1] - width * derivatives[i + 1] / 3,
            values[i + 1],
        )
        if upper >= 0:
            raise ValueError(f"cell {i} does not have negative Bernstein controls")
        end = min(right, cutoff)
        exp_lower = 1 - end + end**2 / 2 - end**3 / 6
        total += round_up(upper * exp_lower * (end**2 - left**2) / 2, 10**13)
        cells += 1
    return cells, total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("source", nargs="?", type=Path, help="local data/source.json")
    inputs.add_argument("--fetch", action="store_true", help="read the pinned GitHub file")
    args = parser.parse_args()
    if args.fetch:
        with urlopen(URL, timeout=30) as response:
            raw = response.read()
    else:
        raw = args.source.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != SHA256:
        raise ValueError(f"unexpected source SHA-256 {digest}")
    profile = json.loads(raw)
    nodes, values, derivatives = (
        list(map(Fraction, profile[key])) for key in ("nodes", "values", "derivatives")
    )
    if not (
        len(nodes) == len(values) == len(derivatives) == 2280
        and nodes[0] == 0 and nodes[-1] == 1
        and all(left < right for left, right in zip(nodes, nodes[1:]))
    ):
        raise ValueError("invalid cubic partition")
    ln2_lower, _ = log_bounds(Fraction(2))
    if not (values[-1] > Fraction(-1, 2) and ln2_lower > Fraction(1, 2)):
        raise ValueError("unable to certify f(1) > log(2)")
    cells, correction = correction_bound(nodes, values, derivatives)
    _, log_one_plus_upper = log_bounds(1 + CUTOFF)
    log_cutoff_lower, _ = log_bounds(CUTOFF)
    entropy = (
        (1 + CUTOFF) ** 2 * log_one_plus_upper
        - CUTOFF**2 * log_cutoff_lower - CUTOFF
    ) / 2
    if entropy + correction <= 0:
        raise ValueError("unexpected sign in the division by log(2)")
    upper = (1 - CUTOFF) * BLOCK_EXPONENT + (entropy + correction) / ln2_lower
    certified = round_up(upper, 10**12)
    if not certified < Fraction(499995, 10**6):
        raise ValueError("required strict integral estimate was not verified")
    print(f"Source SHA-256 {digest}")
    print(f"Integrated {cells} cells, correction upper bound {correction}")
    print(f"I(0.52935) <= {certified} < 0.499995 < 1/2")


if __name__ == "__main__":
    main()
