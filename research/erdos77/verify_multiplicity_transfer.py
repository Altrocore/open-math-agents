"""Certify the two conditional Ramsey bases in MULTIPLICITY_TRANSFER.md."""

import argparse
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path
from urllib.request import urlopen

from verify_block_profile import SHA256, URL, correction_bound, log_bounds, round_up


def integral_bound(cutoff, correction):
    """Enclose the integral of the base-two off-diagonal upper profile."""
    _, upper_at_one_plus = log_bounds(1 + cutoff)
    lower_at_cutoff, _ = log_bounds(cutoff)
    lower_ln2, _ = log_bounds(F(2))
    numerator = (
        (1 + cutoff)**2 * upper_at_one_plus
        - cutoff**2 * lower_at_cutoff - cutoff
    ) / 2 + correction
    assert numerator > 0
    return round_up(numerator / lower_ln2, 10**12)


def exclude(cutoff, exponent, density_exponent, correction):
    """Check the quadratic profile bound fails for every C >= exponent."""
    integral = integral_bound(cutoff, correction)
    factor = 4 * density_exponent
    rhs = factor * (
        integral + exponent * (1 - cutoff**2) / 2
        + density_exponent * (1 - cutoff)**2
    )
    assert 2 * exponent > factor * (1 - cutoff**2) / 2 and exponent**2 > rhs
    return integral


def check(cutoff, exponent, base, correction):
    integral = exclude(cutoff, exponent, F(1, 2), correction)
    _, upper_ln2 = log_bounds(F(2))
    assert exponent * upper_ln2 < log_bounds(base)[0]
    print(f"Integral <= {integral}; C < {exponent}; Ramsey base < {base}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("source", type=Path, nargs="?", help="Lu–Wang data/source.json")
    inputs.add_argument("--fetch", action="store_true", help="fetch the pinned Lu–Wang source")
    args = parser.parse_args()
    check(F(39, 100), F(148, 100), F(279, 100), F(0))
    if args.fetch or args.source is not None:
        if args.fetch:
            with urlopen(URL, timeout=30) as response:
                raw = response.read()
        else:
            raw = args.source.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == SHA256
        source = json.loads(raw)
        nodes, values, derivatives = (
            list(map(F, source[key])) for key in ("nodes", "values", "derivatives")
        )
        cutoff = F(463, 1000)
        _, correction = correction_bound(nodes, values, derivatives, cutoff)
        check(cutoff, F(14515, 10000), F(2735, 1000), correction)
        cutoff = F(586, 1000)
        _, correction = correction_bound(nodes, values, derivatives, cutoff)
        exponent = F(15849, 10000)
        integral = exclude(cutoff, exponent, F(9, 16), correction)
        assert exponent * log_bounds(F(2))[1] < log_bounds(F(3))[0]
        print(f"Integral <= {integral}; D <= 9/16 forces Ramsey base < 3")
        dyadic_exponent = F(5001, 10000)
        effective = dyadic_exponent * F(9, 8)
        exclude(cutoff, exponent, effective, correction)
        print(f"Dyadic multiplicity exponent <= {dyadic_exponent} "
              f"forces Ramsey base < 3 (effective exponent {effective})")


if __name__ == "__main__":
    main()
