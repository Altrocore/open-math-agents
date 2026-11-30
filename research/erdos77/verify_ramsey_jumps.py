"""Check consecutive and short-interval diagonal bounds against the Lu–Wang source."""

import argparse
from bisect import bisect_right
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

from verify_block_bootstrap import down, log_bounds, up
from verify_block_profile import SHA256, URL


def entropy_upper(q):
    return -q * log_bounds(q)[0] - (1 - q) * log_bounds(1 - q)[0]


def check_all_indices():
    q, y = F(17, 400), F(1, 20)
    d_lo, d_hi = (v / 2 for v in log_bounds(F(2)))
    h = entropy_upper(q)
    ratio = F(123, 5)
    assert q * (1 - q) > 1 / ratio
    assert (1 - q) * ratio / 6 - 1 > F(5, 2)
    for weight in (q, y):
        tau = q * weight / ((1 - q) * (1 - weight))
        assert -q * log_bounds(tau)[0] < F(3, 10)
    delta = 2 * h - d_lo
    for r in (2, 1500):
        assert r * delta + F(1, 4) < log_bounds(F(5, 2) * r)[0]
    phi_upper = F(1619, 1000)
    assert (2 * phi_upper - 1) ** 2 > 5
    exponent = (h - log_bounds(1 - phi_upper * y)[0] / 2
                + q * log_bounds((1 - y) / y)[1])
    assert 1501 * (d_lo - exponent) > 5
    assert log_bounds(F(64 * 1501, 1500))[1] + d_hi + F(1, 4) < 5
    print("All-index ratio below 123/5.")


def source_controls(raw):
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("unexpected Lu–Wang source hash")
    data = json.loads(raw)
    nodes, values, slopes = (
        [F(v) for v in data[key]] for key in ("nodes", "values", "derivatives")
    )

    def upper(z):
        i = bisect_right(nodes, z) - 1
        if not 0 <= i < len(nodes) - 1:
            raise ValueError("aspect ratio outside the source partition")
        width = (nodes[i + 1] - nodes[i]) / 3
        controls = (values[i], values[i] + width * slopes[i],
                    values[i + 1] - width * slopes[i + 1], values[i + 1])
        if max(controls) >= 0:
            raise ValueError("expected negative source correction")
        return max(controls)

    return upper


def run(raw):
    check_all_indices()
    control_upper = source_controls(raw)
    q, z = F(44537, 10**6), F(47, 1000)
    if control_upper(z) >= -F(2, 5):
        raise ValueError("source cell exceeds -2/5")
    # The compression cost plus the classical binomial exponent simplifies
    # to four logarithms. Negative coefficients need lower logarithm bounds.
    upper = ((q - 1) * log_bounds(1 - q)[0]
             + (z - q) * log_bounds(z - q)[1]
             - 2 * z * log_bounds(z)[0]
             + (1 + z) * log_bounds(1 + z)[1]
             + z * (1 - z) * control_upper(z))
    lo_ln2, _ = log_bounds(F(2))
    if not (q * (1 - q) > F(2, 47) and upper < F(34633, 100000) < lo_ln2 / 2):
        raise ValueError("failed consecutive ratio certificate")
    print("Consecutive ratio at most 23.5 for all sufficiently large indices.")

    grid = []
    for numerator in range(44, 151, 2):
        q = F(numerator, 1000)
        z = q / (1 - q)
        exponent = 2 * entropy_upper(q) + z * (1 - z) * control_upper(z)
        # Each trigger strictly exceeds the proven upper exponent.
        trigger = up(exponent) + F(1, 10**8)
        slope = -log_bounds(q * (1 - q))[0]
        if grid and trigger <= grid[-1][0]:
            raise ValueError("non-increasing trigger grid")
        grid.append((trigger, slope))

    for target, scale in ((F(177, 100), F(11, 10)), (F(2), F(59, 50)),
                          (F(411, 200), F(6, 5))):
        # An upper initial level and a lower terminal level weaken the test.
        lower_target = log_bounds(target)[0]
        if grid[-1][0] <= lower_target:
            raise ValueError("trigger grid ends before target")
        level = log_bounds(F(17, 12))[1]
        slope = log_bounds(F(47, 2))[1]
        duration = F(1)
        for trigger, next_slope in grid:
            if trigger <= level:
                slope = min(slope, next_slope)
                continue
            end = min(trigger, lower_target)
            if slope <= end:
                raise ValueError("invalid crossing denominator")
            duration = down(duration * (slope - level) / (slope - end))
            if end == lower_target:
                break
            level, slope = trigger, min(slope, next_slope)
        if duration <= scale:
            raise ValueError(f"insufficient separation at root {target}: {float(duration)}")
        print(f"Root {target}: crossing factor exceeds "
              f"{duration.numerator * 10**6 // duration.denominator / 10**6:.6f} > {scale}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("source", nargs="?", type=Path, help="pinned data/source.json")
    source.add_argument("--fetch", action="store_true", help="read the pinned GitHub file")
    args = parser.parse_args()
    if args.fetch:
        with urlopen(URL, timeout=30) as response:
            run(response.read())
    else:
        run(args.source.read_bytes())
