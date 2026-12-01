"""Exact numerical replay for the weighted clique-spine bounds.

Pass the pinned Lu–Wang data/source.json as the sole argument to run offline.
With no argument the script downloads those bytes from the pinned commit.
All inequalities use rational arithmetic, including the enclosures of logarithms.
"""

import argparse
from bisect import bisect_right
from fractions import Fraction as R
import hashlib
import json
from math import factorial
from pathlib import Path
from urllib.request import urlopen

from verify_matched_transfer import log_bounds


COMMIT = "5ec98f470c43be747ea638f796d1494f9b4c0177"
SOURCE_URL = (
    "https://raw.githubusercontent.com/sichen-wang/diagonal-ramsey-numbers/"
    f"{COMMIT}/data/source.json"
)
SHA256 = "f3e4a4eaf3f778ae125466eb6d47647a38fd38430fdcdffe8c5f774f9718c08c"
HIGH = R("1.2472")


def load_cubic(path):
    if path is None:
        with urlopen(SOURCE_URL, timeout=30) as response:
            raw = response.read()
    else:
        raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("Lu–Wang source SHA-256 mismatch")
    data = json.loads(raw)
    return tuple([R(value) for value in data[key]]
                 for key in ("nodes", "values", "derivatives"))


def correction_upper(cubic, z):
    """Enclose z exp(−z) P(z) from above for a negative Hermite value P(z)."""
    nodes, values, slopes = cubic
    pos = bisect_right(nodes, z) - 1
    if not 0 <= pos < len(nodes) - 1 or not 0 < z < 1:
        raise ValueError("aspect ratio outside the checked interpolation range")
    width = nodes[pos + 1] - nodes[pos]
    v = (z - nodes[pos]) / width
    w = 1 - v
    left, right = values[pos], values[pos + 1]
    value = (w**3 * left + 3 * w*w*v * (left + width * slopes[pos] / 3)
             + 3 * w*v*v * (right - width * slopes[pos + 1] / 3) + v**3 * right)
    if value >= 0:
        raise ValueError("negative correction required for this one-sided exponential bound")
    # The alternating Taylor polynomial of odd degree nine is a lower bound on [0,1].
    exp_lower = sum((-z)**i / factorial(i) for i in range(10))
    return z * value * exp_lower


def xlog_lower(x):
    return x * log_bounds(x)[0]


def xlog_upper(x):
    return x * log_bounds(x)[1]


def profile_upper(cubic, z):
    return xlog_upper(1 + z) - xlog_lower(z) + correction_upper(cubic, z)


def check_tail(cubic, label, source, q_text, z_text, ratio_text, slack_text):
    q, z = R(q_text), R(z_text)
    if not 0 < q < R(1, 2) or not q < z < 1:
        raise ValueError("invalid clique-tail parameters")
    # f(z) + H(q) − z H(q/z), with H the natural binary entropy.
    tail_upper = (profile_upper(cubic, z) - xlog_lower(1 - q)
                  + xlog_upper(z - q) - xlog_lower(z))
    if source - tail_upper <= R(slack_text):
        raise ValueError(f"{label} fails the stated clique-tail margin")
    if 1 / (q * (1 - q)) >= R(ratio_text):
        raise ValueError(f"{label} fails the stated ratio bound")
    print(f"{label}: q={q_text}, z={z_text}, tail slack > {slack_text}, ratio < {ratio_text}")


def check_rates(label, source, q, lam, rows):
    """Enclose the integral of log((q−v)(1−q−v)/(1−v)²) for 0 ≤ v ≤ theta/lam."""
    for theta_text, root_text in rows:
        theta, root = R(theta_text), R(root_text)
        v = theta / lam
        if not 0 < theta < 1 or not 0 < v < q <= R(1, 2):
            raise ValueError(f"{label} has an inadmissible removal fraction {theta_text}")
        integral_lower = (xlog_lower(q) - xlog_upper(q - v)
                          + xlog_lower(1 - q) - xlog_upper(1 - q - v)
                          + 2 * xlog_lower(1 - v))
        if source + lam * integral_lower <= (1 - theta) * log_bounds(root)[1]:
            raise ValueError(f"{label} fails at removal fraction {theta_text}")
        print(f"{label}: theta={theta_text}, root > {root_text}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?", help="pinned Lu–Wang source.json")
    args = parser.parse_args()
    cubic = load_cubic(args.source)
    print(f"Lu–Wang source SHA-256 {SHA256}")

    log2 = log_bounds(R(2))[0]
    log3 = log_bounds(R(3))[0]
    log33 = log_bounds(R("3.3"))[0]
    if not profile_upper(cubic, R(".12")) < R(".344") < log2 / 2:
        raise ValueError("proportional clique factor threshold fails at aspect .12")
    print("Lu–Wang f(.12) < .344 < log(2)/2 for the fractional clique factors")
    if profile_upper(cubic, R(1, 2)) >= log_bounds(R("2.406821"))[0]:
        raise ValueError("prime subgraph threshold fails at aspect 1/2")
    print("Lu–Wang exp(f(1/2)) < 2.406821 for the prime subgraph bound")
    jump = R(6, 5)
    if R(2)**100 / jump**200 <= (R("23.4581") / jump)**11:
        raise ValueError("lower density of 20-percent jumps does not exceed .055")
    print("lower density of 20-percent jumps > .055")
    tails = [
        ("sqrt(2)", log2 / 2, ".0446203", ".04762", "23.4581", ".0000003217"),
        ("2", log2, ".1202", ".1416", "9.457", ".0001128"),
        ("3", log3, ".2711", ".3871", "5.061", ".0000398"),
        ("3.3", log33, ".3314", ".5072", "4.514", ".0001034"),
        ("exp(1.2472)", HIGH, ".3771", ".6059", "4.258", ".0000959"),
    ]
    for params in tails:
        check_tail(cubic, *params)

    check_rates("3.3", log33, R(".3314"), R(1), [
        (".05", "3.2346"), (".10", "3.1365"), (".20", "2.7996"),
        (".25", "2.5292"), (".30", "2.1504"),
    ])
    check_rates("exp(1.2472)", HIGH, R(".3771"), R(1), [
        (".05", "3.4330"), (".10", "3.3556"), (".20", "3.0727"),
        (".25", "2.8408"), (".30", "2.5230"), (".35", "2.0822"),
        (".375", "1.7669"),
    ])

    lam = R(".9")
    if not profile_upper(cubic, lam) < R("1.24546") < HIGH:
        raise ValueError("unable to force cliques at aspect .9")
    print("Lu–Wang f(.9) < 1.24546 < 1.2472")
    check_rates("dense [.4999,.5001]", HIGH, R(".4999"), lam, [
        (".30", "2.6204"), (".35", "2.2292"), (".40", "1.7177"),
        (".43", "1.3356"), (".44", "1.1867"),
    ])


if __name__ == "__main__":
    main()
