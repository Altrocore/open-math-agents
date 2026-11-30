"""Verify the paired-aspect lower barrier for Canli's finite bank method.

Run with a local Lu–Wang data/source.json or with --fetch. The numerical
certificate uses rational arithmetic, including bounds for log and exp.
"""

import argparse
from fractions import Fraction as F
from functools import cache
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

from verify_block_profile import SHA256, URL


SCALE = 10**24


def down(x):
    return F(x.numerator * SCALE // x.denominator, SCALE)


def up(x):
    return -down(-x)


@cache
def exp_bounds(x):
    """Enclose exp(x) using Taylor on [0,1] and exact range reduction."""
    if x < 0:
        lo, hi = exp_bounds(-x)
        return down(1 / hi), up(1 / lo)
    if x > 1:
        lo, hi = exp_bounds(x / 2)
        return down(lo * lo), up(hi * hi)
    lo = hi = term_lo = term_hi = F(1)
    for j in range(1, 31):
        term_lo = down(term_lo * x / j)
        term_hi = up(term_hi * x / j)
        lo += term_lo
        hi += term_hi
    return lo, up(hi + term_hi * x / 31 / (1 - x / 32))


@cache
def unit_log(x):
    """For 1 ≤ x ≤ 2, enclose log(x) by the positive atanh series."""
    if not 1 <= x <= 2:
        raise ValueError("log range reduction failed")
    z = (x - 1) / (x + 1)
    square = z * z
    term_lo = down(z)
    term_hi = up(z)
    lo = hi = F(0)
    for j in range(32):
        lo += down(2 * term_lo / (2 * j + 1))
        hi += up(2 * term_hi / (2 * j + 1))
        term_lo = down(term_lo * square)
        term_hi = up(term_hi * square)
    return lo, up(hi + 2 * term_hi / 65 / (1 - square))


@cache
def log_bounds(x):
    if x <= 0:
        raise ValueError("log requires a positive argument")
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    shifts = 0
    while x > 2:
        shifts += 1
        x /= 2
    lo, hi = unit_log(x)
    lo2, hi2 = unit_log(F(2))
    return lo + shifts * lo2, hi + shifts * hi2


def entropy_lower(lam, t):
    return ((lam + t) * log_bounds(lam + t)[0] - lam * log_bounds(lam)[1]
            - t * log_bounds(t)[1])


def check_ground(raw):
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("unexpected Lu–Wang source hash")
    profile = json.loads(raw)
    nodes, values, slopes = [list(map(F, profile[k])) for k in ("nodes", "values", "derivatives")]
    if not len(nodes) == len(values) == len(slopes) == 2280 or nodes[0] != 0 or nodes[-1] != 1:
        raise ValueError("unexpected spline partition")
    for i, (a, b) in enumerate(zip(nodes, nodes[1:])):
        if not a < b:
            raise ValueError("unordered spline nodes")
        one_third = (b - a) / 3
        controls = (values[i], values[i] + one_third * slopes[i],
                    values[i+1] - one_third * slopes[i+1], values[i+1])
        if min(controls) < F(-1, 2):
            raise ValueError(f"spline below the claimed Bernstein bound in cell {i}")
    if log_bounds(F(2))[0] <= F(1, 2):
        raise ValueError("log(2) > 1/2 check failed")


def source_ok(rows, t, required):
    if required <= 0:
        return True
    anchors = {F(0): F(0)}
    for aspect, height in rows:
        if required <= height * max(min(1, t/aspect), min(1/aspect, t)):
            return True
        for x, y in ((aspect, height), (1/aspect, height/aspect)):
            anchors[x] = max(anchors.get(x, F(0)), y)
    # Every source line is affine, so it dominates every chord joining two
    # established lower bounds. The upper hull evaluates the largest such chord.
    hull = []
    for x, y in sorted(anchors.items()):
        while len(hull) >= 2:
            (a, u), (b, v) = hull[-2:]
            if (v-u)*(x-b) > (y-v)*(b-a):
                break
            hull.pop()
        hull.append((x, y))
    for (a, u), (b, v) in zip(hull, hull[1:]):
        if a <= t <= b and required*(b-a) <= u*(b-t) + v*(t-a):
            return True
    # C(t) is the root of exp(-c) + exp(-c/t) = 1.
    return exp_bounds(-required)[0] + exp_bounds(-required/t)[0] >= 1


def check_row(rows, t, k, lam, reverse_lam):
    if not t >= 1 or not k > 0:
        raise ValueError("invalid aspect or height")
    if exp_bounds(-k)[1] + exp_bounds(-k/t)[1] > 1:
        raise ValueError("complementary density cutoffs do not cover all pairs")
    # On [0,1] the Hermite spline is at least -1/2. By symmetry the
    # resulting ground bound at t≥1 is h(1,t)-1/2.
    if entropy_lower(F(1), t) - F(1, 2) < k:
        raise ValueError("the grounded source is too small")
    for aspect, height, weight in ((t, k, lam), (1/t, k/t, reverse_lam)):
        if not 0 < weight < 1 or entropy_lower(weight, aspect) < height:
            raise ValueError("entropy condition failed")
        cutoff_upper = 1 - exp_bounds(-height/aspect)[0]
        v_lower = -log_bounds(cutoff_upper)[1]
        required = up((height - weight * v_lower) / (1 - weight))
        if not source_ok(rows, aspect/(1-weight), required):
            raise ValueError("source condition failed")


# Each row gives aspect, height, and the numerators of the two weights.
WEIGHT_DENOMINATOR = 300
CERTIFICATE = """
1.0000,0.7883269,181,181
1.0534,0.8085083,181,181
1.1096,0.8290091,181,181
1.1688,0.8498477,181,182
1.2311,0.8710042,180,182
1.2968,0.8925222,180,182
1.9656,1.0766812,180,186
2.0705,1.1011897,180,186
2.1810,1.1260238,180,186
2.2974,1.1511818,180,187
2.4200,1.1766586,180,187
2.5491,1.2024463,180,188
2.6851,1.2285532,180,188
2.8284,1.2549825,180,189
2.9794,1.2817333,180,189
3.1383,1.3087670,180,189
3.3058,1.3361277,180,190
3.4822,1.3637867,180,190
3.6680,1.3917455,180,191
8.0000,1.8452852,180,198
8.4269,1.8776491,180,199
8.8766,1.9102610,180,199
9.3502,1.9431094,180,200
9.8492,1.9762060,180,200
10.3747,2.0095308,180,201
10.9283,2.0430920,180,201
11.5115,2.0768859,181,202
12.1257,2.1108994,181,202
12.7728,2.1451419,181,203
13.4543,2.1795969,181,203
14.1723,2.2142739,181,204
49.3507,3.1027473,182,216
51.9842,3.1417915,182,217
54.7581,3.1809722,182,217
57.6800,3.2202884,182,218
60.7579,3.2597392,182,218
64.0000,3.2993206,182,218
1.4389,0.9845390,131,131
1.5157,1.0079682,131,139
1.5966,1.0317337,131,139
1.6818,1.0558289,131,139
1.7715,1.0802442,131,139
1.8661,1.1050198,131,139
1.9656,1.1300877,131,147
4.5159,1.5733825,144,163
4.7568,1.6036527,144,163
5.0107,1.6341021,145,169
5.2780,1.6648072,146,169
5.5597,1.6957970,147,169
5.8563,1.7269897,148,169
6.1688,1.7586225,148,170
6.4980,1.7903157,149,170
6.8448,1.8222657,150,170
22.6274,2.6189446,167,189
23.8348,2.6557555,168,194
25.1067,2.6931782,168,194
26.4464,2.7303254,169,194
27.8576,2.7665486,169,194
29.3441,2.7923676,169,194
1.0000,0.8526944,124,124
1.0534,0.8741128,125,123
1.1096,0.8958520,126,123
2.6851,1.3155850,140,139
2.8284,1.3432922,140,140
2.9794,1.3710165,141,140
3.1383,1.3990146,142,147
3.3058,1.4273457,143,147
3.4822,1.4559056,144,147
10.9283,2.1517666,160,170
11.5115,2.1859759,161,170
12.1257,2.2208590,161,170
12.7728,2.2549666,162,176
13.4543,2.2860808,162,176
1.5966,1.0693734,134,122
1.6818,1.0937091,135,121
1.7715,1.1186412,135,122
1.8661,1.1436332,136,122
5.5597,1.7377640,152,155
5.8563,1.7689914,153,155
6.1688,1.8007808,153,155
6.4980,1.8310951,154,155
1.0000,0.8689662,128,128
1.0534,0.8904367,129,128
2.9794,1.3872659,144,139
3.1383,1.4156589,144,139
3.3058,1.4435069,145,139
1.6818,1.1004023,136,124
1.7715,1.1249299,137,123
1.0000,0.8715261,129,129
"""


# These shapes are justified together by the minimum-ratio argument.
CYCLIC_CERTIFICATE = """
1.000000,0.8720303,2141,2141
1.020000,0.8795286,2142,2137
1.703400,1.1062152,2258,2064
1.754370,1.1212017,2268,2150
3.033550,1.3945624,2384,2109
3.211200,1.4291973,2410,2269
6.200000,1.8064945,2555,2411
6.500000,1.8321376,2559,2530
12.719180,2.2598444,2704,2563
27.165840,2.7742060,2845,2659
59.457310,3.3279838,2965,3930
118.822000,3.8219046,3045,3857
256.281500,4.3966193,3134,3841
"""


def parse_rows(certificate, denominator):
    rows = []
    for token in certificate.split():
        t, k, forward, reverse = map(F, token.split(","))
        rows.append((t, k, forward/denominator, reverse/denominator))
    return rows


POLYGON_HEIGHTS = """
1,1.0018768 1.02,1.0104909 1.2,1.0790242 1.45,1.1740710
1.7,1.2689942 2.1,1.3716540 2.6,1.4933267 3.2,1.6355426
4.5,1.8215945 6.2,2.0633302 9.0,2.2831236 12.7,2.5659646
20,2.8502084 32,3.2171686 60,3.7256439 120,4.2412939
256,4.8224419
"""

POLYGON_CELLS = """
99573591,39 99144260,77 98200401,53 96988277,57
96181076,60 92613287,68 91798387,70 86721311,78
84433755,80 78371482,89 75626221,90 71889146,94
65648460,99 62269177,101 57737039,104 51607669,109
51002561,109 50653091,109 48396376,109 45207765,110
40302091,113 37180870,113 33966712,114 28629806,118
24760433,118 18905799,123 15513199,123 11461454,128
9043028,128 6055649,132 3518092,136 1868188,138
943925,162 943925,162
"""


def check_polygon(heights_text, cells_text):
    positive = [tuple(map(F, token.split(","))) for token in heights_text.split()]
    if positive[0][0] != 1 or any(a >= b for (a, _), (b, _) in zip(positive, positive[1:])):
        raise ValueError("invalid polygon knots at or above one")
    if any(k <= 0 for _, k in positive):
        raise ValueError("polygon heights must be positive")
    points = dict(positive)
    points.update((1/t, k/t) for t, k in positive)
    points[0] = F(0)
    vertices = sorted(points.items())
    for t, k in positive:
        if entropy_lower(F(1), t) - exp_bounds(-1/t)[1]/2 < k:
            raise ValueError(f"grounded source below polygon at {t}")
    cells = [tuple(map(int, token.split(","))) for token in cells_text.split()]
    if len(cells) != len(vertices):
        raise ValueError("expected one outgoing cell per vertex, including the final ray")
    for i, (q_num, lambda_num) in enumerate(cells):
        q, lam = F(q_num, 10**8), F(lambda_num, 200)
        if not 0 < q < 1 or not 0 < lam < 1:
            raise ValueError(f"invalid parameters for polygon cell {i}")
        if q_num + cells[-1-i][0] < 10**8:
            raise ValueError(f"complementary polygon cutoffs fail at cell {i}")
        a, u = vertices[i]
        b, v = vertices[min(i+1, len(vertices)-1)]
        slope = (v-u)/(b-a) if b > a else F(0)
        if q + exp_bounds(-slope)[0] < 1:
            raise ValueError(f"insufficient slope at polygon cell {i}")
        for t, k in vertices[1:i+2]:
            if entropy_lower(lam, t) < k:
                raise ValueError(f"entropy test fails in polygon cell {i} at {t}")
        v_lower = -log_bounds(q)[1]
        for t, k in vertices[i:i+2]:
            if t and not source_ok(positive, t/(1-lam), up((k-lam*v_lower)/(1-lam))):
                raise ValueError(f"source test fails in polygon cell {i} at {t}")
    return positive[0][1], len(cells)


def report(diagonal, label):
    base = exp_bounds(diagonal)[0]
    certified = base.numerator * 10**7 // base.denominator
    print(f"{label}: exp({diagonal}) > {certified // 10**7}.{certified % 10**7:07d}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    source = cli.add_mutually_exclusive_group(required=True)
    source.add_argument("source", nargs="?", type=Path, help="pinned Lu–Wang data/source.json")
    source.add_argument("--fetch", action="store_true", help="fetch the pinned source data")
    args = cli.parse_args()
    if args.fetch:
        with urlopen(URL, timeout=30) as response:
            raw = response.read()
    else:
        raw = args.source.read_bytes()
    check_ground(raw)
    established = []
    for i, (aspect, height, forward, reverse) in enumerate(
            parse_rows(CERTIFICATE, WEIGHT_DENOMINATOR), 1):
        try:
            check_row(established, aspect, height, forward, reverse)
        except ValueError as error:
            raise ValueError(f"certificate row {i} at aspect {aspect}: {error}") from error
        established.append((aspect, height))
    t, k = established[-1]
    if t != 1:
        raise ValueError("missing diagonal endpoint")
    print("Verified all 2,279 Lu–Wang Hermite cells.")
    report(k, f"Sequential certificate with {len(established)} rows")
    family = parse_rows(CYCLIC_CERTIFICATE, 5000)
    anchors = [(t, k) for t, k, _, _ in family]
    for aspect, height, forward, reverse in family:
        check_row(anchors, aspect, height, forward, reverse)
    if family[0][0] != 1:
        raise ValueError("missing simultaneous diagonal endpoint")
    report(family[0][1], f"Simultaneous certificate with {len(family)} rows")
    diagonal, cells = check_polygon(POLYGON_HEIGHTS, POLYGON_CELLS)
    report(diagonal, f"Polygon certificate with {cells} cells")


if __name__ == "__main__":
    main()
