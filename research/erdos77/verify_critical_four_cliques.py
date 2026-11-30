#!/usr/bin/env python3
"""Evaluate the finite F4 bounds with exact arithmetic and one graph6 witness."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import ceil, comb


# McKay's catalogue, line 88 (one-based), without the trailing newline.
# https://users.cecs.anu.edu.au/~bdm/data/r55_42some.g6
WITNESS = b'iL??Q]Kb[^blPycZtTQuGoSPoJzmMtwxI{s`\\guno`a^AFT{gnEBL[e_sUlhNPU`F@qVxNvGIXK_\\^iMmhjaM]SCZfcJoVJKM}PLkNHnE]Uic\\^?{zCGrA~HL_e]\\UhTfFFoBqZa~qppuH[\\W'
WITNESS_SHA256_WITH_NEWLINE = "67afd077298c331234068d21e3bb3685a85c60e8fbff9e65b06555e255f18ba7"

# R(4,4)=18 and threshold multiplicity h4=9 (Piwakowski–Radziszowski).
# https://www.cs.rit.edu/~spr/PUBL/paper40.pdf
F4_SCALE = Fraction(comb(18, 4), 9)


def witness_adjacency():
    if sha256(WITNESS + b"\n").hexdigest() != WITNESS_SHA256_WITH_NEWLINE:
        raise ValueError("graph6 witness checksum mismatch")
    order = WITNESS[0] - 63
    if order != 42:
        raise ValueError("unexpected graph6 order")
    bits = ((value - 63) >> shift & 1 for value in WITNESS[1:] for shift in range(5, -1, -1))
    adjacency = [0] * order
    for right in range(order):
        for left in range(right):
            if next(bits):
                adjacency[left] |= 1 << right
                adjacency[right] |= 1 << left

    return adjacency


def witness_counts():
    adjacency = witness_adjacency()
    order = len(adjacency)

    def color_counts(size):
        red = blue = 0
        for vertices in combinations(range(order), size):
            edges = tuple(adjacency[left] >> right & 1 for left, right in combinations(vertices, 2))
            red += all(edges)
            blue += not any(edges)
        return red, blue

    return color_counts(4), color_counts(5)


def triangle_upper(order):
    # R(4,5)=25 bounds both color degrees by 24. Apply Goodman's identity.
    return comb(order, 3) - 12 * order * (order - 25)


def lower_count_42():
    order = 42
    # Grzesik–Lee–Lidický–Volec: asymptotic monochromatic K4 density.
    # https://doi.org/10.1017/S0963548322000074
    density_lower = Fraction(100, 3377)
    fair_collision_upper = 18 * triangle_upper(order) + Fraction(5, 2) * comb(order, 2) + Fraction(order, 32)
    # Neighborhood edge extrema in Table 1 of Angeltveit–McKay.
    # https://doi.org/10.1002/jgt.70029
    # Each interval gives the possible local triangle counts in one color.
    profiles = {
        24: ((116, 132), (41, 79)),
        23: ((101, 122), (50, 85)),
        22: ((88, 114), (57, 92)),
        21: ((77, 107), (68, 100)),
    }
    multiplier = Fraction(9, 10)
    biases = [Fraction(step, 20) for step in range(11)]
    half = Fraction(1, 2)
    certified_gain = 97
    for degree, ((high_min, high_max), (low_min, low_max)) in profiles.items():
        degree_deficit = (degree - 17) * (24 - degree)
        degree_gap = 2 * degree - 41
        # The sum over vertices of high + low - triangle_baseline is zero.
        triangle_baseline = 208 - Fraction(3, 2) * degree_deficit
        bias_gains = [
            (
                12 * bias,
                9 * degree_deficit
                + degree_gap * (6 * bias + 4 * bias**3)
                - 9 * (order - 1) * bias**2
                - ((half + bias) ** 6 + (half - bias) ** 6 - Fraction(1, 32)),
            )
            for bias in biases
        ]
        for high, low in product(range(high_min, high_max + 1), range(low_min, low_max + 1)):
            best_gain = max(slope * (high - low) + intercept for slope, intercept in bias_gains)
            adjusted_gain = best_gain - multiplier * (high + low - triangle_baseline)
            if adjusted_gain < certified_gain:
                raise ValueError(f"gain certificate failed for {(degree, high, low)}")
    return ceil((density_lower * order**4 - fair_collision_upper + order * certified_gain) / 24)


def main():
    four, five = witness_counts()
    if four != (1173, 1124) or five != (0, 0):
        raise ValueError(f"unexpected witness counts: K4={four}, K5={five}")
    print(f"Order-42 witness has {four[0]} red and {four[1]} blue K4s, and no monochromatic K5.")

    # The witness gives M5 >= 42. Angeltveit–McKay prove R(5,5) <= 46.
    upper_bounds = {42: F4_SCALE * sum(four) / comb(42, 4)}
    for order in range(43, 46):
        # Every monochromatic triangle extends in its color at most four ways.
        upper_bounds[order] = F4_SCALE * triangle_upper(order) / comb(order, 4)
    for order, bound in upper_bounds.items():
        print(f"M5 = {order}: F4 <= {bound}")

    # Averaging over 42-subsets gives this lower bound at every possible M5.
    lower_count = lower_count_42()
    lower_bound = F4_SCALE * lower_count / comb(42, 4)
    upper_bound = max(upper_bounds.values())
    if (lower_count, lower_bound, upper_bound) != (1736, Fraction(8432, 1599), Fraction(2414, 287)):
        raise ValueError("unexpected exact bounds")
    print(f"Every 42-vertex avoider has at least {lower_count} monochromatic K4s.")
    print(f"{lower_bound} <= F4 <= {upper_bound}")


if __name__ == "__main__":
    main()
