"""Exact finite checks for the grid-weighted Ramsey comparison table.

The replay uses the rational proxy g(x)=x and damping offset log(3).
It checks products only on the displayed finite range. The general product
proof for oscillating profiles uses a sufficiently large damping offset.
"""

from fractions import Fraction
from itertools import product
from math import ceil, comb

from verify_mixed_decrements import survival


def build_table(limit, offset_power):
    """Build T, D and S using rational arithmetic and prefix maxima."""
    ratio = {}
    damping = {}
    table = {}
    offset = 3**offset_power
    for r, s in product(range(limit + 1), repeat=2):
        grid = r * s
        ratio[r, s] = Fraction(comb(r + s, r), grid - 1) if min(r, s) >= 2 else Fraction(1)
        source = ratio[r, s] / 3**min(r, s)
        damping[r, s] = max(source, damping.get((r - 1, s), 0), damping.get((r, s - 1), 0))
        scale = ratio[r, s] / damping[r, s]
        if r:
            assert ratio[r - 1, s] <= ratio[r, s]
            assert ratio[r - 1, s] / damping[r - 1, s] <= scale
        if s:
            assert ratio[r, s - 1] <= ratio[r, s]
            assert ratio[r, s - 1] / damping[r, s - 1] <= scale
        table[r, s] = max(grid, ceil((grid - 1) * max(1, scale / offset))) if grid else 0
    return table


def check_decrements(table, limit):
    mixed = independent = sharp = 0
    for r, s in product(range(1, limit + 1), repeat=2):
        n = table[r, s]
        mass = 1 - Fraction(1, n)
        if n == r * s:
            x = min(mass, 1 - Fraction(1, r))
        else:
            x = mass * Fraction(r, r + s)
        y = mass - x
        left = [survival(r, j, x) for j in range(r + 1)]
        right = [survival(s, ell, y) for ell in range(s + 1)]
        for j, ell in product(range(r + 1), range(s + 1)):
            assert n * left[j] * right[ell] <= table[r - j, s - ell], (r, s, j, ell)
            mixed += 1

        # The two certified bounds sum to the right side of every paired
        # independent inequality. Raising only nonnegative quantities to a
        # positive integer power avoids rounding any radicals.
        for cap, target, children in (
            (r, x, [table[r - j, s] for j in range(1, r + 1)]),
            (s, y, [table[r, s - ell] for ell in range(1, s + 1)]),
        ):
            for remove, child in enumerate(children, start=1):
                u = Fraction(remove - 1, cap)
                required_root = (target - u) / (1 - u)
                assert required_root <= 0 or required_root**remove <= Fraction(child, n), (
                    r, s, cap, remove, target
                )
        independent += r * s

        if r == s:
            for j in range(1, r + 1):
                assert n * survival(r, j, mass / 2) <= table[r - j, r], (r, j)
                sharp += 1
    return mixed, independent, sharp


def check_joins(table, limit):
    checked = both_bonus = 0
    for common in range(1, limit + 1):
        for a in range(1, limit):
            for b in range(1, limit - a + 1):
                for target, left, right in (
                    ((common, a + b), (common, a), (common, b)),
                    ((a + b, common), (a, common), (b, common)),
                ):
                    assert table[target] >= table[left] + table[right], (target, left, right)
                    both_bonus += table[left] > common * a and table[right] > common * b
                    checked += 1
    assert both_bonus
    return checked, both_bonus


def check_products(table, input_limit):
    checked = both_bonus = 0
    for r, s, a, b in product(range(1, input_limit + 1), repeat=4):
        assert table[r * a, s * b] >= table[r, s] * table[a, b], (r, s, a, b)
        both_bonus += table[r, s] > r * s and table[a, b] > a * b
        checked += 1
    assert both_bonus
    return checked, both_bonus


if __name__ == "__main__":
    table = build_table(limit=36, offset_power=1)
    mixed, independent, sharp = check_decrements(table, limit=14)
    joins, bonus_joins = check_joins(table, limit=36)
    products, bonus_products = check_products(table, input_limit=6)
    print(f"Proxy with offset log(3): {mixed} mixed, {independent} independent, "
          f"and {sharp} sharp diagonal comparisons through cap 14.")
    print(f"{joins} joins through cap 36, including {bonus_joins} with two above-grid inputs.")
    print(f"{products} products of inputs through cap 6, "
          f"including {bonus_products} with two above-grid inputs.")
