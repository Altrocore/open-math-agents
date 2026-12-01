"""Replay the mixed Ramsey decrement tests with exact rational arithmetic."""

from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb, floor


def survival(cap, removed, mass):
    """Interpolate binomial coefficients at cap * mass."""
    position = cap * mass
    lo = floor(position)
    weight = position - lo
    count = (1 - weight) * comb(lo, removed) + weight * comb(lo + 1, removed)
    return count / comb(cap, removed)


def paley_check(order, cap):
    residues = {i * i % order for i in range(1, order)}
    vertices = range(order)
    full = (1 << order) - 1
    red = [sum(1 << u for u in vertices if (u - v) % order in residues) for v in vertices]
    blue = [full ^ red[v] ^ (1 << v) for v in vertices]

    def common(roots, neighbors):
        pool = full
        for v in roots:
            pool &= neighbors[v]
        return pool

    def tops(neighbors):
        out = []
        for roots in combinations(vertices, cap):
            if all(neighbors[u] & (1 << v) for u, v in combinations(roots, 2)):
                assert common(roots, neighbors) == 0
                out.append(roots)
        return out

    # All cyclic translates of each fixed clique have uniform vertex marginal.
    def pools(cliques, neighbors, size):
        return [common(((v + shift) % order for v in subset), neighbors)
                for shift in vertices for subset in combinations(cliques[0], size)]

    left, right = tops(red), tops(blue)
    mass = Fraction(order - 1, 2 * order)
    for j, ell in product(range(cap + 1), repeat=2):
        red_pools, blue_pools = pools(left, red, j), pools(right, blue, ell)
        sizes = [(a & b).bit_count() for a in red_pools for b in blue_pools]
        fraction = Fraction(sum(sizes), order * len(sizes))
        assert survival(cap, j, mass) * survival(cap, ell, mass) <= fraction

    print(f"Paley {order}: {len(left)} red and {len(right)} blue top cliques, "
          f"all {(cap + 1) ** 2} mixed expectations pass")


def table_check(limit):
    # An exact instance of the broad construction with g(x)=x and C=log(3).
    # It tests the high-growth part of the argument and all rounding and axis cases.
    damping = {}
    table = {}
    for r, s in product(range(limit + 1), repeat=2):
        binomial = comb(r + s, r)
        damping[r, s] = max(Fraction(binomial, 3**min(r, s)),
                            damping.get((r - 1, s), 0), damping.get((r, s - 1), 0))
        table[r, s] = max(r * s, ceil(binomial / (3 * damping[r, s]))) if r and s else 0

    checked = large = 0
    for r, s in product(range(1, limit + 1), repeat=2):
        n = table[r, s]
        total = 1 - Fraction(1, n)
        if n == r * s:
            x = min(total, 1 - Fraction(1, r))
        else:
            x = total * Fraction(r, r + s)
            large += 1
        y = total - x
        left = [survival(r, j, x) for j in range(r + 1)]
        right = [survival(s, ell, y) for ell in range(s + 1)]
        for j, ell in product(range(r + 1), range(s + 1)):
            assert n * left[j] * right[ell] <= table[r-j, s-ell], (r, s, j, ell)
            checked += 1

    assert large > 0
    print(f"integer table: {checked} mixed comparisons, "
          f"{large} centers strictly above the grid component")


if __name__ == "__main__":
    paley_check(5, 2)
    paley_check(17, 3)
    table_check(15)
