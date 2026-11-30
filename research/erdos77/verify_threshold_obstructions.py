"""Exact small cases for the deletion, restriction, and perturbed-star arguments."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def paley(order):
    squares = {x * x % order for x in range(1, order)}
    return [sum(1 << j for j in range(order) if (j - i) % order in squares)
            for i in range(order)]


def triangles_in_subsets(adjacency):
    values = [0] * (1 << len(adjacency))
    for mask in range(1, len(values)):
        first = mask & -mask
        rest = mask ^ first
        neighbors = rest & adjacency[first.bit_length() - 1]
        triangles = 0
        while neighbors:
            bit = neighbors & -neighbors
            neighbors ^= bit
            triangles += (neighbors & adjacency[bit.bit_length() - 1]).bit_count()
        values[mask] = values[rest] + triangles
    return values


def check_paley_stars():
    red = paley(17)
    full = (1 << 17) - 1
    blue = [full ^ neighbors ^ (1 << v) for v, neighbors in enumerate(red)]
    r, b = triangles_in_subsets(red), triangles_in_subsets(blue)
    histogram = Counter(r[mask] + b[full ^ mask] for mask in range(full + 1))
    assert min(histogram) == 12 and histogram[12] == 3026
    assert sum(k * v for k, v in histogram.items()) == 17 * (1 << 17)


def check_noisy_star():
    red = paley(5)
    full = (1 << 5) - 1
    red_edges = [(i, j) for i, j in combinations(range(5), 2) if red[i] & (1 << j)]
    blue_edges = [(i, j) for i, j in combinations(range(5), 2) if not red[i] & (1 << j)]

    def completed(mask):
        return ({(i, j) for i, j in red_edges if mask & (1 << i) and mask & (1 << j)}
                | {(i, j) for i, j in blue_edges if not (mask & (1 << i) or mask & (1 << j))})

    for p in (Fraction(1, 9), Fraction(1, 4), Fraction(1, 2)):
        mass = mean = lost = gained = 0
        for v in range(5):
            for twin in (0, 1):
                clone = red[v] | (twin << v)
                old = completed(clone)
                for flips in range(32):
                    if flips & (1 << v):
                        continue
                    count = flips.bit_count()
                    weight = p**count * (1 - p)**(4 - count) / 10
                    new = completed(clone ^ flips)
                    mass += weight
                    mean += weight * len(new)
                    lost += weight * len(old - new)
                    gained += weight * len(new - old)
        # For each fixed top edge the 3 outside centers have distances 1, 1, 2.
        assert mass == 1 and mean == 2 * (1 + p - p*p)
        assert lost == 2*p and gained == 2*(2*p - p*p)


def check_small_restrictions():
    # The seven triples of the Fano plane form a uniform test family.
    edges = [sum(1 << ((i + j) % 7) for j in (0, 1, 3)) for i in range(7)]
    size = {s: s.bit_count() for s in range(128)}
    counts = {s: sum((e & s) == e for e in edges) for s in size}
    clean = [s for s in size if counts[s] == 0]
    m = max(size[s] for s in clean)
    r = m + 1
    h = min(counts[s] for s in size if size[s] == r)
    assert all(counts[s] >= h + size[s] - r for s in size if size[s] >= r)
    for host in size:
        j = size[host] - m
        if j < 1:
            continue
        subsets = [s for s in size if size[s] == r and s & host == s]
        for d in range(1, m + 1):
            favorable = sum(any(size[a] >= r - d and a & s == a for a in clean) for s in subsets)
            bound = Fraction(comb(r, d) * 3**j * comb(m, d - 1), comb(m + j, j + d - 1))
            assert Fraction(favorable, len(subsets)) <= bound


if __name__ == "__main__":
    check_paley_stars()
    check_noisy_star()
    check_small_restrictions()
    print("Paley(17): minimum 12, attained by 3026 of 131072 stars; fair mean 17.")
    print("Exact noisy-star gains and losses agree on C5; deletion and restriction checks passed.")
