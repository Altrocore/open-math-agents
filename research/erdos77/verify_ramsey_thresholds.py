"""Exact checks of the clique cover, rooted moment, extension and entropy identities."""

from fractions import Fraction
from itertools import combinations
from math import comb, log


def masks(n, size):
    edges = {edge: 1 << i for i, edge in enumerate(combinations(range(n), 2))}
    return [(sum(1 << v for v in vertices), sum(edges[e] for e in combinations(vertices, 2)))
            for vertices in combinations(range(n), size)]


def check_clique_deletions():
    n = 6
    all_edges = comb(n, 2)
    for k in range(2, 7):
        cliques = [edge_mask for _, edge_mask in masks(n, k)]
        largest = max(g.bit_count() for g in range(1 << all_edges)
                      if not any(g & c == c for c in cliques))
        part, excess = divmod(n, k - 1)
        cost = (k - 1 - excess) * comb(part, 2) + excess * comb(part + 1, 2)
        assert all_edges - largest == cost >= n - k + 1


def check_rooted_moment():
    n, k = 6, 4
    rooted = [es for vs, es in masks(n, k) if vs & 1]
    total = 1 << comb(n, 2)
    summed = [0, 0]
    for g in range(total):
        count = sum(g & c == c for c in rooted)
        summed[0] += count
        summed[1] += count**2
    mean = Fraction(len(rooted), 2**comb(k, 2))
    assert Fraction(summed[0], total) == mean
    ratio = sum(Fraction(comb(k - 1, i) * comb(n - k, k - 1 - i), len(rooted))
                * 2**comb(i + 1, 2) for i in range(k))
    assert Fraction(summed[1], total) == mean**2 * ratio


def check_extensions():
    n = 5
    all_vertices, all_edges = (1 << n) - 1, (1 << comb(n, 2)) - 1
    pairs, triples = masks(n, 2), masks(n, 3)
    valid = 0
    for g in range(all_edges + 1):
        reverse = all_edges ^ g
        if any(g & c == c or reverse & c == c for _, c in triples):
            continue
        valid += 1
        for dropped in [0] + [1 << i for i in range(n)]:
            possible = False
            for star in range(1 << n):
                red = star & ~dropped
                blue = (all_vertices ^ star) & ~dropped
                if all(not ((red & vs == vs and g & es == es)
                            or (blue & vs == vs and reverse & es == es)) for vs, es in pairs):
                    possible = True
                    break
            assert possible == bool(dropped)
    assert valid == 12  # The labeled five-cycles.


def check_entropy_squeeze():
    def probability(n, k):
        cliques = [es for _, es in masks(n, k)]
        full = (1 << comb(n, 2)) - 1
        count = sum(all(g & c not in (0, c) for c in cliques) for g in range(full + 1))
        return Fraction(count, full + 1)
    for n, k in [(2, 3), (3, 3), (3, 4)]:
        small, large = probability(n, k), probability(2 * n, k)
        join = large / small**2
        assert large <= join and join**(2 * n - 1) <= large**n
    # Exact power of the oscillation factor for the 9:10 ray.
    factor_to_ten = Fraction(10**10 * 4**4, 9**9 * 5**5)
    assert Fraction(1077756, 1000000)**10 < factor_to_ten < Fraction(1077757, 1000000)**10
    # The integrated one-sided hinge is the binary relative entropy for t <= 1/2.
    for t in (0.125, 0.375, 0.5):
        # Antiderivative of (p-t)/(p*(1-p)) in p.
        def primitive(p):
            return -(1 - t) * log(1 - p) - t * log(p)
        integral = primitive(0.5) - primitive(t)
        assert abs(integral - (t * log(2*t) + (1-t) * log(2*(1-t)))) < 1e-14


if __name__ == "__main__":
    check_clique_deletions()
    check_rooted_moment()
    check_extensions()
    check_entropy_squeeze()
    print("Checked the Turán cost on six vertices, the rooted moment, all five-vertex "
          "critical stars, three entropy squeezes and the integrated entropy identity.")
