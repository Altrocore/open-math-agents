"""Exact small cases of same-color twin attachment and the rooted probability bound."""

from fractions import Fraction
from itertools import combinations


def paley_cliques(order, size):
    squares = {x*x % order for x in range(1, order)}
    cliques = {True: [], False: []}
    for vertices in combinations(range(order), size):
        colors = {(i-j) % order in squares for i, j in combinations(vertices, 2)}
        if len(colors) == 1:
            cliques[colors.pop()].append(sum(1 << i for i in vertices))
    return cliques


def maximum_twins(order, k, target):
    full = (1 << order) - 1
    blocked = {color: bytearray(1 << order) for color in (True, False)}
    for size in range((target + 1)//2, k):
        for color, cliques in paley_cliques(order, size).items():
            for clique in cliques:
                positions = [i for i in range(order) if clique & (1 << i)]
                for doubled in combinations(positions, target - size):
                    blocked[color][sum(1 << i for i in doubled)] = 1

    # Mark every superset of a forbidden pattern and compute the largest feasible
    # blue submask of each mask. The complementary red choice is tested below.
    for i in range(order):
        bit = 1 << i
        for mask in range(1 << order):
            if mask & bit:
                for color in (True, False):
                    blocked[color][mask] |= blocked[color][mask ^ bit]
    best_blue = bytearray(mask.bit_count() if not blocked[False][mask] else 0
                          for mask in range(1 << order))
    for i in range(order):
        bit = 1 << i
        for mask in range(1 << order):
            if mask & bit:
                best_blue[mask] = max(best_blue[mask], best_blue[mask ^ bit])
    return max(mask.bit_count() + best_blue[full ^ mask]
               for mask in range(1 << order) if not blocked[True][mask])


def check_rooted_probabilities():
    n, k, t = 5, 3, 4
    s = t-k
    tables = paley_cliques(n, (t+1)//2)
    total_safe = 0
    events = [{c: 0 for c in (True, False, "both")} for _ in range(n)]
    for mask in range(1 << n):
        for v in range(n):
            if not mask & (1 << v):
                continue
            unsafe = {c: any(q & (1 << v) and (q & mask).bit_count() > s for q in tables[c])
                      for c in (True, False)}
            for c in (True, False):
                events[v][c] += unsafe[c]
            events[v]["both"] += unsafe[True] and unsafe[False]
            total_safe += not (unsafe[True] and unsafe[False])
    denominator = 1 << (n-1)
    for counts in events:
        assert counts["both"] * denominator == counts[True] * counts[False]
    expectation = sum((1 - Fraction(c[True] * c[False], denominator**2)) / 2
                      for c in events)
    assert expectation == Fraction(total_safe, 1 << n) == Fraction(35, 32)
    gain = maximum_twins(n, k, t)
    assert expectation <= gain
    return gain


if __name__ == "__main__":
    assert check_rooted_probabilities() == 4
    assert maximum_twins(17, 4, 5) == 6
    assert maximum_twins(17, 4, 6) == 16
    # x at tau=11/10 is sqrt(11/100) - 1/10.
    assert (Fraction(23166, 100000) + Fraction(1, 10))**2 < Fraction(11, 100)
    assert (Fraction(23167, 100000) + Fraction(1, 10))**2 > Fraction(11, 100)
    print("Twin maxima 4, 6, 16; rooted mean 35/32; random gain exponent between .23166 and .23167.")
