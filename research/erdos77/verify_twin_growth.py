"""Exact small cases of same-color twin attachment and the rooted probability bound."""

from fractions import Fraction
from itertools import combinations

from verify_critical_four_cliques import witness_adjacency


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


def check_saturated_extension():
    # Start with a red five-cycle, join a blue edge in red, then a red triangle in blue.
    def is_red(u, v):
        if v < 5:
            return (v - u) % 5 in (1, 4)
        if v < 7:
            return u < 5
        return u >= 7

    def clique_masks(c, size):
        return [sum(1 << v for v in vertices) for vertices in combinations(range(10), size)
                if all(is_red(u, v) == c for u, v in combinations(vertices, 2))]

    assert all(not clique_masks(c, 4) for c in (True, False))
    seed_rows = {tuple(is_red(u, v) for u in range(5)) for v in range(5, 10)}
    assert seed_rows == {(True,) * 5, (False,) * 5}
    red, blue = (clique_masks(c, 3) for c in (True, False))
    for red_neighbors in range(1 << 10):
        assert (any(q & red_neighbors == q for q in red)
                or any(q & red_neighbors == 0 for q in blue))


def check_regular_clique_families():
    # Each row is a four-clique. Repeated rows count with multiplicity.
    # Each family covers every vertex of the order-42 witness exactly twice.
    adjacency = witness_adjacency()
    assert {row.bit_count() for row in adjacency} == {19, 20, 21, 22}
    families = {
        True: (
            (0, 3, 13, 38), (1, 2, 18, 23), (4, 6, 7, 15),
            (8, 12, 14, 24), (5, 20, 21, 31), (9, 16, 30, 39),
            (10, 13, 17, 38), (19, 26, 27, 36), (32, 33, 35, 40),
            (11, 25, 28, 37), (22, 29, 34, 41), (0, 3, 19, 20),
            (1, 2, 18, 23), (10, 12, 14, 17), (5, 8, 21, 25),
            (4, 6, 15, 36), (22, 26, 30, 34), (16, 24, 28, 40),
            (7, 11, 29, 37), (9, 31, 32, 39), (27, 33, 35, 41),
        ),
        False: (
            (0, 1, 4, 5), (3, 4, 12, 30), (9, 11, 17, 27),
            (2, 5, 6, 40), (7, 19, 23, 25), (10, 21, 22, 33),
            (8, 15, 28, 39), (13, 26, 32, 37), (16, 31, 36, 41),
            (14, 18, 29, 35), (20, 24, 34, 38), (0, 6, 11, 35),
            (1, 10, 20, 41), (8, 15, 19, 38), (7, 14, 28, 30),
            (3, 9, 27, 34), (2, 12, 16, 25), (17, 29, 39, 40),
            (13, 23, 24, 33), (21, 26, 32, 37), (18, 22, 31, 36),
        ),
    }
    for color, cliques in families.items():
        counts = [0] * len(adjacency)
        for vertices in cliques:
            assert len(set(vertices)) == len(vertices) == 4
            assert all(0 <= v < len(counts) for v in vertices)
            assert all(bool(adjacency[v] & (1 << w)) == color for v, w in combinations(vertices, 2))
            for v in vertices:
                counts[v] += 1
        assert counts == [2] * 42


if __name__ == "__main__":
    check_saturated_extension()
    print("Ten-vertex rank-one example: all 1,024 attempted extensions produce a four-clique.")
    check_regular_clique_families()
    print("Order-42 witness: 21 four-cliques of each color cover every vertex twice per color.")
    assert check_rooted_probabilities() == 4
    assert maximum_twins(17, 4, 5) == 6
    assert maximum_twins(17, 4, 6) == 16
    # x at tau=11/10 is sqrt(11/100) - 1/10.
    assert (Fraction(23166, 100000) + Fraction(1, 10))**2 < Fraction(11, 100)
    assert (Fraction(23167, 100000) + Fraction(1, 10))**2 > Fraction(11, 100)
    print("Twin maxima 4, 6, 16; rooted mean 35/32; random gain exponent between .23166 and .23167.")
