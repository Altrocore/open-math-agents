"""Replay the finite examples for uniform clique factors and opposite-clique overlaps."""

from fractions import Fraction
from itertools import combinations, product


def cliques(vertices, size, red_edge, red):
    return [
        group for group in combinations(vertices, size)
        if all(red_edge(u, v) == red for u, v in combinations(group, 2))
    ]


def check_caps(vertices, red_edge, caps):
    for red, cap in zip((True, False), caps):
        assert cliques(vertices, cap, red_edge, red)
        assert not cliques(vertices, cap + 1, red_edge, red)


def check_clones(vertices, red_edge, weights, z, expected_order):
    t, q = 3, 3
    assert all(sum(weights[v] for v in tri) <= 0
               for tri in cliques(vertices, t, red_edge, True))
    copies = []
    for v in vertices:
        if weights[v] >= -z / (t - 1):
            copies.extend((v, i) for i in range(q if weights[v] > z else 1))

    def new_edge(first, second):
        return first[0] == second[0] or red_edge(first[0], second[0])

    assert len(copies) == expected_order
    check_caps(copies, new_edge, (6, 2))


def check_triangle_deficit():
    vertices = range(8)

    def red_edge(u, v):
        return (u < 6) == (v < 6)

    check_caps(vertices, red_edge, (6, 2))
    triangles = cliques(vertices, 3, red_edge, True)
    assert len(triangles) == 20
    cover = [Fraction(1, 3)] * 6 + [Fraction(0)] * 2
    assert all(sum(cover[v] for v in tri) >= 1 for tri in triangles)
    packing = [(0, 1, 2), (3, 4, 5)]
    assert all(tri in triangles for tri in packing)
    assert set(packing[0]).isdisjoint(packing[1])
    assert len(packing) == sum(cover) == 2
    assert len(vertices) - 3 * sum(cover) == 2
    check_clones(vertices, red_edge, [1 - 3 * y for y in cover], Fraction(1, 2), 12)
    signed = [1] + [Fraction(-1, 2)] * 5 + [1, 1]
    assert sum(signed) == Fraction(1, 2)
    check_clones(vertices, red_edge, signed, Fraction(1, 2), 9)
    print("K6 + K2: triangle deficit 2, clones give orders 12 and 9 at caps (6, 2).")


def check_quotient(r, h):
    parts = "XABCD"
    red_pairs = {"XA", "XB", "AC", "BD", "CD"}
    low, high = r // 2, r - r // 2
    caps = dict(zip(parts, [(r - h, r - h), (h, low), (h, high), (low, h), (high, h)]))
    assert 1 <= h <= low
    supports = {}
    for red in (True, False):
        candidates = []
        for size in range(1, len(parts) + 1):
            for group in cliques(parts, size, lambda u, v: u + v in red_pairs, red):
                candidates.append((sum(caps[v][0 if red else 1] for v in group), group))
        assert max(total for total, _ in candidates) == r
        supports[red] = {group for total, group in candidates if total == r}
    expected_red = {"XA", "XB", "CD"}
    expected_blue = {"XC", "XD", "AB"}
    if h == low:
        expected_red.add("BD")
        expected_blue.add("BC")
        if low == high:
            expected_red.add("AC")
            expected_blue.add("AD")
    assert supports[True] == {tuple(s) for s in expected_red}
    assert supports[False] == {tuple(s) for s in expected_blue}
    for signs in product((False, True), repeat=len(parts)):
        marking = dict(zip(parts, signs))
        assert any(all(marking[v] == red for v in group)
                   for red, groups in supports.items() for group in groups)


def check_extremizer(n, cap, red_edge):
    vertices = range(n)
    check_caps(vertices, red_edge, (cap, cap))
    for red in (True, False):
        top = cliques(vertices, cap, red_edge, red)
        for v in vertices:
            incidences = sum(v in group for group in top)
            assert Fraction(incidences, cap * len(top)) == Fraction(1, n)
    old = range(n - 1)
    masks = {
        red: [sum(1 << v for v in c) for c in cliques(old, cap, red_edge, red)]
        for red in (True, False)
    }
    full = (1 << len(old)) - 1
    admissible = []
    for star in range(full + 1):
        if any(star & c == c for c in masks[True]):
            continue
        if any((full ^ star) & c == c for c in masks[False]):
            continue
        admissible.append(star)
    original = sum(1 << v for v in old if red_edge(v, n - 1))
    assert admissible == [original]
    print(f"Order {n}: uniform marginals in both colors, {len(admissible)}/{full + 1} replacements.")


if __name__ == "__main__":
    check_triangle_deficit()
    parameters = [(4, 1), (5, 1), (6, 2), (7, 2), (8, 4), (9, 4)]
    for r, h in parameters:
        check_quotient(r, h)
    print(f"Five-cycle quotient: caps, maximum supports, and all 32 markings in {len(parameters)} cases.")
    check_extremizer(5, 2, lambda u, v: (v - u) % 5 in (1, 4))
    squares = {i * i % 17 for i in range(1, 17)}
    check_extremizer(17, 3, lambda u, v: (v - u) % 17 in squares)
