"""Exact checks for unequal Ramsey gluing and seeds containing prescribed cliques."""

from fractions import Fraction
from itertools import combinations

from verify_critical_four_cliques import witness_adjacency
from verify_extension_growth import log_bounds


def check_rectangle_moment():
    # A red four-cycle on one side; a red triangle on the other.
    row_pairs = ((0, 1), (1, 2), (2, 3), (0, 3))
    rectangles = [sum(1 << (3 * i + j) for i in pair for j in range(3))
                  for pair in row_pairs]
    realizations = 1 << 12
    mean = second = avoiding = 0
    for red_edges in range(realizations):
        hits = sum((red_edges & rectangle) == rectangle for rectangle in rectangles)
        avoiding += hits == 0
        normalized = 16 * hits  # Four equiprobable rectangles, each successful with probability 1/64.
        mean += normalized
        second += normalized**2
    overlaps = sum(2**(len(set(p) & set(q)) * 3) for p in row_pairs for q in row_pairs)
    assert Fraction(mean, realizations) == 1
    assert Fraction(second, realizations) == Fraction(overlaps, 16) == Fraction(81, 4)
    assert Fraction(avoiding, realizations) == Fraction(3871, 4096)


def check_rate():
    g, h, alpha = Fraction(22, 100), Fraction(88, 100), Fraction(802, 1000)
    entropy_upper = (1 + g) * log_bounds(1 + g)[1] + g * log_bounds(1 / g)[1]
    b1_lower = alpha - entropy_upper
    b2 = alpha * (1 - h)
    assert b1_lower > 0 and b2 > 0 and g + h == Fraction(11, 10)
    assert b1_lower * g + b2 * h > g * h * log_bounds(2)[1]


def check_balanced_seed():
    red = witness_adjacency()
    n = len(red)
    full = (1 << n) - 1
    anchors = (4, 8, 11, 17, 27, 28)
    extra = (34, 26, 41)
    def is_red(i, j):
        return bool(red[i] & (1 << j))

    assert all(is_red(i, j) for i, j in combinations(anchors[:3], 2))
    assert all(not is_red(i, j) for i, j in combinations(anchors[3:], 2))
    links = {}
    for triple in combinations(range(n), 3):
        colors = {is_red(i, j) for i, j in combinations(triple, 2)}
        if len(colors) == 1:
            color = colors.pop()
            links[triple] = sum(1 << v for v in range(n) if v not in triple
                                 and all(is_red(v, u) == color for u in triple))

    def is_maximal_seed(vertices):
        mask = sum(1 << v for v in vertices)
        covered = 0
        for triple in combinations(sorted(vertices), 3):
            covered |= links.get(triple, 0)
        return not covered & mask and (mask | covered) == full

    outside = [v for v in range(n) if v not in anchors]
    assert is_maximal_seed(anchors + extra)
    tested = 0
    for size in range(3):
        for addition in combinations(outside, size):
            assert not is_maximal_seed(anchors + addition)
            tested += 1
    assert tested == 667


def check_cube_construction():
    # K=5, two binary coordinates. All square colorings except all-red obey the face rule.
    fixed = range(2)
    pairs = ((2, 3), (4, 5))
    blue_anchor = range(6, 10)
    square = range(10, 14)
    square_edges = list(combinations(square, 2))
    seed, host = tuple(range(10)), tuple(range(14))

    def has_clique(graph, vertices, size, color):
        if len(vertices) < size:
            return False
        if size <= 1:
            return True
        for i, v in enumerate(vertices):
            neighbors = tuple(w for w in vertices[i + 1:] if ((v, w) in graph) == color)
            if has_clique(graph, neighbors, size - 1, color):
                return True
        return False

    for coloring in range(2**len(square_edges)):
        graph = set(combinations(range(6), 2)) - set(pairs)
        for b in blue_anchor:
            graph.update((z, b) for z in range(6) if z != b % 2)
            graph.update((b, vertex) for vertex in square)
        for x, vertex in enumerate(square):
            graph.update((z, vertex) for z in fixed)
            for i, endpoints in enumerate(pairs):
                graph.add((endpoints[(x >> i) & 1], vertex))
        graph.update(edge for i, edge in enumerate(square_edges) if coloring & (1 << i))
        assert all(not has_clique(graph, seed, 5, c) for c in (False, True))
        assert all(has_clique(graph, seed + (v,), 5, True) for v in square)
        assert not has_clique(graph, host, 6, False)
        assert has_clique(graph, host, 6, True) == (coloring == 63)


if __name__ == "__main__":
    check_rectangle_moment()
    check_rate()
    check_balanced_seed()
    check_cube_construction()
    print("Verified 4,096 cross colorings, the 10% unequal-clique threshold, "
          "the nine-vertex seed minimum, and all 64 colored-square seed constructions.")
