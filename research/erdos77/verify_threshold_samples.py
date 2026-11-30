"""Check the finite counts in the Ramsey threshold sampling argument."""

from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb


def check_triangle_sample():
    squares = {x * x % 17 for x in range(1, 17)}

    def homogeneous(vertices):
        return len({(j - i) % 17 in squares for i, j in combinations(vertices, 2)}) == 1

    top = sum(map(homogeneous, combinations(range(17), 3)))
    assert not any(map(homogeneous, combinations(range(17), 4)))
    assert top == comb(17, 3) - 17 * 8 * 8 // 2 == 136
    assert comb(6, 3) - 6 * 2 * 3 // 2 == 2
    restricted_mean = Fraction(top * comb(6, 3), comb(17, 3))
    assert restricted_mean == 4 and restricted_mean / 2 == 2


def check_occupancies():
    edges = list(combinations(range(4), 2))
    for coloring in product(range(2), repeat=len(edges)):
        colors = dict(zip(edges, coloring))

        def homogeneous(vertices):
            return len({colors[e] for e in combinations(vertices, 2)}) == 1

        triangles = sum(map(homogeneous, combinations(range(4), 3)))
        four_cliques = int(homogeneous(range(4)))
        total = Fraction(0)
        for labels in product(range(4), repeat=4):
            pairs = list(combinations(labels, 2))
            fixed = {colors[min(i, j), max(i, j)] for i, j in pairs if i != j}
            if len(fixed) > 1:
                continue
            within = sum(i == j for i, j in pairs)
            total += Fraction(1 if fixed else 2, 2**within)
        assert total == 24 * four_cliques + 18 * triangles + 15 + Fraction(4, 32)


def check_four_clique_interval():
    n = 42
    edges = comb(n, 2)
    triangles = comb(n, 3) - n * 17 * 24 // 2
    density_bound = Fraction(100, 3377)
    four_cliques = ceil((n**4 * density_bound - 18 * triangles
                         - Fraction(5, 2) * edges - Fraction(n, 32)) / 24)
    assert (triangles, four_cliques) == (2912, 1566)
    factor = Fraction(comb(18, 4), 9 * comb(n, 4))
    assert factor * four_cliques == Fraction(17748, 3731)
    assert factor * triangles == Fraction(1088, 123)


if __name__ == "__main__":
    check_triangle_sample()
    check_occupancies()
    check_four_clique_interval()
    print("Triangle sampling ratio 2. Four-clique ratio between 17748/3731 and 1088/123.")
