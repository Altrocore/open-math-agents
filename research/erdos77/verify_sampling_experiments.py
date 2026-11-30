"""Small independent checks of the biased blow-up formula and the five-cycle construction."""

from fractions import Fraction
from itertools import combinations, product


def check_biased_blowup():
    vertices = range(4)
    edges = tuple(combinations(vertices, 2))
    bias = [Fraction(i, 8) for i in (1, 3, 5, 7)]
    for bits in product((0, 1), repeat=len(edges)):
        colors = dict(zip(edges, bits))
        prob = lambda v, c: bias[v] if c else 1 - bias[v]
        direct = Fraction()
        for labels in product(vertices, repeat=4):
            for c in (0, 1):
                weight = Fraction(1)
                for u, v in combinations(labels, 2):
                    if u == v:
                        weight *= prob(u, c)
                    elif colors[tuple(sorted((u, v)))] != c:
                        weight = 0
                        break
                direct += weight
        grouped = sum(prob(v, c) ** 6 for v in vertices for c in (0, 1))
        for (u, v), c in colors.items():
            a, b = prob(u, c), prob(v, c)
            grouped += 6 * a * b + 4 * (a**3 + b**3)
        for triple in combinations(vertices, 3):
            triple_colors = {colors[e] for e in combinations(triple, 2)}
            if len(triple_colors) == 1:
                c = triple_colors.pop()
                grouped += 12 * sum(prob(v, c) for v in triple)
        if len(set(bits)) == 1:
            grouped += 24
        assert grouped == direct


def check_cycle_extensions():
    # Begin with one vertex. Each pair counts red and blue top cliques matched by a star.
    choices = {(1, 0), (0, 1)}
    for level in (1, 2):
        outputs = set()
        for parts in product(choices, repeat=5):
            red = sum(parts[i][0] * parts[(i + 1) % 5][0] for i in range(5))
            blue = sum(parts[i][1] * parts[(i + 2) % 5][1] for i in range(5))
            outputs.add((red, blue))
        minimum = 2 ** (2**level - 1)
        assert min(a + b for a, b in outputs) == minimum
        assert {(minimum, 0), (0, minimum)} <= outputs
        # Larger coordinates cannot improve any later minimum.
        choices = {(a, b) for a, b in outputs if not any(
            (c, d) != (a, b) and c <= a and d <= b for c, d in outputs
        )}


if __name__ == "__main__":
    check_biased_blowup()
    check_cycle_extensions()
    print("Biased blow-up identity verified on every labeled four-vertex coloring.")
    print("Minimum extension counts on C5 and its lexicographic square are 2 and 8.")
