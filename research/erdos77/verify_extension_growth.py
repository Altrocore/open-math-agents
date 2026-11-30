"""Finite checks for Ramsey neighborhood multiplicity and uniform extensions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


def log_bounds(value):
    """Enclose ln(value) by summing the atanh series on [1,2]."""
    value = Fraction(value)
    assert value >= 1
    powers_of_two = 0
    while value > 2:
        value /= 2
        powers_of_two += 1

    def series(x):
        z = (x - 1) / (x + 1)
        lower = 2 * sum(z**j / j for j in range(1, 20, 2))
        return lower, lower + 2 * z**21 / (21 * (1 - z*z))

    lower, upper = series(value)
    log_two_lo, log_two_hi = series(Fraction(2))
    return lower + powers_of_two * log_two_lo, upper + powers_of_two * log_two_hi


def check_rate_bounds():
    a, b = Fraction(10051, 100000), Fraction(11, 10)
    entropy_upper = a * log_bounds(1 + b/a)[1] + b * log_bounds(1 + a/b)[1]
    digit_cost = (1 + log_bounds(100000)[1]) / 100000
    assert entropy_upper + digit_cost < Fraction(3457, 10000)
    node_rate = log_bounds(2)[0]/2 - log_bounds(300000)[1]/30000
    assert node_rate > Fraction(3461, 10000)
    assert log_bounds(2)[0] / 2 - Fraction(3457, 10000) > Fraction(1, 2000)
    cutoff = Fraction(3, 100)
    mean_lower = log_bounds(Fraction(11, 10))[0] * log_bounds(2)[0] / 2
    maximum_upper = Fraction(17, 10) * log_bounds(2)[1]
    assert (mean_lower - cutoff) / (maximum_upper - cutoff) > Fraction(1, 400)


def paley_red(order, left, right):
    squares = {i * i % order for i in range(1, order)}
    return (left - right) % order in squares


def monochromatic_sets(vertices, size, red):
    for clique in combinations(vertices, size):
        colors = {red(i, j) for i, j in combinations(clique, 2)}
        if len(colors) == 1:
            yield clique, colors.pop()


def check_uniform_extension(k, order):
    seed = range(order)
    red_seed = {(i, j) for i, j in combinations(seed, 2) if paley_red(order, i, j)}
    assert not list(monochromatic_sets(seed, k, lambda i, j: (i, j) in red_seed))

    def red(i, j):
        if j < order:
            return (i, j) in red_seed
        if i < order:
            return j < order + k
        if j < order + k:
            return False
        if i >= order + k:
            return True
        return j - i != k

    vertices = range(order + 2 * k)
    assert not list(monochromatic_sets(vertices, k + 1, red))
    signatures = [tuple(red(i, j) for i in seed) for j in vertices[order:]]
    assert signatures.count((True,) * order) == signatures.count((False,) * order) == k

    if k == 3:
        # Exhaust all new stars on the eleven-vertex graph attaining the bound.
        cliques = [(sum(1 << v for v in clique), color)
                   for clique, color in monochromatic_sets(vertices, k, red)]
        for star in range(1 << len(vertices)):
            assert any((star & clique) == (clique if color else 0) for clique, color in cliques)


def check_cycle_templates():
    seed = range(5)
    red_seed = {(i, j) for i, j in combinations(seed, 2) if paley_red(5, i, j)}
    checked = 0
    for template in range(1 << len(seed)):
        caps = []
        for color in (True, False):
            part = [i for i in seed if bool(template & (1 << i)) == color]
            has_edge = any((edge in red_seed) == color for edge in combinations(part, 2))
            caps.append(2 if has_edge else int(bool(part)))
        assert max(caps) == 2
        # At least one Ramsey argument is 2, and R(2,j)=j.
        maximum = max(4 - cap for cap in caps) - 1
        for count in {maximum, maximum + 1, 4}:
            clones = range(5, 5 + count)
            pairs = list(combinations(clones, 2))
            cross = {(i, j) for i in seed for j in clones if template & (1 << i)}
            avoids = False
            for bits in range(1 << len(pairs)):
                red = red_seed | cross
                red.update(edge for bit, edge in enumerate(pairs) if bits & (1 << bit))
                cliques = monochromatic_sets(range(5 + count), 4, lambda i, j: (i, j) in red)
                if next(cliques, None) is None:
                    avoids = True
                if count == 4:
                    checked += 1
            assert avoids == (count == maximum)
    return checked


def check_paley_templates():
    order = 17
    full = (1 << order) - 1
    # Supersets of red and blue triangles can be marked using only 14 free bits.
    contains = {color: bytearray(1 << order) for color in (False, True)}
    for triple, color in monochromatic_sets(range(order), 3, lambda i, j: paley_red(order, i, j)):
        forced = sum(1 << i for i in triple)
        free = full ^ forced
        extra = free
        while True:
            contains[color][forced | extra] = 1
            if not extra:
                break
            extra = (extra - 1) & free
    assert all(contains[True][red] or contains[False][full ^ red] for red in range(full + 1))
    return full + 1


def check_maximal_paley_seeds():
    vertices = range(17)
    red = {(i, j) for i, j in combinations(vertices, 2) if paley_red(17, i, j)}
    triples = [sum(1 << i for i in clique)
               for clique, _ in monochromatic_sets(vertices, 3, lambda i, j: (i, j) in red)]
    seeds = set()
    extendible = set()
    for size in range(7):
        for chosen in combinations(vertices, size):
            mask = sum(1 << i for i in chosen)
            if any(mask & triple == triple for triple in triples):
                continue
            assert size < 6
            seeds.add(mask)
            extendible.update(mask ^ (1 << i) for i in chosen)
    profiles = Counter()
    for mask in seeds - extendible:
        seed = [i for i in vertices if mask & (1 << i)]
        multiplicities = Counter(
            tuple((min(i, j), max(i, j)) in red for i in seed)
            for j in vertices if j not in seed
        )
        assert max(multiplicities.values()) <= 3
        profiles[len(seed), len(multiplicities), max(multiplicities.values())] += 1
    assert profiles == {(4, 10, 2): 136, (4, 13, 1): 68, (5, 12, 1): 272}
    return dict(sorted(profiles.items()))


if __name__ == "__main__":
    assert 2401**2401 < 2**998 * 201**201 * 2200**2200
    check_rate_bounds()
    check_uniform_extension(3, 5)
    check_uniform_extension(4, 17)
    hosts = check_cycle_templates()
    templates = check_paley_templates()
    maximal_profiles = check_maximal_paley_seeds()
    print(f"Verified {hosts} four-clone hosts, {templates} Paley templates, "
          "all 32 template-specific cycle thresholds, both sharp uniform extensions, "
          "and the entropy, density and query-tree constants.")
    print(f"Maximal Paley seeds by (size, distinct signatures, maximum multiplicity): {maximal_profiles}")
