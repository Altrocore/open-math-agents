"""Finite checks for Ramsey neighborhood multiplicity and uniform extensions."""

from itertools import combinations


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


def check_four_clones_of_cycle():
    seed = range(5)
    clones = range(5, 9)
    pairs = list(combinations(clones, 2))
    checked = 0
    for template in range(1 << len(seed)):
        for bits in range(1 << len(pairs)):
            red = {(i, j) for i, j in combinations(seed, 2) if paley_red(5, i, j)}
            red.update((i, j) for i in seed for j in clones if template & (1 << i))
            red.update(edge for bit, edge in enumerate(pairs) if bits & (1 << bit))
            assert next(monochromatic_sets(range(9), 4, lambda i, j: (i, j) in red), None)
            checked += 1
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


if __name__ == "__main__":
    assert 2401**2401 < 2**998 * 201**201 * 2200**2200
    check_uniform_extension(3, 5)
    check_uniform_extension(4, 17)
    hosts = check_four_clones_of_cycle()
    templates = check_paley_templates()
    print(f"Verified {hosts} four-clone hosts, {templates} Paley templates, "
          "both sharp uniform extensions, and the entropy certificate.")
