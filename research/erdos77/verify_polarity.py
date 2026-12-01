"""Exact small-dimensional checks for the ordered binary polarity arguments."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import comb, prod
from operator import xor


def pairing(vector, functional):
    return (vector & functional).bit_count() % 2


def span(vectors):
    elements = {0}
    for vector in vectors:
        elements |= {element ^ vector for element in elements}
    return elements


def labels(dim, diagonal):
    return [(a, b) for a in range(1, 2**dim) for b in range(2**dim)
            if pairing(a, b) == diagonal]


def blue_edges(vertices):
    return {(i, j) for i, j in combinations(range(len(vertices)), 2)
            if pairing(vertices[i][0], vertices[j][1])}


def check_residual(dim, size, diagonal):
    population = labels(dim, diagonal)
    certified = []
    for vertices in product(population, repeat=size):
        if blue_edges(vertices):
            continue
        if all(len(span(v[col] for v in vertices)) == 2**size for col in (0, 1)):
            certified.append(vertices)

    edges = comb(size, 2)
    probability = Fraction(1, 2**edges)
    for i in range(size):
        probability *= Fraction(2**dim - 2**i, 2**dim - 1)
    if diagonal == 0:
        probability *= (1 - Fraction(2**size, 2**dim)) ** size
    assert len(certified) == probability * len(population)**size

    for overlap in range(size + 1):
        for shared in combinations(range(size), overlap):
            completions = Counter(tuple(v[i] for i in shared) for v in certified)
            for count in completions.values():
                assert count * 2**(edges - comb(overlap, 2)) <= len(population)**(size-overlap)
    return len(certified)


def extend_to_full_rank(vertices, dim):
    """Append red common neighbors outside the accumulated first-vector span."""
    current = span(a for a, _ in vertices)
    extended = list(vertices)
    for index in range(dim):
        a = 1 << index
        if a in current:
            continue
        b = next(b for b in range(2**dim)
                 if pairing(a, b) and all(not pairing(w, b) for w in current))
        extended.append((a, b))
        current |= {w ^ a for w in current}
    return extended


def check_anchors(dim):
    population = labels(dim, 1)
    eligible = Counter()
    for x, y in product(population, repeat=2):
        ax, bx = x
        ay, by = y
        if not pairing(ax, by):
            continue
        if ax == ay:
            extended = extend_to_full_rank([x, y], dim)
            assert len(extended) == dim + 1 and blue_edges(extended) == {(0, 1)}
            eligible["repeated"] += 1
            continue
        diff = ax ^ ay
        for au in range(1, 2**dim):
            if au == diff or pairing(au, bx) or pairing(au, by):
                continue
            av = au ^ diff
            assert len(span([au, ax, av])) == 8
            # The covector of the first vertex is never evaluated on an earlier vertex.
            bu = next(b for b in range(2**dim) if pairing(au, b))
            choices = [b for b in range(2**dim)
                       if pairing(av, b) and not pairing(au, b) and not pairing(ax, b)]
            assert len(choices) == 2**(dim-3)
            for bv in choices:
                extended = extend_to_full_rank([(au, bu), x, (av, bv), y], dim)
                assert len(extended) == dim + 1 and blue_edges(extended) == {(1, 3)}
                eligible["distinct"] += 1
    assert all(eligible[kind] > 0 for kind in ("repeated", "distinct"))
    return dict(eligible)


def check_channel_characters():
    """Compare the noisy one-row probabilities with the character expansion."""
    dim = 3
    nonzero = range(1, 2**dim)
    cases = 0
    for previous in product(nonzero, repeat=3):
        for current in nonzero:
            allowed = [b for b in range(2**dim) if pairing(current, b)]
            for v0, v1 in [(3, 1), (1, 3), (2, 2), (4, 0), (0, 4)]:
                # Acceptance weights are in quarters. Divide out the mean per edge.
                average = sum(
                    prod((v0, v1)[pairing(a, b)] for a in previous)
                    for b in allowed
                ) * Fraction(2, v0 + v1)**len(previous) / len(allowed)
                rho = Fraction(v0 - v1, v0 + v1)
                expansion = Fraction(0)
                for size in range(len(previous) + 1):
                    for subset in combinations(previous, size):
                        total = reduce(xor, subset, 0)
                        expansion += rho**size * (int(total == 0) - int(total == current))
                assert average == expansion
                cases += 1
    return cases


def check_mixed_quotient(dim, rank):
    """Condition on the red/blue evaluations on the first rank basis elements."""
    mask = 2**rank - 1
    z = 1
    records = []
    for a, b in labels(dim, 1):
        if a <= mask or (b & mask) != z:
            continue
        quotient = (a >> rank, (b ^ z) >> rank, 1 ^ pairing(a, z))
        records.append(((a, b), quotient))
    counts = Counter(quotient for _, quotient in records)
    expected = {(a, b, pairing(a, b))
                for a in range(1, 2**(dim - rank)) for b in range(2**(dim - rank))}
    assert set(counts) == expected and set(counts.values()) == {2**(rank - 1)}
    for ((a, _), (qa, _, diagonal)), ((_, b), (_, qb, _)) in product(records, repeat=2):
        assert bool(pairing(a, b)) == (pairing(qa, qb) == diagonal)
    return len(counts)


if __name__ == "__main__":
    for dim, size, diagonal in [(3, 3, 1), (3, 2, 0), (3, 3, 0)]:
        count = check_residual(dim, size, diagonal)
        print(f"dimension {dim}, size {size}, diagonal {diagonal}: {count} certified tuples")
    for dim in (3, 4):
        print(f"dimension {dim}, completions with a unique blue edge: {check_anchors(dim)}")
    print(f"noisy input rows with exact character sums: {check_channel_characters()}")
    for dim, rank in [(4, 1), (4, 2), (5, 3)]:
        count = check_mixed_quotient(dim, rank)
        print(f"dimension {dim} after rank {rank} prefix: {count} equiprobable projected labels")
