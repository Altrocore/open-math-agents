#!/usr/bin/env python3
"""Finite checks for the dependent-clique overlap bound and example."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import factorial, prod


def check_weighted_overlap():
    checked = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for signing in range(1 << len(pairs)):
            edges = {pair for i, pair in enumerate(pairs) if signing >> i & 1}
            support = sorted({v for pair in edges for v in pair})
            k = len(edges)
            missing_ordered = len(support) * (len(support) - 1) - 2 * k
            for v in range(3, len(support) + 1):
                # For w=1/2 the left side of (2) is weighted / 2^binom(v,2).
                # Squaring and clearing this denominator leaves integers.
                weighted = sum(1 << sum(pair in edges for pair in combinations(vertices, 2))
                               for vertices in combinations(support, v))
                squared = (factorial(v) * weighted) ** 2
                edge_term = 2 * k * (1 << (v - 1))
                assert squared <= (edge_term + missing_ordered) ** v
                assert squared <= (edge_term + 4 * k * k) ** v
                checked += 1
    return checked


def classes_of(edge):
    return tuple(v // 2 for v in edge)


def dependent(edge, other):
    left, right = classes_of(edge)
    next_left, next_right = classes_of(other)
    if left == right or next_left == next_right:
        return bool(set(edge) & set(other))
    return (left, right) == (next_left, next_right)


def check_block_example():
    vertices = range(6)
    pairs = list(combinations(vertices, 2))
    class_pairs = list(combinations(range(3), 2))
    nonneighbors = {
        edge: [other for other in pairs if other != edge and not dependent(edge, other)]
        for edge in pairs
    }
    fibers = {edge: defaultdict(Counter) for edge in pairs}
    collection_parities = Counter()
    for coins in product((0, 1), repeat=9):
        sigma = coins[:6]
        tau = dict(zip(class_pairs, coins[6:]))
        red = {}
        for edge in pairs:
            u, v = edge
            a, b = classes_of(edge)
            disagreement = sigma[u] ^ sigma[v]
            red[edge] = disagreement if a == b else int(disagreement == tau[a, b])

        for edge in pairs:
            context = tuple(red[other] for other in nonneighbors[edge])
            fibers[edge][context][red[edge]] += 1

        occupied = Counter()
        for size in range(2, 7):
            for clique in combinations(vertices, size):
                if not all(red[edge] for edge in combinations(clique, 2)):
                    continue
                used_classes = {v // 2 for v in clique}
                if len(used_classes) < 2:
                    continue
                assert len(clique) == len(used_classes)
                occupied[tuple(sorted(used_classes))] += 1
                signs = {v // 2: sigma[v] for v in clique}
                assert all(tau[a, b] == signs[a] ^ signs[b]
                           for a, b in combinations(sorted(used_classes), 2))

        for classes in (*class_pairs, (0, 1, 2)):
            predicted = 0
            for values in product((0, 1), repeat=len(classes)):
                signs = dict(zip(classes, values))
                if all(tau[a, b] == signs[a] ^ signs[b] for a, b in combinations(classes, 2)):
                    predicted += prod(sigma[2 * a:2 * a + 2].count(signs[a]) for a in classes)
            assert occupied[classes] == predicted

        # These two collections have no connecting dependency edge, but their
        # XORs are both the shared internal relation in class zero.
        first = ((0, 2), (1, 2))
        second = ((0, 4), (1, 4))
        assert all(not dependent(u, v) for u in first for v in second)
        collection_parities[(red[first[0]] ^ red[first[1]],
                             red[second[0]] ^ red[second[1]])] += 1

    checked = 0
    for contexts in fibers.values():
        for counts in contexts.values():
            assert counts[0] == counts[1] > 0
            checked += 1
    assert collection_parities == {(0, 0): 256, (1, 1): 256}
    return checked


def main():
    overlap_cases = check_weighted_overlap()
    contexts = check_block_example()
    assert (overlap_cases, contexts) == (2856, 408)
    print(f"Verified {overlap_cases} graph-and-size cases of the overlap inequality.")
    print(f"Verified {contexts} conditional nonneighbor contexts across all 512 block outcomes.")
    print("All spanning red cliques obey the class and sign restrictions.")
    print("Two nonadjacent edge collections have identical uniform parity.")


if __name__ == "__main__":
    main()
