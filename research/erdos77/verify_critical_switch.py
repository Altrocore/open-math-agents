#!/usr/bin/env python3
"""Exact partial antipodal lift of McKay's pinned 42-vertex Ramsey witness."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from verify_catalogue_factors import decode_graph6

from verify_critical_four_cliques import witness_adjacency


CATALOGUE_URL = "https://users.cecs.anu.edu.au/~bdm/data/r55_42some.g6"
CATALOGUE_SHA256 = "067902e853d87b49bcef0d1d4c0e3bbadd238ee18bc65341b079a3ca4780eccb"


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def index(bit):
    return bit.bit_length() - 1


def cliques(adjacency, candidates, size):
    """Yield each clique as a mask, choosing vertices in increasing order."""
    if not size:
        yield 0
    while size and candidates.bit_count() >= size:
        bit = candidates & -candidates
        candidates ^= bit
        for tail in cliques(adjacency, candidates & adjacency[index(bit)], size - 1):
            yield tail | bit


def complement(adjacency):
    all_vertices = (1 << len(adjacency)) - 1
    return [all_vertices ^ row ^ (1 << v) for v, row in enumerate(adjacency)]


def negative_clauses(red, target):
    n = len(red)
    all_labels = (1 << n) - 1
    supports = 0
    clauses = set()
    for root in range(n - target + 1):
        later = all_labels ^ ((1 << (root + 1)) - 1)
        # Normalize the root's row to blue. A triangle with the root
        # then has the sign of its remaining edge in the normalized link.
        link = [
            row ^ red[root] ^ (all_labels if red[root] >> v & 1 else 0)
            for v, row in enumerate(red)
        ]
        for color, adjacency in enumerate((complement(link), link)):
            for tail in cliques(adjacency, later, target - 1):
                support = tail | (1 << root)
                negative = tail & (red[root] if not color else ~red[root])
                clauses.update((negative, support ^ negative))
                supports += 1
    return supports, clauses


def optimum(n, clauses):
    """Enumerate feasible sets, removing impossible roots and pair conflicts."""
    assert 0 not in clauses
    compatible = [(1 << n) - 1 for _ in range(n)]
    forbidden_vertices = 0
    large_clauses = []
    for clause in clauses:
        size = clause.bit_count()
        if size == 1:
            forbidden_vertices |= clause
        elif size == 2:
            u, v = bits(clause)
            compatible[index(u)] &= ~v
            compatible[index(v)] &= ~u
        else:
            large_clauses.append(clause)
    available = ((1 << n) - 1) ^ forbidden_vertices
    large_clauses = [clause for clause in large_clauses
                     if clause & available == clause]
    best = 0
    nodes = 0

    def visit(chosen, remaining):
        nonlocal best, nodes
        nodes += 1
        if chosen.bit_count() > best.bit_count():
            best = chosen
        while chosen.bit_count() + remaining.bit_count() > best.bit_count():
            bit = remaining & -remaining
            remaining ^= bit
            extended = chosen | bit
            if all(extended & clause != clause for clause in large_clauses):
                visit(extended, remaining & compatible[index(bit)])

    visit(0, available)
    return best, nodes


def explicit_lift(red, negative, antipodal=0):
    labels = [(u, 0) for u in range(len(red))]
    labels.extend((index(bit), 1) for bit in bits(negative))
    lifted = [0] * len(labels)
    for i, (u, x) in enumerate(labels):
        for j, (v, y) in enumerate(labels[:i]):
            color = antipodal if u == v else (red[u] >> v & 1) ^ x ^ y
            if color:
                lifted[i] |= 1 << j
                lifted[j] |= 1 << i
    return lifted


def check_optimum(red):
    # Recheck the base and the winning partial lift directly in both colors.
    assert len(red) == 42
    n = len(red)
    all_labels = (1 << n) - 1
    for adjacency in (red, complement(red)):
        assert next(cliques(adjacency, all_labels, 5), None) is None
    supports, clauses = negative_clauses(red, 6)
    # Independent pair-clause characterization. The two negatives retain
    # their common edge color, and each must see the four positives in the
    # opposite base color. The positives form a clique in the common color.
    blue = complement(red)
    direct_pairs = set()
    for u, v in combinations(range(n), 2):
        same, opposite = (red, blue) if red[u] >> v & 1 else (blue, red)
        if next(cliques(same, opposite[u] & opposite[v], 4), None) is not None:
            direct_pairs.add((1 << u) | (1 << v))
    assert direct_pairs == {clause for clause in clauses if clause.bit_count() == 2}
    witness, nodes = optimum(n, clauses)
    labels = tuple(index(bit) for bit in bits(witness))

    # Independent upper replay. Any larger feasible set would contain a
    # feasible (optimum + 1)-set. Enumerate only candidates permitted by
    # singleton and pair clauses, then test larger clauses if necessary.
    allowed = all_labels
    pair_adjacency = [all_labels ^ (1 << v) for v in range(n)]
    other_clauses = set()
    for clause in clauses:
        if clause.bit_count() == 1:
            allowed &= ~clause
        elif clause.bit_count() == 2:
            u, v = bits(clause)
            pair_adjacency[index(u)] &= ~v
            pair_adjacency[index(v)] &= ~u
        else:
            other_clauses.add(clause)
    pair_only = True
    for candidate in cliques(pair_adjacency, allowed, len(labels) + 1):
        pair_only = False
        assert any(candidate & clause == clause for clause in other_clauses)
    for antipodal in (0, 1):
        lift = explicit_lift(red, witness, antipodal)
        for adjacency in (lift, complement(lift)):
            assert next(cliques(adjacency, (1 << len(lift)) - 1, 6), None) is None
    return labels, pair_only, supports, clauses, nodes


def check_catalogue(path):
    data = path.read_bytes()
    if sha256(data).hexdigest() != CATALOGUE_SHA256:
        raise ValueError(f"catalogue checksum mismatch for {CATALOGUE_URL}")
    records = data.splitlines()
    assert len(records) == len(set(records)) == 328
    assert decode_graph6(records[87], 42) == witness_adjacency()
    maxima = Counter()
    pair_only_count = 0
    examples = {}
    for line_number, record in enumerate(records, 1):
        labels, pair_only, _, _, _ = check_optimum(decode_graph6(record, 42))
        size = len(labels)
        maxima[size] += 1
        pair_only_count += pair_only
        examples.setdefault(size, (line_number, labels))
    assert maxima == {3: 328} and pair_only_count == 328
    print(f"Exact maximum negative copies across 328 entries: {sorted(maxima.items())}")
    print(f"Singleton/pair clauses alone certify the upper bound on {pair_only_count} entries.")
    for size, (line_number, labels) in sorted(examples.items()):
        print(f"Optimum {size}: example line {line_number}, labels {labels}")
    # Complementing the base complements each cross-label lift edge and
    # swaps the two target colors. Antipodal edges are irrelevant to K6.
    print(f"With the 328 complements included: {sorted((k, 2*v) for k, v in maxima.items())}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalogue", type=Path, help=f"path to {CATALOGUE_URL}")
    args = parser.parse_args()
    if args.catalogue:
        check_catalogue(args.catalogue)
        return

    labels, pair_only, supports, clauses, nodes = check_optimum(witness_adjacency())
    histogram = sorted(Counter(c.bit_count() for c in clauses).items())
    assert (supports, histogram) == (10292, [(2, 728), (3, 1640), (4, 1549)])
    assert labels == (0, 1, 5) and pair_only
    print(f"Switchable supports: {supports}")
    print(f"Distinct negative clauses by size: {histogram}")
    print(f"Optimum negative copies: {len(labels)}; total order: {42 + len(labels)}; search nodes: {nodes}")
    print(f"Witness labels (zero-based): {labels}")


if __name__ == "__main__":
    main()
