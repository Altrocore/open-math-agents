#!/usr/bin/env python3
"""Replay exact labeled counts and extensions from pinned McKay catalogues."""

from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import comb, factorial
from pathlib import Path

from verify_catalogue_factors import clique_masks, decode_graph6, vertices


SOURCE = "https://users.cecs.anu.edu.au/~bdm/data/"
DIRECTORY = Path(__file__).with_name("certificates") / "extremal_counts"
CATALOGUE = {
    15: (640, "53a46ba21cb16805eb07775b60746f783864388538368955e72cbdae5ae8f4e1"),
    16: (2, "b9a7c89cf999d64c976c877891d06f828ce2e846f5ddfa72bb402f2ddd57b927"),
    17: (1, "23f8802eed6281e1b40c7ec157f687d67624c6a327a513b003bce93e33e9214c"),
}


def graph_invariant(graph):
    degrees = [row.bit_count() for row in graph]
    return tuple((degrees[v], tuple(sorted(degrees[u] for u in vertices(row))))
                 for v, row in enumerate(graph))


def isomorphisms(left, right, first_only=False):
    """Exact adjacency-preserving bijections, with invariant-based pruning."""
    if len(left) != len(right):
        return 0
    n = len(left)
    source = graph_invariant(left)
    target = graph_invariant(right)
    if Counter(source) != Counter(target):
        return 0

    def visit(domains):
        if not domains:
            return 1
        vertex = min(domains, key=lambda v: domains[v].bit_count())
        total = 0
        for image_vertex in vertices(domains[vertex]):
            image = 1 << image_vertex
            link = right[image_vertex]
            rest = {
                v: domain & ~image & (link if left[vertex] >> v & 1 else ~link)
                for v, domain in domains.items() if v != vertex
            }
            if all(rest.values()):
                total += visit(rest)
                if first_only and total:
                    break
        return total

    return visit({v: sum(1 << u for u, label in enumerate(target) if label == signature)
                  for v, signature in enumerate(source)})


def labeled_size(graph):
    return factorial(len(graph)) // isomorphisms(graph, graph)


def induced(graph, keep):
    return [sum(((graph[v] >> w) & 1) << j for j, w in enumerate(keep))
            for v in keep]


def catalogue(n):
    filename = f"r44_{n}.g6"
    raw = (DIRECTORY / filename).read_bytes()
    count, digest = CATALOGUE[n]
    assert sha256(raw).hexdigest() == digest, SOURCE + filename
    rows = raw.splitlines()
    assert len(rows) == len(set(rows)) == count
    return [decode_graph6(row, n) for row in rows]


def proportion(n, count):
    return Fraction(count, 1 << comb(n, 2))


def check_small():
    """Exhaust all fair edge signings for the order-three and -five counts."""
    counts = []
    for n in (3, 5):
        pairs = list(combinations(range(n), 2))
        triangles = [sum(1 << pairs.index(pair) for pair in combinations(triangle, 2))
                     for triangle in combinations(range(n), 3)]
        count = sum(all(signing & mask not in (0, mask) for mask in triangles)
                    for signing in range(1 << len(pairs)))
        counts.append(count)
    assert counts == [6, 12]
    return proportion(5, counts[1]) / proportion(3, counts[0])


def main():
    assert check_small() == Fraction(1, 64)
    print("q_3(5) / q_3(3) = 1/64")
    tables = {n: catalogue(n) for n in CATALOGUE}
    counts = {}
    for n, graphs in tables.items():
        classes = defaultdict(list)
        full = (1 << n) - 1
        for graph in graphs:
            blue = [full ^ row ^ (1 << v) for v, row in enumerate(graph)]
            for color in (graph, blue):
                assert next(clique_masks(color, 4, full), None) is None
            signature = tuple(sorted(graph_invariant(graph)))
            assert all(not isomorphisms(old, graph, first_only=True) for old in classes[signature])
            classes[signature].append(graph)
        counts[n] = sum(map(labeled_size, graphs))
    assert counts == {15: 740252665152000, 16: 5230697472000, 17: 2615348736000}
    print(f"Labeled order-15, 16, 17 counts: {counts}")
    top, = tables[17]
    assert isomorphisms(top, top) == 136
    print(f"Top automorphism group order: {isomorphisms(top, top)}")

    representatives = {}
    deletions = Counter()
    for u, v in combinations(range(17), 2):
        color = top[u] >> v & 1
        subgraph = induced(top, [w for w in range(17) if w != u and w != v])
        if color not in representatives:
            representatives[color] = subgraph
        assert isomorphisms(representatives[color], subgraph, first_only=True)
        deletions[color] += 1
    assert not isomorphisms(*representatives.values(), first_only=True)

    extension_mass = 0
    for color, representative in sorted(representatives.items()):
        matches = [i for i, graph in enumerate(tables[15], 1)
                   if isomorphisms(graph, representative, first_only=True)]
        assert matches == [[474], [380]][color]
        mass = labeled_size(representative)
        extension_mass += mass
        completions = Fraction(counts[17] * deletions[color], comb(17, 2) * mass)
        assert completions == 2 and mass == 653837184000 and deletions[color] == 68
        print(f"Deleted edge color {color}: order-15 line {matches[0]}, "
              f"labeled mass {mass}, vertex pairs {deletions[color]}, "
              f"completions per fixed labeled representative {completions}")
    unconditional = proportion(17, counts[17]) / proportion(15, counts[15])
    fraction = Fraction(extension_mass, counts[15])
    assert unconditional == Fraction(3, 1823482052608) and fraction == Fraction(12, 6793)
    print(f"q_4(17) / q_4(15) = {unconditional} ({float(unconditional):.12g})")
    print(f"Uniform labeled extendable fraction: {fraction} ({float(fraction):.12g})")
    print(f"Success conditional on a uniformly labeled extendable host: {unconditional / fraction}")


if __name__ == "__main__":
    main()
