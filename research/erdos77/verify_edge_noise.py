#!/usr/bin/env python3
"""Check exact one-edge Ramsey avoidance boundaries on small catalogues."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

from verify_catalogue_factors import clique_masks
from verify_extremal_catalogue_counts import catalogue, induced, labeled_size


def color_rows(red):
    full = (1 << len(red)) - 1
    blue = [full ^ row ^ (1 << u) for u, row in enumerate(red)]
    return blue, red


def avoids(red, k):
    full = (1 << len(red)) - 1
    return all(next(clique_masks(rows, k, full), None) is None
               for rows in color_rows(red))


def flip(red, u, v):
    edited = red.copy()
    edited[u] ^= 1 << v
    edited[v] ^= 1 << u
    return edited


def check_graph(red, k):
    """Compare a full test of each flipped coloring with the original witness."""
    assert avoids(red, k)
    rows = color_rows(red)
    pivotal = 0
    for u, v in combinations(range(len(red)), 2):
        new_color = 1 ^ ((red[u] >> v) & 1)
        neighbors = rows[new_color]
        witness = next(clique_masks(neighbors, k - 2, neighbors[u] & neighbors[v]), None)
        failed = not avoids(flip(red, u, v), k)
        assert failed == (witness is not None), (k, len(red), u, v)
        pivotal += failed
    return pivotal


def all_labeled_avoiders(n, k):
    pairs = list(combinations(range(n), 2))
    for signing in range(1 << len(pairs)):
        red = [0] * n
        for bit, (u, v) in enumerate(pairs):
            if signing >> bit & 1:
                red[u] |= 1 << v
                red[v] |= 1 << u
        if avoids(red, k):
            yield red


def check_deletion_bias(uniform_results):
    """Compare paired experiments on the same small Ramsey thresholds."""
    cycle = [(1 << ((v - 1) % 5)) | (1 << ((v + 1) % 5)) for v in range(5)]
    top, = catalogue(17)
    for graph, k, n, predicted, gap in (
        (cycle, 3, 4, Fraction(2, 3), Fraction(1, 9)),
        (top, 4, 15, Fraction(34, 35), Fraction(1915, 47551)),
    ):
        counts = [check_graph(induced(graph, subset), k)
                  for subset in combinations(range(len(graph)), n)]
        measured = Fraction(sum(counts), len(counts) * comb(n, 2))
        assert measured == predicted
        assert measured - uniform_results[k, n][-1] == gap
        print(f"k={k}, n={n}: uniform deletion gives {measured}, "
              f"excess over uniform avoiders {gap}")

    # On the 17-vertex extremizer each recolored pair has four common
    # neighbors in its target color. The target graph they induce is P4.
    # Its independent vertex subsets have sizes 0, 1, 2 with counts 1, 4, 3.
    rows = color_rows(top)
    for x, y in combinations(range(17), 2):
        target = rows[1 ^ ((top[x] >> y) & 1)]
        common = target[x] & target[y]
        degrees = sorted((target[z] & common).bit_count()
                         for z in range(17) if common >> z & 1)
        assert degrees == [1, 1, 2, 2]


def main():
    results = {}
    for k, n in ((3, 4), (3, 5), (4, 15), (4, 16), (4, 17)):
        if k == 3:
            weighted = ((graph, 1) for graph in all_labeled_avoiders(n, k))
        else:
            weighted = ((graph, labeled_size(graph)) for graph in catalogue(n))
        histogram = Counter()
        for graph, weight in weighted:
            histogram[check_graph(graph, k)] += weight
        labeled = sum(histogram.values())
        probability = Fraction(sum(count * weight for count, weight in histogram.items()),
                               comb(n, 2) * labeled)
        results[k, n] = (labeled, min(histogram), max(histogram), probability)
        print(f"k={k}, n={n}: {labeled} labeled colorings, "
              f"pivotal count range {min(histogram)}–{max(histogram)}, "
              f"pivotal probability {probability}", flush=True)

    assert results == {
        (3, 4): (18, 2, 4, Fraction(5, 9)),
        (3, 5): (12, 10, 10, Fraction(1)),
        (4, 15): (740252665152000, 94, 105, Fraction(221387, 237755)),
        (4, 16): (5230697472000, 120, 120, Fraction(1)),
        (4, 17): (2615348736000, 136, 136, Fraction(1)),
    }
    check_deletion_bias(results)


if __name__ == "__main__":
    main()
