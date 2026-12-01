#!/usr/bin/env python3
"""Check exact one-edge Ramsey avoidance boundaries on small catalogues."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

from verify_catalogue_factors import clique_masks
from verify_extremal_catalogue_counts import catalogue, labeled_size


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


if __name__ == "__main__":
    main()
