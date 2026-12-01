#!/usr/bin/env python3
"""Verify the largest order of a (4,4)-restriction in McKay's order-42 graphs.

Reads pinned graph6 bytes offline. Completeness of the order-16 (4,4)
catalogue is from https://users.cecs.anu.edu.au/~bdm/data/ramsey.html.
Use --limit 328 to replay the whole catalogue.
"""

import argparse
import json
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from verify_catalogue_factors import clique_masks, decode_graph6, vertices
from verify_extremal_catalogue_counts import catalogue


HOSTS = Path(__file__).with_name("certificates") / "mckay_r55_42some.g6"
HOST_DIGEST = "067902e853d87b49bcef0d1d4c0e3bbadd238ee18bc65341b079a3ca4780eccb"
WITNESSES = HOSTS.with_name("consecutive_restriction_witnesses.json")


def complement(adjacency):
    full = (1 << len(adjacency)) - 1
    return [full ^ row ^ (1 << v) for v, row in enumerate(adjacency)]


def avoids(adjacency, size, available):
    """Test both colors on the indicated induced vertex set."""
    return all(
        next(clique_masks(color, size, available), None) is None
        for color in (adjacency, complement(adjacency))
    )


def contains_induced(host, pattern):
    """Exhaust all induced injections, choosing a smallest nonempty domain."""

    def visit(domains):
        if not domains:
            return True
        vertex = min(domains, key=lambda v: domains[v].bit_count())
        for image in vertices(domains[vertex]):
            link = host[image]
            remaining = {
                v: options & ~(1 << image) & (link if pattern[vertex] >> v & 1 else ~link)
                for v, options in domains.items()
                if v != vertex
            }
            if all(remaining.values()) and visit(remaining):
                return True
        return False

    full = (1 << len(host)) - 1
    return visit(dict.fromkeys(range(len(pattern)), full))


def side_subsets(pool, own, opposite, pair_labels):
    """Enumerate 6–8 vertices with no own-color triangle or opposite K4.

    Store the opposite-color common neighbors of opposite triples, and the
    union of the pair labels. Both are used to test a pair of sides.
    """
    choices = {size: [] for size in range(6, 9)}

    def visit(remaining, chosen, size, blocked, pairs):
        if size >= 6:
            choices[size].append((chosen, blocked, pairs))
            if size == 8:
                return
        while size + remaining.bit_count() >= 6 and remaining:
            bit = remaining & -remaining
            remaining ^= bit
            v = bit.bit_length() - 1
            candidates, next_blocked, next_pairs = remaining, blocked, pairs
            earlier = chosen
            while earlier:
                u_bit = earlier & -earlier
                earlier ^= u_bit
                u = u_bit.bit_length() - 1
                next_pairs |= pair_labels[v][u]
                if own[v] & u_bit:
                    candidates &= ~(own[v] & own[u])
                else:
                    common = opposite[v] & opposite[u]
                    for w in vertices(earlier & common):
                        fourths = common & opposite[w]
                        candidates &= ~fourths
                        next_blocked |= fourths
            visit(candidates, chosen | bit, size + 1, next_blocked, next_pairs)

    visit(pool, 0, 0, 0, 0)
    return choices


def contains_order_fifteen(red, blue):
    """Split a hypothetical restriction at its first vertex.

    R(3,4) <= 9: in a nine-vertex counterexample each red neighborhood
    has at most three vertices, and each blue neighborhood has at most
    five by R(3,3) = 6. A 3-regular graph on nine vertices is impossible.
    """
    n = len(red)
    full = (1 << n) - 1
    labels = [[0] * n for _ in range(n)]
    conflicts = [[0] * n for _ in range(n)]
    for index, (u, v) in enumerate(combinations(range(n), 2)):
        labels[u][v] = labels[v][u] = 1 << index
    for u, v in combinations(range(n), 2):
        color = red if red[u] >> v & 1 else blue
        common = color[u] & color[v]
        conflict = 0
        for x, y in combinations(vertices(common), 2):
            if color[x] >> y & 1:
                conflict |= labels[x][y]
        conflicts[u][v] = conflicts[v][u] = conflict

    for first in range(n - 14):
        later = full ^ ((1 << (first + 1)) - 1)
        red_pool, blue_pool = later & red[first], later & blue[first]
        # R(3,4)=9 bounds each side by 8. Their orders sum to 14.
        if min(red_pool.bit_count(), blue_pool.bit_count()) < 6:
            continue
        red_sides = side_subsets(red_pool, red, blue, conflicts)
        blue_sides = side_subsets(blue_pool, blue, red, labels)
        for size in range(6, 9):
            for red_set, red_blocked, red_conflicts in red_sides[size]:
                for blue_set, blue_blocked, blue_pairs in blue_sides[14 - size]:
                    if not (red_set & blue_blocked or blue_set & red_blocked
                            or red_conflicts & blue_pairs):
                        return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=1, help="number of order-42 entries to test")
    args = parser.parse_args()
    raw = HOSTS.read_bytes()
    if sha256(raw).hexdigest() != HOST_DIGEST:
        raise ValueError("unexpected order-42 catalogue bytes")
    rows = raw.splitlines()
    if len(rows) != 328 or not 1 <= args.limit <= len(rows):
        parser.error("--limit must be between 1 and 328")

    witnesses = json.loads(WITNESSES.read_text(encoding="ascii"))
    if not isinstance(witnesses, list) or len(witnesses) != len(rows):
        raise ValueError("expected one witness mask per catalogue row")
    order_sixteen = catalogue(16)
    # A valid 15-vertex restriction must be found by the same split search
    # that supplies the negative certificates on the 42-vertex hosts.
    sample = [row & ((1 << 15) - 1) for row in order_sixteen[0][:15]]
    if not contains_order_fifteen(sample, complement(sample)):
        raise ValueError("failed to recognize a known valid 15-vertex restriction")
    if not contains_induced(order_sixteen[0], order_sixteen[0]):
        raise ValueError("failed to recognize a known order-16 pattern")

    totals = Counter()
    for index, row in enumerate(rows[:args.limit]):
        host = decode_graph6(row, 42)
        full = (1 << len(host)) - 1
        if not avoids(host, 5, full):
            raise ValueError(f"entry {index + 1} contains a monochromatic K5")
        mask = witnesses[index]
        if type(mask) is not int or not 0 < mask <= full or mask.bit_count() not in (14, 15):
            raise ValueError(f"entry {index + 1} has an invalid witness mask")
        if not avoids(host, 4, mask):
            raise ValueError(f"entry {index + 1} has a monochromatic K4 in its witness")
        size = mask.bit_count()
        if size == 15 and any(contains_induced(host, pattern) for pattern in order_sixteen):
            raise ValueError(f"entry {index + 1} contains an order-16 restriction")
        if size == 14 and contains_order_fifteen(host, complement(host)):
            raise ValueError(f"entry {index + 1} contains an order-15 restriction")
        # Any larger avoiding restriction would contain one of size + 1.
        totals[size] += 1

        if index == 0:
            print(f"Entry 1: largest (4,4)-restriction has order {size}.")
            print("Witness (zero-based graph6 labels):", *vertices(mask))

    print(f"Checked {args.limit} order-42 entries.")
    for size, count in sorted(totals.items()):
        print(f"Entries with largest (4,4)-restriction of order {size}: {count}")


if __name__ == "__main__":
    main()
