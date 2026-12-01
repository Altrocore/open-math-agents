"""Exact minimum leaf count for Paley(17) star queries with target K3.

Each query specifies the color from the new vertex to a single host vertex.
Translations allow vertex 0 as the first query. Multiplication by a
nonsquare swaps the host colors and fixes 0, so its two branches have
the same minimum leaf count.
"""

from array import array
from itertools import combinations
from math import comb
from time import process_time


ORDER = 17
ALL_VERTICES = (1 << ORDER) - 1
SQUARES = sorted({i * i % ORDER for i in range(1, ORDER)})
RED = [sum(1 << ((v + offset) % ORDER) for offset in SQUARES) for v in range(ORDER)]
BLUE = [ALL_VERTICES ^ (RED[v] | (1 << v)) for v in range(ORDER)]
MINIMUM_LEAVES = [[comb(6 - r - b, 3 - r) for b in range(4)] for r in range(4)]


def clique_sizes(neighbors):
    """Store the largest clique size in each mask, capped at three."""
    sizes = bytearray(ALL_VERTICES + 1)
    for mask in range(1, ALL_VERTICES + 1):
        bit = mask & -mask
        rest = mask ^ bit
        adjacent = rest & neighbors[bit.bit_length() - 1]
        sizes[mask] = min(3, max(sizes[rest], 1 + sizes[adjacent]))
    return sizes


def images_under(multiplier):
    """Map every vertex mask under multiplication modulo 17."""
    images = array("I", [0]) * (ALL_VERTICES + 1)
    bits = [1 << (v * multiplier % ORDER) for v in range(ORDER)]
    for mask in range(1, ALL_VERTICES + 1):
        bit = mask & -mask
        images[mask] = images[mask ^ bit] | bits[bit.bit_length() - 1]
    return images


def minimum_leaves():
    red_sizes = clique_sizes(RED)
    blue_sizes = clique_sizes(BLUE)
    symmetries = [images_under(multiplier) for multiplier in SQUARES if multiplier != 1]
    cache = {}
    pruned = 0

    def search(red, blue):
        nonlocal pruned
        red_size, blue_size = red_sizes[red], blue_sizes[blue]
        if red_size == 3 or blue_size == 3:
            return 1

        # Square multipliers preserve colors and keep the first query fixed.
        key = (red << ORDER) | blue
        for images in symmetries:
            key = min(key, (images[red] << ORDER) | images[blue])
        if key in cache:
            return cache[key]

        remaining = ALL_VERTICES ^ (red | blue)
        assert remaining, "a complete star fails to contain a matched triangle"
        candidates = []
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            # A query can decrease just one clique deficit, by at most one.
            # Pascal's recurrence gives the lower bound for each child.
            red_lower = MINIMUM_LEAVES[red_sizes[red | bit]][blue_size]
            blue_lower = MINIMUM_LEAVES[red_size][blue_sizes[blue | bit]]
            candidates.append((red_lower + blue_lower, min(red_lower, blue_lower),
                               bit, red_lower, blue_lower))

        best = 1 << ORDER
        for lower, _, bit, red_lower, blue_lower in sorted(candidates):
            if lower >= best:
                pruned += 1
                break
            if red_lower <= blue_lower:
                first = search(red | bit, blue)
                if first + blue_lower >= best:
                    pruned += 1
                    continue
                leaves = first + search(red, blue | bit)
            else:
                first = search(red, blue | bit)
                if first + red_lower >= best:
                    pruned += 1
                    continue
                leaves = first + search(red | bit, blue)
            best = min(best, leaves)

        cache[key] = best
        return best

    return 2 * search(1, 0), len(cache), pruned


def main():
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked.")
    for a, b, c, d in combinations(range(ORDER), 4):
        for adjacency in (RED, BLUE):
            assert any(not adjacency[u] & (1 << v)
                       for u, v in combinations((a, b, c, d), 2))
    start = process_time()
    leaves, states, pruned = minimum_leaves()
    assert leaves == 22
    print(f"Paley(17): {leaves} leaves, {states} searched states, {pruned} prunes "
          f"({process_time() - start:.3f} CPU seconds).")


if __name__ == "__main__":
    main()
