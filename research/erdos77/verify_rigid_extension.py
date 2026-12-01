#!/usr/bin/env python3
"""Check the deterministic incidence gadget for asymmetric Ramsey extensions.

A red adjacency row is an integer bit mask. The replay checks the
construction's clique and rigidity certificates by structure, without
searching the full extension for large cliques or automorphisms.
"""

from hashlib import sha256
from itertools import combinations
from math import isqrt

from verify_catalogue_factors import clique_masks, decode_graph6
from verify_consecutive_restrictions import HOST_DIGEST, HOSTS
from verify_extremal_catalogue_counts import catalogue, isomorphisms


def pivot_depths(adjacency):
    """Split by edges to the least vertex in each current cell."""
    depths = [-1] * len(adjacency)
    stack = [((1 << len(adjacency)) - 1, 0)]
    while stack:
        cell, depth = stack.pop()
        bit = cell & -cell
        pivot = bit.bit_length() - 1
        depths[pivot] = depth
        rest = cell ^ bit
        red = rest & adjacency[pivot]
        for child in (red, rest ^ red):
            if child:
                stack.append((child, depth + 1))
    return depths


def beacon_supports(d):
    """Realize a three-branch rigid tree and six marked singleton supports."""
    if d < 7:
        raise ValueError("the three branches must have distinct positive lengths")
    supports = []
    next_tag = 1
    for length in (1, 2, d - 4):
        previous = 0
        for _ in range(length):
            supports.append((1 << previous) | (1 << next_tag))
            previous = next_tag
            next_tag += 1
    supports.extend(1 << tag for tag in range(6))
    return supports


def build_extension(seed, k, choices=None):
    """Extend a symmetric nonempty seed of clique caps at most k-1.

    The caller supplies the seed's clique-cap guarantee. Red-degree
    separation and the depth range are checked from the given rows.
    Choices select a code within each vertex's depth group.
    """
    if not seed or k < 2:
        raise ValueError("a nonempty seed and a positive clique cap are required")
    n = len(seed)
    old_mask = (1 << n) - 1
    d = isqrt(9 * k - 1) + 1
    supports = beacon_supports(d)
    count_b = len(supports)
    depths = pivot_depths(seed)
    labels = max(depths) + 1
    if labels > 2 * k - 3 or count_b > k + 1:
        raise ValueError("the pivot or beacon parameters exceed the clique budget")
    if min(row.bit_count() + 2 for row in seed) <= count_b + 1:
        raise ValueError("the old vertices are not separated by red degree")

    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(d), 2)]
    codes = [pairs[depth::labels] for depth in range(labels)]
    if not all(codes):
        raise ValueError("too few available tag pairs")
    if choices is None:
        choices = [0] * n
    if len(choices) != n:
        raise ValueError("expected one choice per old vertex")

    tag_mask = (1 << d) - 1
    beacon_mask = (1 << count_b) - 1
    tags = [(tag_mask ^ (1 << tag)) << n for tag in range(d)]
    old = []
    for v, (row, depth, choice) in enumerate(zip(seed, depths, choices)):
        if row & ~old_mask or row >> v & 1 or not 0 <= choice < len(codes[depth]):
            raise ValueError("invalid seed row or tag-pair choice")
        pair = codes[depth][choice]
        old.append(row | (pair << n))
        for tag in range(d):
            if pair >> tag & 1:
                tags[tag] |= 1 << v

    beacons = []
    for b, support in enumerate(supports):
        beacons.append(((beacon_mask ^ (1 << b)) << (n + d)) | (support << n))
        for tag in range(d):
            if support >> tag & 1:
                tags[tag] |= 1 << (n + d + b)
    return old + tags + beacons, codes


def check_tree(supports, d):
    """Check that a unique center has three arms of distinct lengths."""
    if len(supports) != d + 5 or len(set(supports)) != len(supports):
        raise ValueError("invalid beacon support count or duplicate support")
    tree = [[] for _ in range(d)]
    singletons = []
    for support in supports:
        points = [i for i in range(d) if support >> i & 1]
        if len(points) == 1:
            singletons.append(points[0])
        elif len(points) == 2:
            u, v = points
            tree[u].append(v)
            tree[v].append(u)
        else:
            raise ValueError("beacon supports must have one or two tags")
    centers = [v for v, neighbors in enumerate(tree) if len(neighbors) == 3]
    if len(singletons) != 6 or len(centers) != 1:
        raise ValueError("invalid singleton supports or branch center")

    center = centers[0]
    visited = {center}
    lengths = []
    for arm in tree[center]:
        previous, current, length = center, arm, 0
        while True:
            if current in visited:
                raise ValueError("the incidence tree has a cycle")
            visited.add(current)
            length += 1
            following = [u for u in tree[current] if u != previous]
            if not following:
                break
            if len(following) != 1:
                raise ValueError("an arm branches away from the center")
            previous, current = current, following[0]
        lengths.append(length)
    if len(visited) != d or sorted(lengths) != [1, 2, d - 4]:
        raise ValueError("the incidence arms do not certify rigidity")


def check_extension(seed, k, adjacency, codes, choices):
    n = len(seed)
    d = isqrt(9 * k - 1) + 1
    count_b = d + 5
    if len(adjacency) != n + d + count_b:
        raise ValueError("unexpected host order")
    old_mask = (1 << n) - 1
    tags = ((1 << d) - 1) << n
    beacons = ((1 << count_b) - 1) << (n + d)
    labels = {pair: depth for depth, pairs in enumerate(codes) for pair in pairs}
    if len(labels) != sum(map(len, codes)) or any(pair.bit_count() != 2 for pair in labels):
        raise ValueError("depth labels require disjoint two-tag codes")
    depths = pivot_depths(seed)
    low = {v for v, row in enumerate(adjacency) if row.bit_count() <= count_b + 1}
    if low.intersection(range(n)) or not set(range(n + d, len(adjacency))) <= low:
        raise ValueError("red degree does not separate the beacons from old vertices")

    supports = []
    for i, row in enumerate(adjacency[n + d:], n + d):
        if row & old_mask or row & beacons != beacons ^ (1 << i):
            raise ValueError("beacons must form a red clique with no red old edges")
        supports.append((row & tags) >> n)
    check_tree(supports, d)

    for i, row in enumerate(adjacency[n:n + d], n):
        if row & tags != tags ^ (1 << i) or not 1 <= (row & beacons).bit_count() <= 4:
            raise ValueError("tag degree or clique invariant failed")
        for b, support in enumerate(supports, n + d):
            if (row >> b) & 1 != (support >> (i - n)) & 1:
                raise ValueError("the incidence edges do not agree in both directions")

    for v, (row, depth, choice) in enumerate(zip(adjacency, depths, choices)):
        pair = (row & tags) >> n
        if row & old_mask != seed[v] or row & beacons:
            raise ValueError("an old row changed or meets a beacon in red")
        if labels.get(pair) != depth or codes[depth][choice] != pair:
            raise ValueError("an old row does not encode its prescribed depth")
        for i in range(n, n + d):
            if (row >> i) & 1 != (adjacency[i] >> v) & 1:
                raise ValueError("a tag edge disagrees in its two rows")

    # A red clique with tags but no old vertices uses at most d+4 vertices.
    # Hence B is the unique red clique of size d+5 in the low-degree set.
    # A red clique meeting the seed adds at most two tags, and a blue
    # clique adds at most one vertex from each of the two red cliques.
    if max(count_b, d + 4, 2) > k + 1:
        raise ValueError("the new-only clique bound exceeds k+1")


def check_small_extrema():
    """Replay rigidity counts in the complete small catalogues and one known host."""
    counts = {order: sum(isomorphisms(graph, graph) == 1 for graph in catalogue(order))
              for order in (17, 16, 15)}
    if counts != {17: 0, 16: 0, 15: 508}:
        raise ValueError("unexpected counts of rigid K4-avoiders")
    raw = HOSTS.read_bytes()
    if sha256(raw).hexdigest() != HOST_DIGEST:
        raise ValueError("unexpected order-42 catalogue bytes")
    first = decode_graph6(raw.splitlines()[0], 42)
    full = (1 << len(first)) - 1
    blue = [full ^ row ^ (1 << v) for v, row in enumerate(first)]
    if (isomorphisms(first, first) != 1
            or any(next(clique_masks(color, 5, full), None) is not None for color in (first, blue))):
        raise ValueError("the first order-42 graph must be a rigid K5-avoider")
    print(f"Rigid catalogue counts for monochromatic-K4 avoidance: {counts}")
    print("The first known order-42 K5-avoider is rigid. Thus A_4 = 15 and A_5 >= 42.")


def main():
    k = 64
    width = k - 1
    # Red disjoint row cliques, with all cross-row pairs blue.
    # Each color has clique cap width. To add a vertex at threshold k,
    # either it sees a whole row in red or has a blue neighbor in each row.
    one_row = (1 << width) - 1
    seed = [(one_row << (v // width * width)) ^ (1 << v) for v in range(width ** 2)]
    depths = pivot_depths(seed)
    if max(depths) != 2 * (k - 2):
        raise ValueError("the grid should exercise every allowed pivot depth")

    baseline, codes = build_extension(seed, k)
    check_extension(seed, k, baseline, codes, [0] * len(seed))
    alternate = [v % len(codes[depth]) for v, depth in enumerate(depths)]
    second, second_codes = build_extension(seed, k, alternate)
    check_extension(seed, k, second, second_codes, alternate)
    if baseline == second or min(map(len, codes)) < 2:
        raise ValueError("expected several depth codes and a different alternate extension")
    print(f"Grid {width}×{width}, {len(seed)} seed vertices, {len(codes)} depths")
    print(f"{sum(map(len, codes))} depth codes, {min(map(len, codes))}–{max(map(len, codes))} per depth")
    print(f"Both extensions passed at order {len(baseline)} and forbidden size {k + 2}.")
    check_small_extrema()


if __name__ == "__main__":
    main()
