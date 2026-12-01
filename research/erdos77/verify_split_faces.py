"""Finite replay of admissible split rows and their top faces.

Enumerate legal rows directly. Enumerate one representative of every graph
through order six by extending smaller graphs and canonicalizing within
degree classes. No files, packages, or network access are needed.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import prod


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(order, edges):
    red = [0] * order
    for u, v in edges:
        red[u] |= 1 << v
        red[v] |= 1 << u
    return tuple(red)


def complement(red):
    full = (1 << len(red)) - 1
    return tuple(full ^ row ^ (1 << u) for u, row in enumerate(red))


def clique_masks(adj, size):
    return [
        sum(1 << u for u in group)
        for group in combinations(range(len(adj)), size)
        if all(adj[u] >> v & 1 for u, v in combinations(group, 2))
    ]


def subsets_of_size(order, size):
    return (sum(1 << u for u in group) for group in combinations(range(order), size))


def canonical_key(red):
    groups = {}
    for u, row in enumerate(red):
        groups.setdefault(row.bit_count(), []).append(u)
    orders = (permutations(groups[degree]) for degree in sorted(groups))
    best = None
    for parts in product(*orders):
        order = [u for part in parts for u in part]
        code = 0
        for i, u in enumerate(order):
            for v in order[:i]:
                code = (code << 1) | (red[u] >> v & 1)
        if best is None or code < best:
            best = code
    return best


def representatives(limit):
    previous = [(0,)]
    yield 1, previous
    for n in range(2, limit + 1):
        unique = {}
        for smaller in previous:
            for neighbors in range(1 << (n - 1)):
                red = tuple(row | ((neighbors >> u & 1) << (n - 1))
                            for u, row in enumerate(smaller)) + (neighbors,)
                unique.setdefault(canonical_key(red), red)
        previous = list(unique.values())
        yield n, previous


def inspect_rows(red, a, b, t, preferred_center=None):
    n = len(red)
    full = (1 << n) - 1
    blue = complement(red)
    forbidden_red = clique_masks(red, a + 1)
    forbidden_blue = clique_masks(blue, b + 1)
    rows = [
        row for row in range(1 << n)
        if not any(row & edge == edge for edge in forbidden_red)
        and not any((full ^ row) & edge == edge for edge in forbidden_blue)
    ]
    red_witnesses = clique_masks(red, a)
    blue_witnesses = clique_masks(blue, b)
    top = {}
    for face in subsets_of_size(n, t):
        if len({row & face for row in rows}) != 1 << t:
            continue
        outside = full ^ face
        counts = Counter(row & outside for row in rows)
        cubes = [fixed for fixed, count in counts.items() if count == 1 << t]
        assert len(cubes) == 1, (red, face, cubes)
        fixed = cubes[0]
        for u in bits(outside):
            forces_blue = any(edge & (red[u] & face) == edge for edge in red_witnesses)
            forces_red = any(edge & (blue[u] & face) == edge for edge in blue_witnesses)
            assert forces_red != forces_blue
            assert bool(fixed >> u & 1) == forces_red
        top[face] = fixed
    if not top:
        return len(rows), 0, None

    common = [
        row for row in rows
        if all(row & (full ^ face) == fixed for face, fixed in top.items())
    ]
    assert common, (red, top)
    center = common[0] if preferred_center is None else preferred_center
    assert center in common, (red, center)
    red_add = [row ^ center for row in rows if row & center == center]
    blue_add = [row ^ center for row in rows if row & center == row]
    i = max(mask.bit_count() for mask in red_add)
    j = max(mask.bit_count() for mask in blue_add)
    left = [mask for mask in red_add if mask.bit_count() == i]
    right = [mask for mask in blue_add if mask.bit_count() == j]
    assert i + j == t, (red, center, i, j)
    assert set(top) == {x | y for x, y in product(left, right)}, (red, center, top)
    assert len(top) == len(left) * len(right)
    return len(rows), len(top), (i, j, len(left), len(right))


def pentagons(red):
    return sum(
        all((red[u] & mask).bit_count() == 2 for u in bits(mask))
        for mask in subsets_of_size(len(red), 5)
    )


def pentagon_blowup(sizes, defaults, altered=None):
    part = [i for i, size in enumerate(sizes) for _ in range(size)]
    red = graph(
        len(part),
        (
            (u, v) for u, v in combinations(range(len(part)), 2)
            if (part[u] == part[v] and not defaults[part[u]])
            or (part[u] - part[v]) % 5 in (1, 4)
        ),
    )
    if altered is not None:
        u, v = altered
        changed = list(red)
        changed[u] ^= 1 << v
        changed[v] ^= 1 << u
        red = tuple(changed)
    center = sum(1 << u for u, group in enumerate(part) if defaults[group])
    return red, center


def check_small_hosts():
    expected_classes = (1, 2, 4, 11, 34, 156)
    expected_p = (2, 4, 8, 16, 32, 52)
    for n, family in representatives(6):
        assert len(family) == expected_classes[n - 1]
        results = [inspect_rows(red, 2, 2, 5) for red in family]
        p = max(result[0] for result in results)
        q = max(result[1] for result in results)
        pentagon_max = max(pentagons(red) for red in family if not clique_masks(red, 3))
        assert p == expected_p[n - 1], (n, p)
        assert q == pentagon_max
        if n >= 5:
            sizes = [n // 5 + (i < n % 5) for i in range(5)]
            red, center = pentagon_blowup(sizes, [True] * 5)
            assert not clique_masks(red, 3)
            assert inspect_rows(red, 2, 2, 5, center)[1] == q == prod(sizes)
        print(f"n={n}: {len(family)} graph classes, P={p}, Q={q}, "
              f"triangle-free pentagon maximum={pentagon_max}")


def check_mixed_hosts():
    sizes = [2, 2, 2, 2, 3]
    for defaults in ([True, False, True, False, True], [False, True, False, True, False]):
        red, center = pentagon_blowup(sizes, defaults)
        _, count, factors = inspect_rows(red, 2, 2, 5, center)
        left = [size for size, default in zip(sizes, defaults) if not default]
        right = [size for size, default in zip(sizes, defaults) if default]
        assert factors == (len(left), len(right), prod(left), prod(right))
        assert count == prod(sizes)
        print(f"mixed n={len(red)}: ranks {factors[:2]}, factor counts {factors[2:]}, Q={count}")

    # Reverse one edge of the last, blue, fiber of size three. Ordinary
    # pentagons still exist through every representative, but some cease
    # to be strongly shattered.
    red, _ = pentagon_blowup(sizes, [True, False, True, False, True], altered=(8, 9))
    _, count, _ = inspect_rows(red, 2, 2, 5)
    assert pentagons(red) == prod(sizes)
    assert count == 32
    assert inspect_rows(graph(6, combinations(range(6), 2)), 2, 2, 5)[1] == 0
    print(f"negative controls: {count} strong faces among {pentagons(red)} pentagons; "
          "no top face in a monochromatic host")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O so certificate assertions are checked")
    check_small_hosts()
    check_mixed_hosts()
