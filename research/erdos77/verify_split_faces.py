"""Finite replay of admissible split rows and their top faces.

Enumerate legal rows directly. Enumerate one representative of every graph
through order six by extending smaller graphs and canonicalizing within
degree classes. No files, packages, or network access are needed.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, prod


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


def legal_rows(red, a, b):
    n = len(red)
    full = (1 << n) - 1
    forbidden_red = clique_masks(red, a + 1)
    forbidden_blue = clique_masks(complement(red), b + 1)
    return [
        row for row in range(1 << n)
        if not any(row & edge == edge for edge in forbidden_red)
        and not any((full ^ row) & edge == edge for edge in forbidden_blue)
    ]


def check_links(red, blue, a, b, center, top):
    links = {}
    for face in top:
        for u in bits(face):
            links.setdefault(face ^ (1 << u), []).append(u)
    red_spines = clique_masks(red, a - 1)
    blue_spines = clique_masks(blue, b - 1)
    for fixed, candidates in links.items():
        default_red = bool(center >> candidates[0] & 1)
        assert all(bool(center >> u & 1) == default_red for u in candidates)
        matching, opposite, spines = ((red, blue, red_spines) if default_red
                                     else (blue, red, blue_spines))
        groups = {}
        for u in candidates:
            possible = [s for s in spines if s & (fixed & matching[u]) == s]
            assert possible, (red, fixed, u)
            groups.setdefault(possible[0], []).append(u)
        for group in groups.values():
            assert all(opposite[u] >> v & 1 for u, v in combinations(group, 2))


def inspect_rows(red, a, b, t, preferred_center=None, rows=None):
    n = len(red)
    full = (1 << n) - 1
    blue = complement(red)
    if rows is None:
        rows = legal_rows(red, a, b)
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
    check_links(red, blue, a, b, center, top)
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


def independence_by_mask(adj):
    """The independence number of each induced subgraph (including the empty one)."""
    full = (1 << len(adj)) - 1
    independent = [True] + [False] * full
    rank = [0] * (full + 1)
    for mask in range(1, full + 1):
        bit = mask & -mask
        rest = mask ^ bit
        independent[mask] = independent[rest] and not (adj[bit.bit_length() - 1] & rest)
        if independent[mask]:
            rank[mask] = mask.bit_count()
        else:
            rank[mask] = max(rank[mask ^ (1 << u)] for u in bits(mask))
    return rank


def check_small_hosts():
    expected_classes = (1, 2, 4, 11, 34, 156)
    expected_p = (2, 4, 8, 16, 32, 52)
    expected_f = (1, 1, 2, 2, 2, 3)
    expected_d = (1, 2, 3, 3, 4, 4)
    for n, family in representatives(6):
        assert len(family) == expected_classes[n - 1]
        full = (1 << n) - 1
        p = q = pentagon_max = 0
        f = d = inherited = n
        for red in family:
            rows = legal_rows(red, 2, 2)
            count, faces, _ = inspect_rows(red, 2, 2, 5, rows=rows)
            p, q = max(p, count), max(q, faces)
            red_ind = independence_by_mask(red)
            blue_ind = independence_by_mask(complement(red))
            if not clique_masks(red, 3):
                pentagon_max = max(pentagon_max, pentagons(red))
                f = min(f, red_ind[full])
            if rows:
                # A partition is just a choice of potential marks on all
                # vertices. Maximize independently on its two sides.
                retained = [red_ind[mask] + blue_ind[full ^ mask] for mask in range(full + 1)]
                d = min(d, max(retained))
                inherited = min(inherited, min(retained[row] for row in rows))
            if n >= 5:
                hom = max(red_ind[full], blue_ind[full])
                lower_faces = sum(comb(n, i) for i in range(5))
                assert faces <= count <= faces + lower_faces
                assert 5 * faces <= comb(n, 4) * comb(4, 1) * hom
                assert 5 * count <= 5 * lower_faces + comb(n, 4) * 4 * hom
        assert p == expected_p[n - 1], (n, p)
        assert q == pentagon_max
        assert (f, d) == (expected_f[n - 1], expected_d[n - 1])
        # R(2,3)=3: a 3-vertex graph either has a blue-complete triple
        # or a red edge, but the blue edge alone avoids both targets.
        assert f <= d <= f + 2
        assert inherited == f
        if n == 5:
            assert d == f + 2
        if n >= 5:
            sizes = [n // 5 + (i < n % 5) for i in range(5)]
            red, center = pentagon_blowup(sizes, [True] * 5)
            assert not clique_masks(red, 3)
            assert inspect_rows(red, 2, 2, 5, center)[1] == q == prod(sizes)
        print(f"n={n}: {len(family)} graph classes, P={p}, Q={q}, "
              f"triangle-free pentagon maximum={pentagon_max}, f={f}, D={d}, inherited D={inherited}")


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


def submasks(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def triangle_free_by_mask(adj):
    """Test all induced subsets by removing their least vertex."""
    anchored = [[] for _ in adj]
    for triangle in clique_masks(adj, 3):
        bit = triangle & -triangle
        anchored[bit.bit_length() - 1].append(triangle ^ bit)
    free = bytearray(1 << len(adj))
    free[0] = 1
    for mask in range(1, len(free)):
        bit = mask & -mask
        rest = mask ^ bit
        if free[rest]:
            free[mask] = not any(rest & pair == pair for pair in anchored[bit.bit_length() - 1])
    return free


def check_paley_host():
    n = 17
    residues = {x * x % n for x in range(1, n)}
    red = graph(n, ((u, v) for u, v in combinations(range(n), 2) if (v - u) % n in residues))
    blue = complement(red)
    assert all(not clique_masks(color, 4) for color in (red, blue))
    red_triangles = clique_masks(red, 3)
    blue_triangles = clique_masks(blue, 3)

    def avoids(mask, forbidden):
        return not any(mask & edge == edge for edge in forbidden)

    avoiding = {mask for mask in subsets_of_size(n, 5)
                if avoids(mask, red_triangles) and avoids(mask, blue_triangles)}
    support = (0, 1, 3, 7, 8)
    orbit = {sum(1 << ((a * x + b) % n) for x in support)
             for a, b in product(range(1, n), range(n))}
    assert len(avoiding) == pentagons(red) == 272 and avoiding == orbit

    face = sum(1 << x for x in support)
    red_pairs = clique_masks(red, 2)
    blue_pairs = clique_masks(blue, 2)
    both = red_default = blue_default = 0
    for v in bits(((1 << n) - 1) ^ face):
        forces_blue = not avoids(face & red[v], red_pairs)
        forces_red = not avoids(face & blue[v], blue_pairs)
        assert forces_red or forces_blue
        if forces_red and forces_blue:
            both |= 1 << v
        elif forces_red:
            red_default |= 1 << v
        else:
            blue_default |= 1 << v
    assert both.bit_count() == 3
    group_sizes = (red_default.bit_count(), blue_default.bit_count())
    assert sorted(group_sizes) == [4, 5]
    retained_red = max((s for s in submasks(red_default) if avoids(face | s, red_triangles)),
                       key=int.bit_count)
    retained_blue = max((s for s in submasks(blue_default) if avoids(face | s, blue_triangles)),
                        key=int.bit_count)
    assert retained_red.bit_count() == retained_blue.bit_count() == 3
    for trace in submasks(face):
        assert avoids(trace | retained_red, red_triangles)
        assert avoids((face ^ trace) | retained_blue, blue_triangles)

    # Translation makes every one-vertex deletion equivalent to deleting 16.
    full = (1 << (n - 1)) - 1
    red_restricted = tuple(row & full for row in red[:-1])
    red_free = triangle_free_by_mask(red_restricted)
    blue_free = triangle_free_by_mask(complement(red_restricted))
    rows = [marks for marks in range(full + 1) if red_free[marks] and blue_free[full ^ marks]]
    assert rows == [red[-1]]
    print(f"Paley(17): {len(orbit)} pentagons in one orbit; default groups {group_sizes}; "
          "maximum shattered host order 11; one row on deleting a vertex")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O so certificate assertions are checked")
    check_small_hosts()
    check_mixed_hosts()
    check_paley_host()
