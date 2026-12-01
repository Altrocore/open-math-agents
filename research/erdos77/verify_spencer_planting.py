"""Exact checks for biased Ramsey planting. Run with Python's standard library."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, perm


def compositions(total, slots):
    if slots == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, slots - 1):
            yield (first, *rest)


def triangle_free_templates():
    pairs = list(combinations(range(5), 2))
    seen = set()
    for mask in range(1 << len(pairs)):
        if mask in seen:
            continue
        edges = {e for bit, e in enumerate(pairs) if mask >> bit & 1}
        adjacent = [{v for v in range(5) if tuple(sorted((u, v))) in edges} for u in range(5)]
        if any(adjacent[x] & adjacent[y] for x, y in edges):
            continue
        orbit = {sum(1 << pairs.index(tuple(sorted((f[x], f[y])))) for x, y in edges)
                 for f in permutations(range(5))}
        seen.update(orbit)
        yield edges, adjacent, len(orbit)


def check_templates(templates, profiles):
    assert 8**25 > 2**16 * 5**25 and 11**25 < 2**12 * 8**25
    labeled = reps = 0
    for edges, adjacent, multiplicity in templates:
        if any(len(adjacent[x] & adjacent[y]) >= 2 for x, y in combinations(range(5), 2)):
            continue
        labeled += multiplicity
        reps += 1
        walks = [(x, y, z, w) for x in range(5) for y in adjacent[x]
                 for z in adjacent[y] for w in adjacent[z] & adjacent[x]]
        for a in profiles:
            weight = sum(a)
            H = sum(a[x] * a[y] for x, y in edges)
            collision = sum(x*x for x in a)
            c4 = sum(a[x] * a[y] * a[z] * a[w] for x, y, z, w in walks)
            # Each closed walk repeats one opposite pair. Subtract the walks
            # repeating both pairs, which were counted twice.
            repeated = 2 * sum(a[x]**2 * sum(a[y] for y in adjacent[x])**2 for x in range(5))
            repeated_both = 2 * sum(a[x]**2 * a[y]**2 for x, y in edges)
            assert c4 == repeated - repeated_both
            assert (2 * H)**4 <= c4 * weight**4
            assert c4 <= 2 * collision * weight**2 and 4 * H <= weight**2
            assert 25 * H - 8 * collision <= 6 * weight**2
    assert (labeled, len(profiles)) == (303, 791)
    return reps, labeled


def distances(adjacent):
    result = []
    for root in range(len(adjacent)):
        row = [len(adjacent) + 1] * len(adjacent)
        row[root] = 0
        frontier = {root}
        while frontier:
            after = set()
            for x in frontier:
                for y in adjacent[x]:
                    if row[y] > row[x] + 1:
                        row[y] = row[x] + 1
                        after.add(y)
            frontier = after
        result.append(row)
    return result


def check_local_mantel(templates, profiles):
    labeled = 0
    for edges, adjacent, multiplicity in templates:
        labeled += multiplicity
        dist = distances(adjacent)
        for a in profiles:
            w = sum(a)
            H = sum(a[x] * a[y] for x, y in edges)
            for L in (1, 2, 3):
                close = sum(a[x] * a[y] for x, y in product(range(5), repeat=2) if dist[x][y] <= L)
                assert 4 * H * L <= L * close + w*w
    assert labeled == 388
    return labeled


def check_three_draws():
    # P4 and an isolated vertex. Index samples with replacement; equal
    # representative labels remain distinct positions without a mutual edge.
    adjacent = [{1}, {0, 2}, {1, 3}, {2}, set()]
    a = (2, 1, 1, 1, 2)
    dist = distances(adjacent)
    edges = list(combinations(range(3), 2))
    weighted_edges = weighted_square = weighted_close = 0
    for sample in product(range(5), repeat=3):
        weight = a[sample[0]] * a[sample[1]] * a[sample[2]]
        g = sum(1 << i for i, (x, y) in enumerate(edges) if sample[y] in adjacent[sample[x]])
        labels, _ = partition(3, edges, g)
        component_square = sum(size**2 for size in Counter(labels).values())
        close_count = sum(dist[x][y] <= 2 for x, y in product(sample, repeat=2))
        assert 4 * g.bit_count() <= component_square <= close_count
        weighted_edges += weight * g.bit_count()
        weighted_square += weight * component_square
        weighted_close += weight * close_count
    w = sum(a)
    H = sum(a[x] * a[y] for x, y in combinations(range(5), 2) if y in adjacent[x])
    close = sum(a[x] * a[y] for x, y in product(range(5), repeat=2) if dist[x][y] <= 2)
    assert weighted_edges == 6 * H * w
    assert weighted_close == 3 * w**3 + 6 * close * w
    assert 4 * weighted_edges < weighted_square < weighted_close
    return tuple(Fraction(value, w**3) for value in (4 * weighted_edges, weighted_square, weighted_close))


def distance_two_type(x, y):
    # P4 template with block sizes 2,1,1,1.
    blocks = (0, 0, 1, 2, 3)
    d = abs(blocks[x] - blocks[y])
    if d == 1:
        return 'forced'
    return 'biased' if d <= 2 else 'fair'


def edge_type(x, y):
    """Blocks of size two. The template has just the edge between blocks 0 and 1."""
    a, b = x // 2, y // 2
    if a == b:
        return 'biased'
    if {a, b} == {0, 1}:
        return 'forced'
    return 'fair'


def check_event_probabilities(n, classify):
    pairs = list(combinations(range(n), 2))
    ids = {e: 1 << i for i, e in enumerate(pairs)}
    biased = sum(ids[e] for e in pairs if classify(*e) == 'biased')
    forced = sum(ids[e] for e in pairs if classify(*e) == 'forced')
    variables = [ids[e] for e in pairs if classify(*e) != 'forced']
    subsets = []
    for k in (2, 3, 4):
        for group in combinations(range(n), k):
            mask = sum(ids[e] for e in combinations(group, 2))
            subsets.append((k, mask))
    # condition = 0 or 1 pins the color of the biased edge (0,1).
    mass, event_mass = Counter(), Counter()
    anchor = ids[0, 1]
    for bits in range(1 << len(variables)):
        graph = forced | sum(e for i, e in enumerate(variables) if bits >> i & 1)
        red_biased = (graph & biased).bit_count()
        weight = 5**red_biased * 11**(biased.bit_count() - red_biased)
        for condition in (None, int(bool(graph & anchor))):
            mass[condition] += weight
            for _, mask in subsets:
                if graph & mask == mask:
                    event_mass[condition, mask, 1] += weight
                if graph & mask == 0:
                    event_mass[condition, mask, 0] += weight
    assert mass[None] == 16**biased.bit_count() * 2**(len(variables) - biased.bit_count())
    assert Fraction(mass[1], mass[None]) == Fraction(5, 16)
    for k, mask in subsets:
        inside, prescribed = (mask & biased).bit_count(), (mask & forced).bit_count()
        fair = comb(k, 2) - inside - prescribed
        for condition, color in product((None, 0, 1), (0, 1)):
            pinned = int(condition is not None and bool(mask & anchor))
            bias = Fraction(5 if color else 11, 16)
            theory = (bias**(inside - pinned) / 2**fair
                      if (color or not prescribed) and (not pinned or condition == color) else 0)
            assert Fraction(event_mass[condition, mask, color], mass[condition]) == theory
            if inside + prescribed == 1:
                assert theory * 2**comb(k, 2) <= 2
        if mask & anchor and inside + prescribed == 1:
            assert (event_mass[None, mask, 0] + event_mass[None, mask, 1]) * 2**comb(k, 2) == 2 * mass[None]
    return len(subsets), 2**len(variables)


def partition(k, pairs, mask):
    labels = list(range(k))
    forest = True
    for i, (x, y) in enumerate(pairs):
        if mask >> i & 1:
            a, b = labels[x], labels[y]
            if a == b:
                forest = False
            else:
                labels = [a if label == b else label for label in labels]
    return labels, forest


def check_forests():
    # J is K4 and four isolated K2 components on 12 vertices: degree at
    # most three, so the fixed-forest bound here is nonvacuous.
    n, k, delta = 12, 5, 3
    pairs = list(combinations(range(k), 2))
    ranks, forests = {}, []
    for mask in range(1 << len(pairs)):
        labels, acyclic = partition(k, pairs, mask)
        rank = k - len(set(labels))
        ranks[mask] = rank
        if acyclic and labels[0] != labels[1]:
            forests.append((mask, rank))
    for mask, rank in ranks.items():
        if rank >= 2:
            assert any(edges & mask == edges and e == rank - 1 for edges, e in forests)
    anchors = ((0, 1), (0, 2), (0, 4), (4, 5), (4, 6))
    for x, y in anchors:
        counts = Counter()
        for extra in permutations([i for i in range(n) if i not in (x, y)], k - 2):
            vertices = (x, y, *extra)
            mask = sum(1 << i for i, (a, b) in enumerate(pairs)
                       if edge_type(vertices[a], vertices[b]) != 'fair')
            counts[mask] += 1
        total = sum(counts.values())
        assert total == perm(n - 2, k - 2)
        for edges, e in forests:
            good = sum(count for mask, count in counts.items() if edges & mask == edges)
            assert good * (n - k)**e <= total * delta**e
        # The fixed intra-block edge may account for the entire rank.
        if edge_type(x, y) == 'biased':
            assert any(ranks[mask] == 1 for mask in counts)
            assert all(mask == 1 for mask in counts if ranks[mask] == 1)
    return len(anchors), len(forests)


if __name__ == '__main__':
    templates = list(triangle_free_templates())
    profiles = [a for w in range(1, 8) for a in compositions(w, 5)]
    reps, labeled = check_templates(templates, profiles)
    print(f"5/16 C4-free special case: exact bias constants and weighted C4; {labeled} labeled templates ({reps} orbits), "
          f"{len(profiles)} occupancy profiles each.")
    labeled = check_local_mantel(templates, profiles)
    print(f"Local Mantel: {labeled} labeled triangle-free templates ({len(templates)} orbits), "
          f"{len(profiles)} profiles, L=1,2,3.")
    print("Three independent representatives: E[4e], E[sum component sizes squared], "
          "E[ordered close pairs] =", ", ".join(map(str, check_three_draws())))
    for desc, n, classify in (("old special case", 6, edge_type), ("distance 2", 5, distance_two_type)):
        subsets, completions = check_event_probabilities(n, classify)
        print(f"Planted {desc}: {subsets} vertex subsets, {completions} exact completions, "
              "both colors, unconditioned and both pinned anchor colors.")
    anchors, forests = check_forests()
    print(f"Forest ranks: 1024 position graphs, {forests} separated forests, "
          f"{anchors} anchor placements with 720 injections each.")
