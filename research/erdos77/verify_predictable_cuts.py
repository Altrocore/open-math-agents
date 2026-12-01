"""Exact finite checks for predictable Ramsey cuts and terminal extensions."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb

RESIDUES = {i * i % 17 for i in range(1, 17)}


def red(x, y):
    return (x - y) % 17 in RESIDUES


def balanced_cuts():
    # Translation fixes the omitted vertex at zero. Nonzero multipliers
    # preserve or swap both colors, and both colors are tested for every cut.
    vertices = set(range(1, 17))
    seen = set()
    for a in combinations(sorted(vertices), 8):
        if a in seen:
            continue
        seen.update(tuple(sorted(i * x % 17 for x in a)) for i in vertices)
        yield a, sorted(vertices.difference(a))
    assert len(seen) == comb(16, 8)


def check_cut(a, b, color):
    w = len(a)
    columns = [sum(1 << i for i, x in enumerate(a) if red(x, y) == color) for y in b]
    degrees = [sum((column >> i) & 1 for column in columns) for i in range(w)]
    row_edges = [(i, j) for i, j in combinations(range(w), 2) if red(a[i], a[j]) == color]
    edge_masks = [(1 << i) | (1 << j) for i, j in row_edges]
    codegrees = [sum(column & e == e for column in columns) for e in edge_masks]
    assert all(degree <= 3 for degree in codegrees)

    # Equal column indices produce the same common neighborhood, so count
    # samples by their distinct indices. The multiplicity is the number
    # of onto maps from d positions to the chosen support.
    sample_counts = ((1,), (1, 2), (1, 6, 6))
    sums = []
    vertex_total = sum(degrees)
    for d, multiplicities in enumerate(sample_counts, 1):
        vertices = edges = samples = 0
        for support_size, multiplicity in enumerate(multiplicities, 1):
            if support_size > len(sums):
                row_sum = edge_sum = 0
                for support in combinations(columns, support_size):
                    common = (1 << w) - 1
                    for column in support:
                        common &= column
                    remaining = common
                    inside = 0
                    for (i, _), e in zip(row_edges, edge_masks):
                        if common & e == e:
                            inside += 1
                            # Remove one endpoint of every originally present edge.
                            remaining &= ~(1 << i)
                    assert all(remaining & e != e for e in edge_masks)
                    assert remaining.bit_count() <= 3
                    assert common.bit_count() <= 3 + inside
                    row_sum += common.bit_count()
                    edge_sum += inside
                sums.append((row_sum, edge_sum))
            row_sum, edge_sum = sums[support_size - 1]
            vertices += multiplicity * row_sum
            edges += multiplicity * edge_sum
            samples += multiplicity * comb(w, support_size)
        assert samples == w**d
        assert vertices == sum(degree**d for degree in degrees)
        assert edges == sum(degree**d for degree in codegrees)
        assert vertices <= 3 * samples + edges <= 3 * samples + len(row_edges) * 3**d
        # This is w p^d <= E|T|, where p=vertex_total/w^2.
        assert vertex_total**d <= w**(d - 1) * vertices


def flatten(masses):
    ranked = sorted(masses, key=masses.get, reverse=True)
    result = []
    for size, vertex in enumerate(ranked, 1):
        next_mass = masses[ranked[size]] if size < len(ranked) else 0
        weight = size * (masses[vertex] - next_mass)
        if weight:
            result.append((tuple(ranked[:size]), weight))
    assert sum(weight for _, weight in result) == 1
    assert all(sum(weight / len(s) for s, weight in result if x in s) == masses[x]
               for x in ranked)
    return result


def check_protocol():
    a, b = range(3), range(3, 7)
    joint = defaultdict(Counter)
    raw_errors = Counter()
    # Independent private four-sided dice. Bob sees Alice's message.
    bob_threshold = ((3, 1, 2, 1), (1, 2, 3, 4))
    for x, y, coin_x, coin_y in product(a, b, range(4), range(4)):
        first = int(coin_x < x + 1)
        second = int(coin_y < bob_threshold[first][y - 3])
        transcript = (first, second)
        joint[transcript][x, y] += 1
        if red(x, y) != bool(first ^ second):
            raw_errors[x, y] += 1
    total = len(a) * len(b) * 16
    flat_joint_errors = Counter()
    for (first, second), counts in joint.items():
        mass = sum(counts.values())
        px = {x: Fraction(sum(counts[x, y] for y in b), mass) for x in a}
        py = {y: Fraction(sum(counts[x, y] for x in a), mass) for y in b}
        assert all(Fraction(counts[x, y], mass) == px[x] * py[y] for x, y in product(a, b))
        fx, fy = flatten(px), flatten(py)
        predicted = bool(first ^ second)
        # Include the two mixed laws with one endpoint still uniform.
        for mx, my, ux, uy in [
            (fx, fy, px, py),
            ([(a, Fraction(1))], fy, {x: Fraction(1, len(a)) for x in a}, py),
            (fx, [(b, Fraction(1))], px, {y: Fraction(1, len(b)) for y in b}),
        ]:
            actual = sum(ux[x] * uy[y] for x, y in product(a, b) if red(x, y) != predicted)
            flattened = sum(wx * wy * Fraction(sum(red(x, y) != predicted for x, y in product(s, t)),
                                                len(s) * len(t))
                            for s, wx in mx for t, wy in my)
            assert flattened == actual
        for s, wx in fx:
            for t, wy in fy:
                cell_mass = Fraction(mass, total) * wx * wy / (len(s) * len(t))
                for x, y in product(s, t):
                    if red(x, y) != predicted:
                        flat_joint_errors[x, y] += cell_mass
    assert len(joint) == 4
    assert all(flat_joint_errors[x, y] == Fraction(raw_errors[x, y], total)
               for x, y in product(a, b))
    row_errors = [len(a) * sum(flat_joint_errors[x, y] for y in b) for x in a]
    column_errors = [len(b) * sum(flat_joint_errors[x, y] for x in a) for y in b]
    overall = sum(flat_joint_errors.values())
    assert sum(row_errors) / len(a) == overall == sum(column_errors) / len(b)
    assert overall == Fraction(11, 24)
    assert row_errors == [Fraction(x, 64) for x in (33, 22, 33)]
    assert column_errors == [Fraction(x, 24) for x in (10, 13, 11, 10)]
    return overall, row_errors, column_errors


def check_terminal():
    pairs = list(combinations(range(5), 2))
    triangles = [sum(1 << pairs.index(e) for e in combinations(group, 2))
                 for group in combinations(range(5), 3)]
    good = [g for g in range(1 << len(pairs)) if all(g & t not in (0, t) for t in triangles)]
    assert len(good) == 12
    for m, expected_hosts, expected_count, expected_rate in [
        (1, 12, 1, Fraction(1, 16)), (2, 6, 2, Fraction(1, 64))
    ]:
        mask = sum(1 << i for i, (_, y) in enumerate(pairs) if y < 5 - m)
        hosts = Counter(g & mask for g in good)
        assert len(hosts) == expected_hosts and set(hosts.values()) == {expected_count}
        assert Fraction(max(hosts.values()), 2**(len(pairs) - mask.bit_count())) == expected_rate


if __name__ == "__main__":
    assert all(0 < sum(red(x, y) for x, y in combinations(s, 2)) < 6
               for s in combinations(range(17), 4))
    cuts = 0
    for left, right in balanced_cuts():
        for c in (False, True):
            check_cut(left, right, c)
        cuts += 1
    print(f"Paley(17): {cuts} cut orbits, both colors, d=1,2,3; "
          f"all {17 * comb(16, 8)} ordered balanced cuts covered.")
    overall, rows, cols = check_protocol()
    print(f"Four transcripts: error {overall}; rows {', '.join(map(str, rows))}; "
          f"columns {', '.join(map(str, cols))}.")
    check_terminal()
    print("All 1024 five-vertex colorings: terminal maxima 1/16 and 1/64.")
