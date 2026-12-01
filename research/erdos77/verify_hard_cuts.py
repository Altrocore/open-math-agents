"""Exact finite checks for restrictions of protocols and invariant word colorings."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product


def exponentiated_information(counts):
    """exp(M I(input; transcript)) for M equiprobable elementary outcomes."""
    inputs, transcripts = Counter(), Counter()
    for (i, t), count in counts.items():
        inputs[i] += count
        transcripts[t] += count
    total = sum(inputs.values())
    result = Fraction(1)
    for (i, t), count in counts.items():
        result *= Fraction(total * count, inputs[i] * transcripts[t]) ** count
    return result


def nonempty_subsets(side):
    for size in range(1, len(side) + 1):
        yield from combinations(side, size)


@cache
def protocol_counts(left, right):
    counts, errors = Counter(), Counter()
    # Alice and Bob each receive an independent private die. Alice reuses hers
    # for her reply to Bob; the public output is determined by the transcript.
    bob_cutoff = ((3, 1, 2, 1), (1, 2, 3, 4))
    for x, y, a, b in product(left, right, range(4), range(4)):
        first = int(a < x % 3 + 1)
        second = int(b < bob_cutoff[first][y % 4])
        third = int((a + x + second * (1 + x)) % 4 < 2)
        t = (first, second, third)
        counts[(x, y), t] += 1
        errors[x, y] += (second ^ third) != int((x + 2 * y) % 3 == 1)
    return counts, errors


@cache
def rectangle_score(left, right):
    counts, errors = protocol_counts(left, right)
    return exponentiated_information(counts), sum(errors.values())


def check_restriction():
    left, right = tuple(range(3)), tuple(range(4))
    counts, errors = protocol_counts(left, right)
    full = exponentiated_information(counts)
    assert full > 1
    strict = checked = 0
    for a in nonempty_subsets(left):
        for b in nonempty_subsets(right):
            rect = set(product(a, b))
            inside, outside, membership = Counter(), Counter(), Counter()
            for (i, t), count in counts.items():
                (inside if i in rect else outside)[i, t] = count
                membership[i in rect, t] += count
            local = exponentiated_information(inside)
            remainder = exponentiated_information(outside)
            event = exponentiated_information(membership)
            # The three factors are exp(M times the three chain-rule terms).
            assert full == event * local * remainder
            assert min(event, local, remainder) >= 1 and local <= full
            weight = Fraction(len(rect), len(left) * len(right))
            assert sum(inside.values()) == weight * sum(counts.values())
            local_error = Fraction(sum(errors[i] for i in rect), sum(inside.values()))
            assert weight * local_error <= Fraction(sum(errors.values()), sum(counts.values()))
            strict += 1 < local < full
            checked += 1
    assert checked == 105 and strict > 0
    return checked, strict


def histogram(x, y):
    pairs = Counter(zip(x, y))
    return tuple(pairs[a, b] for a, b in product(range(3), repeat=2))


@cache
def walsh_examples(L):
    length = 2 * L
    forms = [tuple((i & x).bit_count() % 2 for x in range(length)) for i in range(1, length)]
    assert all(sum(form) == L for form in forms)
    assert all(sum(a != b for a, b in zip(x, y)) == L for x, y in combinations(forms, 2))
    return forms


def fill(prefix, L, copies):
    # Full orbit counts on the three-letter alphabet are (5L+2,5L,1).
    return prefix + (0,) * ((5 - copies) * L + 2) + (1,) * ((5 - copies) * L) + (2,)


@cache
def check_walsh(L, u, v):
    forms = walsh_examples(L)
    ref_type = {j: histogram(fill(forms[0] * j, L, j), fill(forms[1] * j, L, j))
                for j in range(1, 6)}
    words = [(i, j, fill(x * u + y * v, L, u + v))
             for i, x in enumerate(forms) for j, y in enumerate(forms)]
    assert len({word for _, _, word in words}) == (2 * L - 1)**2
    for _, _, word in words:
        assert tuple(word.count(i) for i in range(3)) == (5 * L + 2, 5 * L, 1)
    distances = set()
    for (i, j, x), (ii, jj, y) in combinations(words, 2):
        d = u * (i != ii) + v * (j != jj)
        assert sum(a != b for a, b in zip(x, y)) == d * L
        assert histogram(x, y) == ref_type[d] == histogram(y, x)
        distances.add(d)
    assert distances == {u, v, u + v}
    return frozenset(distances)


def check_schur():
    cases = 0
    for colors in product(range(2), repeat=5):
        witnesses = [(u, v) for u in range(1, 5) for v in range(u, 6 - u)
                     if colors[u - 1] == colors[v - 1] == colors[u + v - 1]]
        assert witnesses
        for u, v in witnesses:
            for L in (2, 4):
                assert {colors[d - 1] for d in check_walsh(L, u, v)} == {colors[u - 1]}
            cases += 1
    return cases


def check_pruning():
    # Unequal integer masses make the ordered crossing weights distinguishable.
    sizes = (1, 1, 1, 1, 1, 2, 2, 3)
    nodes = {}
    offset = 0
    for i, size in enumerate(sizes):
        nodes[8 + i] = tuple(range(offset, offset + size))
        offset += size
    for node in range(7, 0, -1):
        nodes[node] = nodes[2*node] + nodes[2*node + 1]
    n = offset
    prunings = set()
    for allowed in range(1 << 7):
        for minimum_side in (1, 2, 3):
            leaves, stack = [], [1]
            while stack:
                node = stack.pop()
                if (node < 8 and allowed & (1 << (node - 1))
                        and min(len(nodes[2*node]), len(nodes[2*node + 1])) >= minimum_side):
                    stack.extend((2*node + 1, 2*node))
                else:
                    leaves.append(node)
            prunings.add(tuple(leaves))

    for leaves in prunings:
        inside = {leaf: i for i in leaves for leaf in nodes[i]}
        assert len(inside) == n
        same = sum(len(nodes[i])**2 for i in leaves)
        assert same <= n * max(len(nodes[i]) for i in leaves)
        crossing = parent_error = sub_error = 0
        bad_pair_mass = same
        bad_pairs = {(i, i) for i in leaves}
        for node in range(1, 8):
            if node in leaves:
                continue
            left, right = nodes[2*node], nodes[2*node + 1]
            a = sorted({inside[x] for x in left})
            b = sorted({inside[y] for y in right})
            if set(a) & set(b):  # This candidate node is below a terminal leaf.
                continue
            counts, _ = protocol_counts(left, right)
            parent, count_errors = rectangle_score(left, right)
            group_counts = Counter()
            for ((x, y), t), count in counts.items():
                group_counts[(inside[x], inside[y]), t] += count
            product_score = Fraction(1)
            local_errors = local_mass = 0
            for i, j in product(a, b):
                sub, mistakes = rectangle_score(nodes[i], nodes[j])
                size = len(nodes[i]) * len(nodes[j])
                product_score *= sub
                local_errors += mistakes
                local_mass += size
                assert Fraction(size, len(left) * len(right)) == (
                    Fraction(len(nodes[i]), len(left)) * Fraction(len(nodes[j]), len(right)))
                # Example adverse-pair test with information above ln(2)/4
                # or error above one half. Both tests use integer powers.
                if sub**4 > 2**(16*size) or 2 * mistakes > 16*size:
                    bad_pairs.update(((i, j), (j, i)))
                    bad_pair_mass += 2*size
            assert parent == exponentiated_information(group_counts) * product_score
            assert product_score <= parent and local_errors == count_errors
            assert local_mass == len(left) * len(right)
            crossing += 2 * local_mass
            parent_error += 2 * count_errors
            sub_error += 2 * local_errors
        assert same + crossing == n*n and parent_error == sub_error
        # Direct three-draw check of the leaf-collision/cost union bound.
        failure = sum(len(nodes[i]) * len(nodes[j]) * len(nodes[k])
                      for i, j, k in product(leaves, repeat=3)
                      if any(pair in bad_pairs for pair in ((i, j), (i, k), (j, k))))
        assert bad_pair_mass <= n*n and failure <= 3 * bad_pair_mass * n
    assert len(prunings) == 26
    return len(prunings)


if __name__ == "__main__":
    checked, strict = check_restriction()
    print(f"External information chain rule: {checked} nonempty rectangles; "
          f"{strict} strict inequalities with positive restricted information.")
    print(f"Weighted tree: all {check_pruning()} depth-three prunings; "
          "ordered crossing mass, leaf-restricted information and errors, three-draw union bound.")
    print(f"Schur and Walsh: 32 colorings, {check_schur()} sum witnesses, "
          "all word-pair histograms at L=2 and 4 (9- and 49-vertex cliques).")
