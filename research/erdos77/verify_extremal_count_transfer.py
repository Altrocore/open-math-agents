"""Exact small labeled counts and independent/shared Bernoulli-sample comparisons."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb


@cache
def edges(n):
    return tuple(combinations(range(n), 2))


@cache
def graph_types(n):
    """One representative and its labeled multiplicity for each graph on n <= 4."""
    pairs = edges(n)
    moves = [[pairs.index(tuple(sorted((perm[u], perm[v])))) for u, v in pairs]
             for perm in permutations(range(n))]
    unseen = set(range(1 << len(pairs)))
    result = []
    while unseen:
        graph = min(unseen)
        orbit = {sum(1 << move[i] for i in range(len(pairs)) if graph >> i & 1)
                 for move in moves}
        unseen.difference_update(orbit)
        result.append((graph, len(orbit)))
    return result


@cache
def cliques(n, graph, size, red):
    pairs = edges(n)
    return [group for group in combinations(range(n), size)
            if all(bool(graph >> pairs.index(edge) & 1) == red
                   for edge in combinations(group, 2))]


@cache
def assignments(left_size, right_size):
    """Bit j represents the j-th assignment to all cross edges."""
    width = 1 << (left_size * right_size)
    full = (1 << width) - 1
    red = []
    for i in range(left_size * right_size):
        period = 1 << i
        word = ((1 << period) - 1) << period
        used = 2 * period
        while used < width:
            word |= word << used
            used *= 2
        red.append(word)
    return full, red


@cache
def rectangle(left_size, right_size, left, right, red):
    full, red_masks = assignments(left_size, right_size)
    word = full
    for u in left:
        for v in right:
            edge = red_masks[u * right_size + v]
            word &= edge if red else full ^ edge
    return word


def labeled_count(n, k, prescribed_pairs=False):
    if prescribed_pairs:
        assert (n, k) == (8, 4)
    if n < k:
        return 1 << comb(n, 2)
    a = n // 2
    b = n - a
    full, _ = assignments(a, b)
    total = 0
    for left, lm in graph_types(a):
        for right, rm in graph_types(b):
            if any(cliques(a, left, k, c) or cliques(b, right, k, c)
                   for c in (False, True)):
                continue
            valid = full
            for c in (False, True):
                for i in range(max(1, k - b), min(a, k - 1) + 1):
                    for x in cliques(a, left, i, c):
                        for y in cliques(b, right, k - i, c):
                            valid &= full ^ rectangle(a, b, x, y, c)
            if prescribed_pairs:
                # In the four-vertex right shore, two fixed disjoint pairs
                # must be red and blue in that order. Each of six ordered
                # partitions occurs equally often under uniform relabeling.
                hits = sum(set(x).isdisjoint(y) for x in cliques(b, right, 2, True)
                           for y in cliques(b, right, 2, False))
                rm, remainder = divmod(rm * hits, 6)
                assert remainder == 0
            total += lm * rm * valid.bit_count()
    return total


def binomial_tail(n, p, limit):
    return sum(comb(n, i) * p**i * (1 - p)**(n - i)
               for i in range(min(n, limit) + 1))


def check_recurrence():
    counts = {(k, n): labeled_count(n, k) for k in (3, 4) for n in range(1, 9)}
    assert [counts[3, n] for n in range(1, 9)] == [1, 2, 6, 18, 12, 0, 0, 0]
    assert counts[4, 4] == 62
    cases = 0
    for k, s, ramsey_sk, smaller_order in [(3, 1, 1, 1), (4, 1, 1, 5), (4, 2, 4, 1)]:
        p = Fraction(1, 2**s)
        prefactor = Fraction(comb(ramsey_sk, s), 2**comb(s, 2))**2
        for n in range(ramsey_sk, 9 - 2*s):
            if not counts[k, n]:
                continue
            q_old = Fraction(counts[k, n], 2**comb(n, 2))
            q_new = Fraction(counts[k, n + 2*s], 2**comb(n + 2*s, 2))
            assert q_new / q_old <= prefactor * binomial_tail(n, p, smaller_order)
            cases += 1
    print(f"Labeled counts through 8 vertices: A_4(8)={counts[4, 8]}; {cases} recurrence checks.")
    fixed = Fraction(labeled_count(8, 4, prescribed_pairs=True), 2**28)
    q_eight = Fraction(counts[4, 8], 2**28)
    q_four = Fraction(counts[4, 4], 2**6)
    tail = binomial_tail(4, Fraction(1, 4), 1)
    assert q_eight / 36 < fixed < q_four * tail / 4
    print(f"Eight-vertex avoidance with prescribed red and blue pairs: {fixed}.")


def check_samples(n, red_edges, threshold, smaller_order, expected):
    # Both examples use s=2, hence p=1/4 and sample weight 3^(n-|S|)/4^n.
    red_masks, blue_masks = [], []
    for group in combinations(range(n), threshold):
        inside = set(combinations(group, 2))
        mask = sum(1 << v for v in group)
        if inside <= red_edges:
            red_masks.append(mask)
        if inside.isdisjoint(red_edges):
            blue_masks.append(mask)
    states = []
    for sample in range(2**n):
        weight = 3**(n - sample.bit_count())
        red_ok = not any(sample & mask == mask for mask in red_masks)
        blue_ok = not any(sample & mask == mask for mask in blue_masks)
        states.append((weight, red_ok, blue_ok))
    independent = Fraction(sum(w * z for w, red_ok, _ in states if red_ok
                               for z, _, blue_ok in states if blue_ok), 4**(2*n))
    shared = Fraction(sum(w for w, r, b in states if r and b), 4**n)
    tail = binomial_tail(n, Fraction(1, 4), smaller_order)
    assert (independent, shared, tail) == expected
    assert independent < shared <= tail
    print(f"Fixed host on {n}: independent={independent}, shared={shared}, tail={tail}.")


if __name__ == "__main__":
    check_recurrence()
    cycle = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}
    check_samples(5, cycle, 2, 1,
                  (Fraction(783, 1024)**2, Fraction(81, 128), Fraction(81, 128)))
    red_triangle = {(0, 1), (0, 2), (1, 2)}
    check_samples(6, red_triangle, 3, 5,
                  (Fraction(233037, 262144), Fraction(3645, 4096), Fraction(4095, 4096)))
