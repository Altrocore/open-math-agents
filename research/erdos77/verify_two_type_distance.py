"""Exhaustively check the two-type edit distances for C5 and Paley(17)."""

from itertools import combinations, product
from math import comb

from verify_threshold_obstructions import paley


def is_red(adjacency, u, v):
    return bool(adjacency[u] & (1 << v))


def check_clique_cap(adjacency, cap):
    vertices = range(len(adjacency))
    for color in (False, True):
        assert any(all(is_red(adjacency, u, v) == color
                       for u, v in combinations(clique, 2))
                   for clique in combinations(vertices, cap))
        assert not any(all(is_red(adjacency, u, v) == color
                           for u, v in combinations(clique, 2))
                       for clique in combinations(vertices, cap + 1))


def two_type_distance(adjacency):
    order = len(adjacency)
    full = (1 << order) - 1
    internal_red = [0] * (full + 1)
    for mask in range(1, full + 1):
        first = mask & -mask
        rest = mask ^ first
        internal_red[mask] = internal_red[rest] + (
            rest & adjacency[first.bit_length() - 1]
        ).bit_count()

    best = comb(order, 2) + 1
    witness = None
    # Keep vertex zero in the first part. The full mask allows one type.
    for left in range(1, full + 1, 2):
        right = full ^ left
        a = left.bit_count()
        b = order - a
        red_left = internal_red[left]
        red_right = internal_red[right]
        red_cross = internal_red[full] - red_left - red_right
        distance = (min(red_left, comb(a, 2) - red_left)
                    + min(red_cross, a * b - red_cross)
                    + min(red_right, comb(b, 2) - red_right))
        if distance < best:
            best, witness = distance, left
    return best, witness


def check_witness(adjacency, left, optimum):
    """Recount every edge directly for each of the eight color tables."""
    vertices = range(len(adjacency))
    part = [int(not (left & (1 << v))) for v in vertices]
    distances = {
        table: sum(table[part[u] + part[v]] != is_red(adjacency, u, v)
                   for u, v in combinations(vertices, 2))
        for table in product((False, True), repeat=3)
    }
    assert min(distances.values()) == optimum
    table = min(distances, key=distances.get)
    colors = ''.join('R' if red else 'B' for red in table)
    return [v for v in vertices if part[v] == 0], colors


def main():
    cases = (('C5', 5, 2, 3), ('Paley(17)', 17, 3, 52))
    for name, order, cap, expected in cases:
        adjacency = paley(order)
        check_clique_cap(adjacency, cap)
        optimum, witness = two_type_distance(adjacency)
        assert optimum == expected
        left, table = check_witness(adjacency, witness, optimum)
        print(f'{name}: {optimum}/{comb(order, 2)} edges; A={left}; '
              f'(AA, AB, BB)={table}; both clique caps={cap}')


if __name__ == '__main__':
    main()
