"""Exhaust the rectangle identities used for random grid colorings."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def rectangle_bit(left, right):
    row, column = left
    other_row, other_column = right
    return (min(row, other_row), max(row, other_row),
            min(column, other_column), max(column, other_column))


def mixed_bits(cells):
    return {rectangle_bit(a, b) for a, b in combinations(cells, 2)
            if a[0] != b[0] and a[1] != b[1]}


def check_cell_sets():
    cells = list(product(range(4), repeat=2))
    rectangles = [
        frozenset(product(rows, columns))
        for rows in combinations(range(4), 2)
        for columns in combinations(range(4), 2)
    ]
    tested = 0
    for size in range(1, len(cells) + 1):
        for choice in combinations(cells, size):
            occupied = set(choice)
            rows = Counter(row for row, column in choice)
            columns = Counter(column for row, column in choice)
            degrees = [*rows.values(), *columns.values()]
            wedges = sum(comb(degree, 2) for degree in degrees)
            cycles = sum(rectangle <= occupied for rectangle in rectangles)
            bits = len(mixed_bits(choice))
            assert bits == comb(size, 2) - wedges - cycles
            if 2 * max(degrees) <= size:
                assert 4 * bits >= size * (len(degrees) - 6)
            if 4 * max(degrees) <= size:
                deficit = 2 * size - len(degrees)
                assert 32 * (wedges + cycles) <= 7 * size * deficit
            tested += 1
    return tested


def check_matching_pairs():
    tested = 0
    for size in range(1, 5):
        matchings = [
            frozenset(zip(rows, columns))
            for rows in combinations(range(4), size)
            for columns in permutations(range(4), size)
        ]
        bits = {matching: mixed_bits(matching) for matching in matchings}
        for first, second in product(matchings, repeat=2):
            common = len(first & second)
            swaps = sum(
                (row, other_column) in second and (other_row, column) in second
                for (row, column), (other_row, other_column) in combinations(first, 2)
            )
            assert len(bits[first] & bits[second]) == comb(common, 2) + swaps
            tested += 1
    return tested


if __name__ == "__main__":
    print(f"Verified the mixed-bit count on {check_cell_sets()} nonempty 4 by 4 masks.")
    print(f"Verified shared bits on {check_matching_pairs()} ordered matching pairs.")
