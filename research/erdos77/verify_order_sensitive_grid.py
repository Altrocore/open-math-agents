"""Check the forest obstruction and clique probability upper bound on a tiny grid."""

from itertools import combinations
from math import comb


def directions(size, bits):
    edges = [[False] * size for _ in range(size)]
    for position, (left, right) in enumerate(combinations(range(size), 2)):
        edges[left][right] = bool(bits & (1 << position))
        edges[right][left] = not edges[left][right]
    return edges


def red_neighbors(cells, rows, columns, agree_is_red):
    neighbors = [0] * len(cells)
    for first, second in combinations(range(len(cells)), 2):
        row, col = cells[first]
        other_row, other_col = cells[second]
        if row == other_row:
            red = columns[min(col, other_col)][max(col, other_col)]
        elif col == other_col:
            red = rows[min(row, other_row)][max(row, other_row)]
        else:
            red = (rows[row][other_row] == columns[col][other_col]) == agree_is_red
        if red:
            neighbors[first] |= 1 << second
            neighbors[second] |= 1 << first
    return neighbors


def add_clique_counts(counts, neighbors):
    is_clique = bytearray(len(counts))
    is_clique[0] = True
    for mask in range(1, len(counts)):
        vertex = (mask & -mask).bit_length() - 1
        rest = mask & (mask - 1)
        if is_clique[rest] and not (rest & ~neighbors[vertex]):
            is_clique[mask] = True
            counts[mask] += 1


def upper_count(chosen, number_of_tournaments):
    remaining = set(chosen)
    components = 0
    while remaining:
        component = {remaining.pop()}
        while True:
            rows = {row for row, _ in component}
            columns = {col for _, col in component}
            adjacent = {(row, col) for row, col in remaining
                        if row in rows or col in columns}
            if not adjacent:
                break
            component.update(adjacent)
            remaining.difference_update(adjacent)
        components += 1
        if len(component) != len(rows) + len(columns) - 1:
            return 0
    row_count = len({row for row, _ in chosen})
    col_count = len({col for _, col in chosen})
    rank = comb(row_count, 2) + comb(col_count, 2) - comb(components, 2)
    return number_of_tournaments // (1 << rank)


def main():
    row_count, col_count = 3, 4
    cells = [(row, col) for row in range(row_count) for col in range(col_count)]
    full = (1 << len(cells)) - 1
    n_tournaments = 1 << (comb(row_count, 2) + comb(col_count, 2))
    caps = [
        upper_count([cell for i, cell in enumerate(cells) if mask & (1 << i)], n_tournaments)
        for mask in range(1, full + 1)
    ]
    for agree_is_red in (False, True):
        counts = [[0] * (full + 1) for _ in range(2)]
        for row_bits in range(1 << comb(row_count, 2)):
            rows = directions(row_count, row_bits)
            for col_bits in range(1 << comb(col_count, 2)):
                columns = directions(col_count, col_bits)
                red = red_neighbors(cells, rows, columns, agree_is_red)
                blue = [full ^ mask ^ (1 << v) for v, mask in enumerate(red)]
                add_clique_counts(counts[0], blue)
                add_clique_counts(counts[1], red)
        for mask, cap in enumerate(caps, 1):
            assert all(tally[mask] <= cap for tally in counts), (agree_is_red, mask, cap)
    print(f"Verified {full} nonempty cell sets in each color across "
          f"all {n_tournaments} tournament pairs for both exceptional rules.")


if __name__ == "__main__":
    main()
