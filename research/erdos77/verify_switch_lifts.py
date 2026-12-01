"""Cross-check antipodal Seidel lift obstructions on small Ramsey graphs."""

from itertools import combinations, product


def edges(vertices):
    return combinations(vertices, 2)


def lift_cliques(n, red, t, antipodal):
    """Enumerate cliques directly in the graph on 2*n signed vertices."""
    def color(a, b):
        i, x = divmod(a, 2)
        j, y = divmod(b, 2)
        return antipodal if i == j else red(i, j) ^ x ^ y

    return {
        clique
        for clique in combinations(range(2 * n), t)
        if len({color(a, b) for a, b in edges(clique)}) == 1
    }


def switched_cliques(n, red, t):
    """Enumerate each support by solving for signs and testing its triangles."""
    result = set()
    for support in combinations(range(n), t):
        a, b, c, *_ = support
        target = red(a, b) ^ red(a, c) ^ red(b, c)
        if any(red(a, u) ^ red(a, v) ^ red(u, v) != target
               for u, v in edges(support[1:])):
            continue
        signs = [0, *(red(a, v) ^ target for v in support[1:])]
        for flip in (0, 1):
            result.add(tuple(2 * v + (sign ^ flip)
                             for v, sign in zip(support, signs)))
    return result


def largest_marked_set(n, cliques):
    forbidden = {sum(1 << (v // 2) for v in clique if v % 2)
                 for clique in cliques}
    if 0 in forbidden:
        raise ValueError("The positive layer already contains a forbidden clique")
    return max(mask.bit_count() for mask in range(1 << n)
               if all(mask & clause != clause for clause in forbidden))


def check(n, red, t, expected):
    assert all(len({red(a, b) for a, b in edges(support)}) == 2
               for support in combinations(range(n), t - 1))
    predicted = switched_cliques(n, red, t)
    for antipodal in (0, 1):
        assert lift_cliques(n, red, t, antipodal) == predicted
    maximum = largest_marked_set(n, predicted)
    assert (len(predicted), maximum) == expected
    if n <= 5:
        # Compare the clause optimum with all induced partial lifts.
        direct_maximum = 0
        actual = lift_cliques(n, red, t, 0)
        for choices in product((0, 1), repeat=n):
            keep = {2 * v for v in range(n)}
            keep.update(2 * v + 1 for v, chosen in enumerate(choices) if chosen)
            if all(not set(clique) <= keep for clique in actual):
                direct_maximum = max(direct_maximum, sum(choices))
        assert maximum == direct_maximum
    print(f"n={n}, target={t}: {len(predicted)} obstructing lift cliques,"
          f" {maximum} negative copies can be retained")


def check_supports():
    """Check every signing on four vertices, including both target colors."""
    pairs = list(edges(range(4)))
    for signing in product((0, 1), repeat=len(pairs)):
        table = dict(zip(pairs, signing))
        red = lambda a, b: table[min(a, b), max(a, b)]
        for t in (3, 4):
            predicted = switched_cliques(4, red, t)
            for antipodal in (0, 1):
                assert lift_cliques(4, red, t, antipodal) == predicted


def is_mono(vertices, red, target):
    return all(red(a, b) == target for a, b in edges(vertices))


def clique_cap(vertices, red, target):
    for size in range(len(vertices), 0, -1):
        if any(is_mono(clique, red, target)
               for clique in combinations(vertices, size)):
            return size
    return 0


def check_clone_genealogies():
    """Test signed copies, with 1 for red and 0 for blue.

    A child of u with copy bit d has edges G(u,v) XOR d to v != u.
    Its parent edge is free. Its accumulated parity is p(u) XOR d,
    so switching by accumulated parities makes it an ordinary twin.
    """
    count = 0

    def visit(table, parity, parents):
        nonlocal count
        count += 1
        n = len(parity)

        def normalized(a, b):
            return table[min(a, b), max(a, b)] ^ parity[a] ^ parity[b]

        for child, parent in enumerate(parents, 1):
            for v in range(child):
                if v != parent:
                    assert normalized(child, v) == normalized(parent, v)

        for vertices in combinations(range(n), 4):
            degrees = [sum(normalized(a, b) for b in vertices if a != b)
                       for a in vertices]
            assert sorted(degrees) != [1, 1, 2, 2]

        for bit in (0, 1):
            block = [v for v in range(n) if parity[v] == bit]
            assert len(block) <= (clique_cap(block, normalized, 0)
                                  * clique_cap(block, normalized, 1))

        if n < 5:
            for parent, flip, parent_edge in product(range(n), (0, 1), (0, 1)):
                new_edges = {
                    (v, n): parent_edge if v == parent
                    else table[min(v, parent), max(v, parent)] ^ flip
                    for v in range(n)
                }
                visit(table | new_edges, parity + [parity[parent] ^ flip],
                      parents + [parent])

    visit({}, [0], [])
    assert count == 6565
    print(f"Verified {count} signed clone genealogies through five vertices")


def check_grid_replacement():
    """Each C5 fiber has two red pairs with all blue edges between pairs."""
    vertices = list(product(range(5), range(2), range(2)))
    order = sorted(vertices, key=lambda v: (v[2], v[1], v[0]))

    def red(a, b):
        if a[0] == b[0]:
            return a[1] == b[1]
        return (a[0] - b[0]) % 5 in {1, 4}

    assert len(vertices) == 20
    for i, (label, row, col) in enumerate(order[5:], 5):
        parent = (label, row, 0) if col else (label, 0, 0)
        previous = order[:i]
        assert parent in previous
        assert all(red(order[i], v) == red(parent, v)
                   for v in previous if v != parent)
    for target in (0, 1):
        assert any(is_mono(clique, red, target)
                   for clique in combinations(vertices, 4))
        assert not any(is_mono(clique, red, target)
                       for clique in combinations(vertices, 5))
    print("Verified grid replacement of C5 on 20 vertices with caps (4, 4)")


def main():
    check_clone_genealogies()
    check_grid_replacement()
    check_supports()
    check(5, lambda a, b: (a - b) % 5 in {1, 4}, 4, (0, 5))
    squares = {x * x % 17 for x in range(1, 17)}
    check(17, lambda a, b: (a - b) % 17 in squares, 5, (0, 17))
    check(5, lambda a, b: (a < 2) != (b < 2), 5, (2, 3))


if __name__ == "__main__":
    main()
