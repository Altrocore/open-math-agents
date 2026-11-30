"""Verify a comparator coloring with a prescribed number of red k-cliques.

In layer i a vertex records a legal transition for the i-th base-q digit,
reading from most to least significant. Equal and less describe comparison
with the corresponding prefix of h-1. Only equal is available initially.
Edges inside layers are blue. Between consecutive layers a red edge joins
compatible transitions. All edges across more distant layers are red.

A red k-clique must choose one vertex in each of the k layers. The resulting
path is uniquely determined by its digits. Every integer from 0 through h-1
gives one such path, including leading zeros. Blue cliques use at most two
consecutive layers, each of size at most 2q.

For k >= 2 the padded version includes one dummy for each forbidden digit.
Every dummy has only blue edges to the immediately adjacent layers, so it
cannot belong to a red transversal. The gadget then has exactly q(2k-1)
vertices for every h. A blue join to any graph avoiding red K_k and blue
K_(k-4q) gives a common order and exactly h monochromatic k-cliques when
k > 4q+1. Padding matters at the endpoint k=4q+2: the unpadded orders vary
by k(q-1), whereas such an external graph has at most k-1 vertices there.

Run with python3 verify_prescribed_counts.py. Only the standard library is
needed. The small cases enumerate cliques from the graph's edges. The
larger common-order examples also count red transversals from the edges.
"""

from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Transition:
    layer: int
    start_equal: bool
    digit: int
    end_equal: bool | None  # None denotes a padding vertex.


def comparator(q: int, k: int, h: int, padded: bool) -> list[Transition]:
    if q < 2 or k < 1 or not 0 <= h <= q**k or (padded and k == 1):
        raise ValueError("invalid comparator parameters")
    digits = [0] * k
    value = max(0, h - 1)
    for i in reversed(range(k)):
        value, digits[i] = divmod(value, q)

    vertices = []
    for i, bound in enumerate(digits):
        for start_equal in ((True,) if i == 0 else (True, False)):
            for digit in range(q):
                if (i == 0 and h == 0) or (start_equal and digit > bound):
                    if padded:
                        vertices.append(Transition(i, start_equal, digit, None))
                else:
                    vertices.append(
                        Transition(i, start_equal, digit, start_equal and digit == bound)
                    )
    return vertices


def red_graph(vertices: list[Transition]) -> list[int]:
    red = [0] * len(vertices)
    for i, j in combinations(range(len(vertices)), 2):
        first, second = vertices[i], vertices[j]
        gap = second.layer - first.layer
        compatible = (
            first.end_equal is not None
            and second.end_equal is not None
            and first.end_equal == second.start_equal
        )
        if gap > 1 or (gap == 1 and compatible):
            red[i] |= 1 << j
            red[j] |= 1 << i
    return red


def complement(graph: list[int]) -> list[int]:
    mask = (1 << len(graph)) - 1
    return [mask & ~(neighbors | (1 << i)) for i, neighbors in enumerate(graph)]


def direct_clique_count(graph: list[int], k: int) -> int:
    count = 0
    for chosen in combinations(range(len(graph)), k):
        if all(graph[u] & (1 << v) for u, v in combinations(chosen, 2)):
            count += 1
    return count


def clique_histogram(graph: list[int]) -> list[int]:
    """Enumerate every clique once, removing vertices in increasing order."""
    counts = [0] * (len(graph) + 1)

    def visit(candidates: int, size: int) -> None:
        counts[size] += 1
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            vertex = bit.bit_length() - 1
            visit(candidates & graph[vertex], size + 1)

    visit((1 << len(graph)) - 1, 0)
    return counts


def red_transversals(vertices: list[Transition], red: list[int], k: int) -> int:
    """Count paths via consecutive red edges, without reading any digits."""
    previous = {i: 1 for i, vertex in enumerate(vertices) if vertex.layer == 0}
    for layer in range(1, k):
        previous = {
            i: sum(count for j, count in previous.items() if red[i] & (1 << j))
            for i, vertex in enumerate(vertices)
            if vertex.layer == layer
        }
    return sum(previous.values())


def verify_small() -> int:
    cases = 0
    for q, k in ((2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (3, 4)):
        for h in range(q**k + 1):
            for padded in (False, True):
                vertices = comparator(q, k, h, padded)
                red = red_graph(vertices)
                blue = complement(red)
                red_counts = clique_histogram(red)
                blue_counts = clique_histogram(blue)
                assert red_counts[k] == h == red_transversals(vertices, red, k)
                assert not any(red_counts[k + 1 :])
                assert not any(blue_counts[4 * q + 1 :])
                if k <= 3:
                    assert direct_clique_count(red, k) == h
                    assert direct_clique_count(blue, k) == blue_counts[k]
                if padded:
                    assert len(vertices) == q * (2 * k - 1)
                cases += 1
    for h in range(1, 5):
        vertices = comparator(4, 1, h, padded=False)
        assert len(vertices) == h == direct_clique_count(red_graph(vertices), 1)
        cases += 1
    return cases


def verify_common_order() -> int:
    q, k = 2, 10
    # At k-4q=2 take a red (k-1)-clique as the external graph.
    cases = (0, 1, 2, 9, 63, 256, 731, q**k)
    for h in cases:
        vertices = comparator(q, k, h, padded=True)
        red = red_graph(vertices)
        gadget_size = len(red)
        assert gadget_size == q * (2 * k - 1)
        assert red_transversals(vertices, red, k) == h
        outside = ((1 << (k - 1)) - 1) << gadget_size
        full_red = red + [outside ^ (1 << (gadget_size + i)) for i in range(k - 1)]
        assert len(full_red) == q * (2 * k - 1) + k - 1
        assert not any(clique_histogram(complement(full_red))[k:])
        # No red clique crosses the blue join, and the outside has only k-1 vertices.
    return len(cases)


if __name__ == "__main__":
    small_cases = verify_small()
    joined_cases = verify_common_order()
    print(f"Verified {small_cases} comparator colorings and {joined_cases} blue joins.")
