"""Replay the prime extension construction on every labeled seed of order 2–5.

Run with Python 3.10 or later. No catalogue downloads are needed.
"""

from itertools import combinations

from verify_catalogue_factors import clique_masks, vertices
from verify_prime_cores import prime_by_pair_closure


def red_graph(n, edges):
    adjacency = [0] * n
    for u, v in edges:
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
    return adjacency


def blue_graph(red):
    full = (1 << len(red)) - 1
    return [full ^ row ^ (1 << u) for u, row in enumerate(red)]


def minimum_threshold(red):
    full = (1 << len(red)) - 1
    blue = blue_graph(red)
    for size in range(3, len(red) + 2):
        if all(next(clique_masks(color, size, full), None) is None for color in (red, blue)):
            return size
    raise AssertionError("no avoiding threshold found")


def label_classes(red):
    """Find minimum modules directly from the seed's subsets."""
    n = len(red)
    full = (1 << n) - 1
    minimal = []
    for size in range(2, n + 1):
        for members in combinations(range(n), size):
            mask = sum(1 << vertex for vertex in members)
            if any(previous & mask == previous for previous in minimal):
                continue
            if all((red[u] & mask) in (0, mask) for u in vertices(full ^ mask)):
                minimal.append(mask)

    pairs = [mask for mask in minimal if mask.bit_count() == 2]
    labels = [0] * n
    for u in range(n):
        twins = sorted(v for v in range(n) if v != u and ((1 << u) | (1 << v)) in pairs)
        labels[u] = sum(v < u for v in twins)
    for mask in minimal:
        if mask.bit_count() > 2:
            u, v, *_ = vertices(mask)
            labels[u], labels[v] = 0, 1
    return labels


def refine_labels(labels, count):
    """Split used classes to reach the requested number of labels."""
    refined = labels.copy()
    for new_label in range(max(refined) + 1, count):
        u = next(u for u, label in enumerate(refined) if refined.count(label) > 1)
        refined[u] = new_label
    return refined


def extend(red, labels):
    n = len(red)
    m = max(labels) + 1
    markers = range(n, n + m)
    a1, a2, b = range(n + m, n + m + 3)
    edges = [(u, v) for u, row in enumerate(red) for v in vertices(row) if u < v]
    edges.extend(combinations(markers, 2))
    edges.extend((u, n + label) for u, label in enumerate(labels))
    edges.extend((u, anchor) for u in range(n) for anchor in (a1, a2))
    edges.extend((u, b) for u in markers)
    edges.append((a1, b))
    return red_graph(n + m + 3, edges)


def check_extension(red, labels, extension, k):
    n = len(red)
    m = len(set(labels))
    assert set(labels) == set(range(m))
    old = (1 << n) - 1
    full = (1 << len(extension)) - 1
    added = full ^ old
    assert 2 <= m <= k - 1
    assert len(extension) == n + m + 3 <= n + k + 2
    if m == k - 1:
        assert len(extension) == n + k + 2
    assert [row & old for row in extension[:n]] == red
    assert prime_by_pair_closure(extension)
    for color in (extension, blue_graph(extension)):
        assert next(clique_masks(color, k + 1, full), None) is None
        # A mixed clique with two new vertices contains such a triangle.
        for u in range(n):
            assert next(clique_masks(color, 2, color[u] & added), None) is None


def check_all_seeds():
    seeds = 0
    extensions = 0
    for n in range(2, 6):
        edges = list(combinations(range(n), 2))
        for bits in range(1 << len(edges)):
            seed = red_graph(n, (edges[i] for i in vertices(bits)))
            k_min = minimum_threshold(seed)
            labels = label_classes(seed)
            for m in range(max(labels) + 1, n + 1):
                refined = refine_labels(labels, m)
                k = max(k_min, m + 1)
                check_extension(seed, refined, extend(seed, refined), k)
                extensions += 1
            seeds += 1
    return seeds, extensions


def check_prescribed_recolorings():
    # A nine-vertex restriction of Paley(17), checked here at threshold four.
    residues = {x * x % 17 for x in range(1, 17)}
    host = red_graph(9, ((u, v) for u, v in combinations(range(9), 2) if (v - u) % 17 in residues))
    assert minimum_threshold(host) == 4
    checked = 0
    for prescribed in combinations(range(9), 6):
        retained = [u for u in range(9) if u not in prescribed]
        seed = red_graph(3, ((i, j) for i, j in combinations(range(3), 2)
                             if host[retained[i]] >> retained[j] & 1))
        labels = refine_labels(label_classes(seed), 3)
        extension = extend(seed, labels)
        check_extension(seed, labels, extension, 4)
        mapping = retained + list(prescribed)
        recolored = red_graph(9, ((mapping[u], mapping[v]) for u, row in enumerate(extension)
                                   for v in vertices(row) if u < v))
        for u, v in combinations(retained, 2):
            assert bool(recolored[u] >> v & 1) == bool(host[u] >> v & 1)
        assert prime_by_pair_closure(recolored)
        checked += 1
    return checked


if __name__ == "__main__":
    seeds, extensions = check_all_seeds()
    print(f"Checked {extensions} extensions of all {seeds} labeled seeds of orders 2–5.")
    print(f"Same-order preservation checked for all {check_prescribed_recolorings()} prescribed sets.")
