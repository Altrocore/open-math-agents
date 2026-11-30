"""Check one-vertex extension obstructions for Yue Ma's pinned K1660 coloring.

Pass the path to r1212_1660.graph. See MA_EXTENSION.md for the source and proof.
Requires only the Python standard library and uses the archive's vertex ordering.
"""

import argparse
import hashlib
import json
from itertools import combinations
from pathlib import Path


FIELD = 797
BULK = 1575
ORDER = 1660
DIGEST = "07c5cbb696c1d7662870b42e6a1c508e7ef46bf2313f01d297f914e62448867d"
SQUARES = {x * x % FIELD for x in range(1, FIELD)}
REMOVED = dict(zip(
    [f"c{i}" for i in range(10)] + [f"i{i}" for i in range(10)] + ["i6bar"],
    [930, 926, 1573, 1338, 1479, 1483, 1492, 1582, 1586, 1595,
     1061, 1588, 1576, 1549, 1554, 1594, 1472, 1557, 1079, 1267, 675],
))
BULK_LABELS = [v for v in range(2 * FIELD + 2) if v not in REMOVED.values()]
CERTIFICATE = Path(__file__).with_name("certificates") / "ma1660_fixed_rows.json"
ROBUST_CERTIFICATE = CERTIFICATE.with_name("ma1660_robust_rows.json")
FLIP_TEMPLATES = CERTIFICATE.with_name("ma1660_flip_templates.json")


def mathon_red(left, right):
    assert left != right
    u, v = sorted((left, right))
    if v >= 2 * FIELD:
        return u // FIELD == v - 2 * FIELD
    delta = (v - u) % FIELD
    return delta != 0 and ((delta in SQUARES) == (u // FIELD == v // FIELD))


def satisfiable(clauses):
    """DPLL with unit propagation. A signed integer denotes a core edge."""
    if not clauses:
        return True
    shortest = min(clauses, key=len)
    if not shortest:
        return False
    literal = next(iter(shortest))
    choices = [literal] if len(shortest) == 1 else [literal, -literal]
    for choice in choices:
        remaining = [row - {-choice} for row in clauses if choice not in row]
        if satisfiable(remaining):
            return True
    return False


def check_witness(graph, name, color, core, bulk):
    assert color in (0, 1)
    assert all(BULK <= v < ORDER for v in core)
    assert all(0 <= v < BULK for v in bulk)
    vertices = bulk + core
    assert len(vertices) == len(set(vertices)) == 11
    assert all(graph[u][v] == graph[v][u] == 48 + color
               for u, v in combinations(vertices, 2))
    for v in bulk:
        red = mathon_red(REMOVED[name], BULK_LABELS[v]) if name in REMOVED else name == "R"
        assert red == bool(color)


def check_fixed_rows(graph, certificate):
    assert set(certificate) == set(REMOVED) | {"R", "B"}
    supports = []
    for name, witnesses in certificate.items():
        clauses = []
        support = set()
        for color, core, bulk in witnesses:
            check_witness(graph, name, color, core, bulk)
            # A blue old clique requires at least one new red edge and conversely.
            clauses.append(frozenset((1 - 2 * color) * (v + 1) for v in core))
            support.update(bulk)
        assert not satisfiable(clauses), name
        supports.append(len(support))
    count = sum(map(len, certificate.values()))
    assert count == 323
    print(f"{len(supports)} fixed rows excluded by {count} checked K11 witnesses "
          f"on {min(supports)} to {max(supports)} bulk coordinates per row.")


def check_robust_rows(graph, data):
    radius = data["radius"]
    assert type(radius) is int and radius >= 25
    certificates = data["certificates"]
    assert set(certificates) == set(REMOVED) | {"R", "B"}
    count = 0
    for name, witnesses in certificates.items():
        clauses = []
        for color, core, completions in witnesses:
            assert len(completions) >= radius + 1
            used = set()
            for bulk in completions:
                check_witness(graph, name, color, core, bulk)
                assert used.isdisjoint(bulk)
                used.update(bulk)
            clauses.append(frozenset((1 - 2 * color) * (v + 1) for v in core))
        assert not satisfiable(clauses), name
        count += len(clauses)
    print(f"{len(certificates)} Hamming balls of radius {radius} excluded by "
          f"{count} clauses with at least {radius + 1} disjoint bulk completions each.")


def check_affine_bound(graph, certificate):
    assert len(BULK_LABELS) == BULK and max(BULK_LABELS) < 2 * FIELD
    for row, u in enumerate(BULK_LABELS):
        for column in range(row):
            expected = 48 + mathon_red(u, BULK_LABELS[column])
            assert graph[row][column] == graph[column][row] == expected
    assert len(SQUARES) == (FIELD - 1) // 2 and FIELD - 1 in SQUARES
    for color, name in [(0, "B"), (1, "R")]:
        constant = [v for v in range(BULK, ORDER) if
                    graph[v][:BULK] == bytes([48 + color]) * BULK]
        assert len(constant) == 11
        assert all(graph[u][v] == graph[v][u] == 49 - color
                   for u, v in combinations(constant, 2))
        assert all(all(graph[u][v] == 48 + color for u in range(BULK)) for v in constant)
        base = next(bulk for c, _, bulk in certificate[name] if c == color and len(bulk) == 10)
        seed = [BULK_LABELS[v] for v in base]
        assert len({v % FIELD for v in seed}) == 10
        assert all(mathon_red(u, v) == bool(color) for u, v in combinations(seed, 2))
        counts = [sum(u != v and u // FIELD == v // FIELD for u in seed) for v in seed]
        # Mixing the two root types gives an average of 9/2 petals in each layer.
        assert 2 * min(counts) <= 9 <= 2 * max(counts)
        def deleted_neighbors(u):
            return sum(v < 2 * FIELD and v % FIELD != u % FIELD
                       and mathon_red(u, v) == bool(color) for v in REMOVED.values())
        worst = max(map(deleted_neighbors, BULK_LABELS))
        transversal = (FIELD - 1 + 8) // 9
        assert transversal - worst >= 73
        print(f"{name} affine bound: at least {transversal - worst} changed "
              f"incidences away from any surviving center (worst deletion {worst}).")
    finite_deleted = sum(v < 2 * FIELD for v in REMOVED.values())
    minority = (2 * FIELD + 9) // 10 - finite_deleted
    assert minority >= 141
    print(f"At least {minority} incidences of each color into the bulk are necessary.")
    print("All 1596 Mathon labels and both constant rows excluded.")


def canonical_pair(g, v):
    """Return the canonical pair and the affine map from it to (g,v)."""
    if g >= 2 * FIELD:
        swap = g - 2 * FIELD
        return (2 * FIELD, FIELD * ((v // FIELD) ^ swap)), 1, v % FIELD, swap
    diff = (v - g) % FIELD
    assert diff
    rep = 1 if diff in SQUARES else 2
    scale = diff * pow(rep, -1, FIELD) % FIELD
    swap = g // FIELD
    return (0, rep + FIELD * ((v // FIELD) ^ swap)), scale, g % FIELD, swap


def check_changed_edges():
    templates = {}
    for key, families in json.loads(FLIP_TEMPLATES.read_text()).items():
        g, v = map(int, key.split(","))
        color = not mathon_red(g, v)
        indexed = []
        for packing in families:
            membership = [0] * (2 * FIELD)
            for j, clique in enumerate(packing):
                assert len(clique) == len(set(clique)) == 9
                assert all(0 <= u < 2 * FIELD and u not in (g, v) for u in clique)
                assert all(mathon_red(u, w) == color for u, w in combinations(clique, 2))
                for u in clique:
                    assert mathon_red(g, u) == mathon_red(v, u) == color
                    assert not membership[u]
                    membership[u] = 1 << j
            indexed.append((len(packing), membership))
        templates[g, v] = indexed
    assert 2 not in SQUARES
    finite = [(0, i) for i in (1, 2, FIELD + 1, FIELD + 2)]
    assert set(templates) == set(finite) | {(2 * FIELD, 0), (2 * FIELD, FIELD)}
    guaranteed = min(max(size for size, _ in templates[key]) for key in finite)
    deleted = [u for u in REMOVED.values() if u < 2 * FIELD]
    total = (FIELD - 1 + 8) // 9 + guaranteed - len(deleted)
    assert total >= 104
    print(f"Combining both directions requires {total} changed off-center incidences "
          "at each of the 1575 surviving labels.")

    def untouched(size, membership, preimages):
        hits = 0
        for u in preimages:
            hits |= membership[u]
        return size - hits.bit_count()

    minima = []
    for g in REMOVED.values():
        lower = [ORDER, ORDER]
        for v in BULK_LABELS:
            if g < 2 * FIELD and g % FIELD == v % FIELD:
                continue
            key, scale, shift, swap = canonical_pair(g, v)
            assert scale in SQUARES and mathon_red(g, v) == mathon_red(*key)
            inv = pow(scale, -1, FIELD)
            preimages = [FIELD * ((u // FIELD) ^ swap) + ((u - shift) * inv) % FIELD
                         for u in deleted]
            surviving = max(untouched(size, incidence, preimages)
                            for size, incidence in templates[key])
            color = int(not mathon_red(g, v))
            lower[color] = min(lower[color], surviving)
        assert all(25 <= bound < ORDER for bound in lower)
        minima.append(sum(lower))
    assert min(minima) >= 57
    print(f"At least {min(minima)} changed bulk incidences at each of the 21 removed labels.")


def check_rejected_candidate(graph, fixed, robust):
    data = json.loads(CERTIFICATE.with_name("ma1660_rejected_row.json").read_text())
    red = set(data["red"])
    assert len(red) == ORDER // 2 and all(0 <= v < ORDER for v in red)
    tests = set()
    for witnesses in fixed.values():
        for color, core, bulk in witnesses:
            tests.add((color, tuple(sorted(core + bulk))))
    for witnesses in robust["certificates"].values():
        for color, core, completions in witnesses:
            for bulk in completions:
                tests.add((color, tuple(sorted(core + bulk))))
    for color, vertices in tests:
        assert any((v in red) != bool(color) for v in vertices)
    for color in (0, 1):
        vertices = data["missed"][str(color)]["vertices"]
        assert len(vertices) == len(set(vertices)) == 11
        assert all(0 <= v < ORDER and (v in red) == bool(color) for v in vertices)
        assert all(graph[u][v] == graph[v][u] == 48 + color for u, v in combinations(vertices, 2))
    print(f"A balanced unrestricted row passes all {len(tests)} distinct stored K11 tests "
          "and still creates a K12 in each color.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    raw = args.graph.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST, "unexpected Ma graph"
    graph = raw.splitlines()
    assert len(graph) == ORDER and all(len(row) == ORDER for row in graph)
    certificate = json.loads(CERTIFICATE.read_text())
    robust = json.loads(ROBUST_CERTIFICATE.read_text())
    check_fixed_rows(graph, certificate)
    check_robust_rows(graph, robust)
    check_affine_bound(graph, certificate)
    check_changed_edges()
    check_rejected_candidate(graph, certificate, robust)


if __name__ == "__main__":
    main()
