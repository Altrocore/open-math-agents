"""Find largest induced prime subgraphs in the pinned Ramsey catalogues.

A prime graph here has at least four vertices and has no nontrivial proper
module. The decomposition uses partition refinement with excluded pivots.
The independent prime test uses closures of vertex pairs under splitters.
"""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import comb

from verify_catalogue_factors import CATALOGUES, CERTIFICATE, clique_masks, decode_graph6, vertices


def components(adjacency, available, complement=False):
    """Connected components of an induced graph, in the requested color."""
    remaining = available
    while remaining:
        start = remaining & -remaining
        frontier = start
        remaining ^= start
        component = start
        while frontier:
            bit = frontier & -frontier
            frontier ^= bit
            neighbors = adjacency[bit.bit_length() - 1]
            if complement:
                neighbors = available & ~(neighbors | bit)
            new = remaining & neighbors
            remaining ^= new
            frontier |= new
            component |= new
        yield component


def modules_avoiding(adjacency, available, pivot):
    """Find the maximal modules that omit the pivot.

    No split can separate two points of a module already contained in a
    block, since its splitter is outside the full block.
    """
    blocks = [available ^ (1 << pivot)]
    while True:
        refined = []
        for block in blocks:
            for outside in vertices(available ^ block):
                part = block & adjacency[outside]
                if part and part != block:
                    refined.extend((part, block ^ part))
                    break
            else:
                refined.append(block)
        if len(refined) == len(blocks):
            return refined
        blocks = refined


def modular_partition(adjacency, available):
    """Return red components, blue components, or maximal proper modules."""
    red = list(components(adjacency, available))
    if len(red) > 1:
        return red, "empty"
    blue = list(components(adjacency, available, complement=True))
    if len(blue) > 1:
        return blue, "complete"
    candidates = {
        block
        for pivot in vertices(available)
        for block in modules_avoiding(adjacency, available, pivot)
    }
    maximal = []
    for block in sorted(candidates, key=lambda mask: (-mask.bit_count(), mask)):
        if not any(block & other == block for other in maximal):
            maximal.append(block)
    return maximal, "prime"


def induced(adjacency, source_vertices):
    return [
        sum(1 << j for j, v in enumerate(source_vertices) if (adjacency[u] >> v) & 1)
        for u in source_vertices
    ]


def checked_quotient(adjacency, available, blocks):
    """Check the partition and the uniformity of each quotient edge."""
    used = 0
    for block in blocks:
        if not block or block & used or block & ~available:
            raise ValueError("blocks do not form a disjoint partition")
        used |= block
    if used != available:
        raise ValueError("blocks do not cover the graph")
    representatives = tuple(next(vertices(block)) for block in blocks)
    for i, j in combinations(range(len(blocks)), 2):
        expected = blocks[j] if (adjacency[representatives[i]] >> representatives[j]) & 1 else 0
        if any(adjacency[u] & blocks[j] != expected for u in vertices(blocks[i])):
            raise ValueError("a cross-block edge is not uniform")
    return representatives, induced(adjacency, representatives)


def prime_by_pair_closure(adjacency):
    """Every module containing a pair must contain its iterative splitters."""
    n = len(adjacency)
    if n < 4:
        return False
    full = (1 << n) - 1
    for u, v in combinations(range(n), 2):
        closure = (1 << u) | (1 << v)
        while closure != full:
            expanded = closure
            for outside in vertices(full ^ closure):
                neighbors = adjacency[outside] & closure
                if neighbors and neighbors != closure:
                    expanded |= 1 << outside
            if expanded == closure:
                return False
            closure = expanded
    return True


def largest_prime(adjacency):
    """Return vertices of a largest induced prime subgraph, or ().

    A prime induced subgraph meeting multiple modules takes at most one
    vertex from each. It therefore lies in the quotient. Within a module
    the same argument applies recursively. A complete or empty quotient has
    no induced prime subgraph, while a prime quotient is itself a candidate.
    """
    def visit(available):
        if available.bit_count() < 4:
            return ()
        blocks, kind = modular_partition(adjacency, available)
        representatives, quotient = checked_quotient(adjacency, available, blocks)
        if kind == "prime":
            if not prime_by_pair_closure(quotient):
                raise ValueError("the quotient fails the independent prime test")
            best = representatives
        else:
            n = len(quotient)
            expected = [0] * n if kind == "empty" else [((1 << n) - 1) ^ (1 << v) for v in range(n)]
            if quotient != expected or prime_by_pair_closure(quotient):
                raise ValueError("the quotient fails the degenerate test")
            best = ()
        for block in blocks:
            candidate = visit(block)
            if len(candidate) > len(best):
                best = candidate
        return best

    return visit((1 << len(adjacency)) - 1)


def graph(n, edges):
    adjacency = [0] * n
    for u, v in edges:
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
    return adjacency


def check_examples():
    c5 = graph(5, [(i, (i + 1) % 5) for i in range(5)])
    block = tuple(i // 2 for i in range(10))
    blow_up = graph(10, [
        (u, v) for u, v in combinations(range(10), 2)
        if (c5[block[u]] >> block[v]) & 1
    ])
    # A C5 quotient with an induced P6 in its first module.
    parts = (0,) * 6 + tuple(range(1, 5))
    nested = graph(10, [
        (u, v) for u, v in combinations(range(10), 2)
        if (c5[parts[u]] >> parts[v]) & 1 or (v < 6 and v == u + 1)
    ])
    complete = graph(6, combinations(range(6), 2))
    empty = graph(6, [])
    disjoint_paths = graph(9, [(i, i + 1) for i in (*range(4), *range(5, 8))])
    for adjacency, expected in [(c5, 5), (blow_up, 5), (nested, 6),
                                (complete, 0), (empty, 0), (disjoint_paths, 5)]:
        if len(largest_prime(adjacency)) != expected:
            raise ValueError("prime-core example failed")
    print("Prime C5, its two blow-ups, complete/empty graphs, and disjoint paths verified")


def check_join_witness(seed):
    # Two red-joined (3,5)-avoiders give a (5,5)-avoider.
    n = len(seed)
    side = (1 << n) - 1
    red = [neighbors | (side << n) for neighbors in seed]
    red.extend((neighbors << n) | side for neighbors in seed)
    full = (1 << (2 * n)) - 1
    blue = [full ^ (1 << v) ^ neighbors for v, neighbors in enumerate(red)]
    for color in (red, blue):
        if next(clique_masks(color, 5, full), None) is not None:
            raise ValueError("the joined witness contains a forbidden clique")
    if len(largest_prime(red)) != n:
        raise ValueError("the joined witness has the wrong prime order")
    print(f"Joined witness on {2*n} vertices avoids K5 in both colors and has prime order {n}")


def check_integers():
    # For f(x) = (1+x)log(1+x) - x log x, exponentiate 100 f(1/25).
    if not 26**104 < 2**25 * 25**100:
        raise ValueError("the entropy certificate failed")
    if not 100 * comb(48, 24)**2 < 2**97:
        raise ValueError("the central binomial certificate failed")
    if not 65**520 < 2**64 * 64**512:
        raise ValueError("the half-threshold error estimate failed")
    print("All three exact integer inequalities verified")


def cyclic_prime_extension(seed, r):
    """Adjoin red and blue r-cliques with two cyclic red edges per red root."""
    n = len(seed)
    red_vertices = range(n, n + r)
    blue_vertices = range(n + r, n + 2 * r)
    edges = [(u, v) for u, v in combinations(range(n), 2) if (seed[u] >> v) & 1]
    edges.extend(combinations(red_vertices, 2))
    edges.extend((u, v) for u in range(n) for v in blue_vertices)
    for i, u in enumerate(red_vertices):
        edges.extend(((u, blue_vertices[i]), (u, blue_vertices[(i + 1) % r])))
    edges.append((0, red_vertices[0]))
    return graph(n + 2 * r, edges)


def check_cyclic_extension(seed, r, expected):
    red = cyclic_prime_extension(seed, r)
    n = len(red)
    full = (1 << n) - 1
    blue = [full ^ neighbors ^ (1 << v) for v, neighbors in enumerate(red)]
    if len(largest_prime(red)) != n or not prime_by_pair_closure(red):
        raise ValueError(f"cyclic extension at r={r} is not prime")
    cliques = []
    for color in (red, blue):
        if next(clique_masks(color, r + 1, full), None) is not None:
            raise ValueError(f"cyclic extension at r={r} exceeds a clique cap")
        cliques.append(list(clique_masks(color, r, full)))
    if tuple(map(len, cliques)) != expected:
        raise ValueError(f"cyclic extension at r={r} has unexpected top-clique counts")
    if expected == (1, 1):
        mask = (1 << r) - 1
        if cliques != [[mask << len(seed)], [mask << (len(seed) + r)]]:
            raise ValueError(f"cyclic extension at r={r} has the wrong top cliques")
    return red


def check_cyclic_extensions():
    c5 = graph(5, [(i, (i + 1) % 5) for i in range(5)])
    squares = {i * i % 17 for i in range(1, 17)}
    paley17 = graph(17, [(i, j) for i, j in combinations(range(17), 2) if j - i in squares])
    for seed, cap in ((c5, 2), (paley17, 3)):
        full = (1 << len(seed)) - 1
        blue = [full ^ neighbors ^ (1 << v) for v, neighbors in enumerate(seed)]
        if not prime_by_pair_closure(seed):
            raise ValueError("cyclic-extension seed is not prime")
        for color in (seed, blue):
            if (next(clique_masks(color, cap, full), None) is None
                    or next(clique_masks(color, cap + 1, full), None) is not None):
                raise ValueError("cyclic-extension seed has the wrong clique cap")
    for r in (5, 6, 7):
        for seed in (c5, paley17):
            check_cyclic_extension(seed, r, (1, 1))
        # The auxiliary extension has caps r-1 and one top clique of each color.
        # Both avoid vertex 0, so each of the r new opposite-block roots extends it.
        one_step_seed = check_cyclic_extension(c5, r - 1, (1, 1))
        check_cyclic_extension(one_step_seed, r, (r + 1, r + 1))
        print(f"Cyclic extensions at r={r}: unique top cliques and one-step caps verified")


def main():
    check_examples()
    check_cyclic_extensions()
    check_integers()
    certificate = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    full_prime = total = 0
    smallest_fraction = Fraction(1)
    for name, digest, _, _, n, count in CATALOGUES:
        raw = certificate[name]["graph6"].encode("ascii")
        if sha256(raw).hexdigest() != digest:
            raise ValueError(f"{name}: graph6 SHA-256 mismatch")
        lines = raw.splitlines()
        if len(lines) != count:
            raise ValueError(f"{name}: unexpected count")
        sizes = Counter()
        nonprime = []
        for index, line in enumerate(lines, start=1):
            adjacency = decode_graph6(line, n)
            core = largest_prime(adjacency)
            if core and not prime_by_pair_closure(induced(adjacency, core)):
                raise ValueError(f"{name} row {index}: reported core is not prime")
            if prime_by_pair_closure(adjacency) != (len(core) == n):
                raise ValueError(f"{name} row {index}: inconsistent full-order result")
            sizes[len(core)] += 1
            if len(core) != n:
                nonprime.append((index, len(core)))
        if name == "r35_13.g6":
            check_join_witness(decode_graph6(lines[0], n))
        minimum = Fraction(min(sizes), n)
        smallest_fraction = min(smallest_fraction, minimum)
        full_prime += sizes[n]
        total += count
        print(f"{name}: full order prime {sizes[n]}/{count}; core counts {dict(sorted(sizes.items()))}; "
              f"minimum fraction {minimum}")
        if nonprime:
            print(f"  nonprime input rows and largest core sizes: {nonprime}")
    if full_prime != total:
        raise ValueError("a pinned catalogue graph failed the full-order primality claim")
    print(f"Total full order prime: {full_prime}/{total}; minimum fraction {smallest_fraction}")


if __name__ == "__main__":
    main()
