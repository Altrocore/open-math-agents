"""Replay fractional top-clique factors in five McKay Ramsey catalogues.

The certificate embeds the original graph6 bytes so the default replay is
offline. Pass --check-upstream to also compare each original download.
Catalogue completeness and extremal orders are attributed to McKay's index,
https://users.cecs.anu.edu.au/~bdm/data/ramsey.html.
"""

import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen


DIRECTORY = "https://users.cecs.anu.edu.au/~bdm/data/"
CERTIFICATE = Path(__file__).with_name("certificates") / "uniform_clique_catalogue.json"

# Filename, SHA-256 of the original bytes, red/blue forbidden sizes,
# number of vertices, number of catalogue entries.
CATALOGUES = (
    ("r34_8.g6", "3068e421da9548f92c0c16196d8dc8f032eb83401716b01d96de8025a9614798", 3, 4, 8, 3),
    ("r35_13.g6", "eb4d3f787f07ed14c0a82a83bee170ed096c24b6a7e971fded185ca1a760798f", 3, 5, 13, 1),
    ("r36_17.g6", "3286c5366ddc70f349c3f7e798d7acbc79dc026c7abe0c8f406cad41ca990361", 3, 6, 17, 7),
    ("r37_22.g6", "228d886ee01b3003d90c768af57804954f7adccbca901a3eeb3c69ccc020e8c5", 3, 7, 22, 191),
    ("r39_35.g6", "7f8d273023c1c2b5026627b3e69f7429b3e2995b9f54f9f6409141726adb1c50", 3, 9, 35, 1),
)


def decode_graph6(line, n):
    """Decode the one-byte order format used by these catalogues."""
    line = line.removeprefix(b">>graph6<<")
    edge_count = n * (n - 1) // 2
    if (len(line) != 1 + (edge_count + 5) // 6 or line[0] != 63 + n
            or any(not 63 <= byte <= 126 for byte in line)):
        raise ValueError("invalid graph6 line")
    adjacency = [0] * n
    position = 0
    for v in range(n):
        for u in range(v):
            if ((line[1 + position // 6] - 63) >> (5 - position % 6)) & 1:
                adjacency[u] |= 1 << v
                adjacency[v] |= 1 << u
            position += 1
    return adjacency


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def clique_masks(adjacency, size, available):
    if size == 0:
        yield 0
        return
    while available.bit_count() >= size:
        bit = available & -available
        available ^= bit
        for subclique in clique_masks(adjacency, size - 1, available & adjacency[bit.bit_length() - 1]):
            yield bit | subclique


def check_factor(adjacency, size, proof):
    """Check coverage 1 at each vertex using integer numerators.

    Null denotes equal weighting of all cliques of this size. Otherwise the
    record is [common denominator, [[clique bit mask, positive numerator], ...]].
    """
    n = len(adjacency)
    full = (1 << n) - 1
    if next(clique_masks(adjacency, size + 1, full), None) is not None:
        raise ValueError("forbidden clique present")
    coverage = [0] * n
    if proof is None:
        for clique in clique_masks(adjacency, size, full):
            for v in vertices(clique):
                coverage[v] += 1
        denominator = coverage[0]
    else:
        denominator, terms = proof
        seen = set()
        for clique, weight in terms:
            if (type(clique) is not int or not 0 < clique <= full or clique.bit_count() != size
                    or type(weight) is not int or weight <= 0 or clique in seen):
                raise ValueError("invalid weighted support")
            seen.add(clique)
            for v in vertices(clique):
                if (clique ^ (1 << v)) & ~adjacency[v]:
                    raise ValueError("weighted support is not a clique")
                coverage[v] += weight
    if type(denominator) is not int or denominator <= 0 or any(c != denominator for c in coverage):
        raise ValueError("vertex coverage is not uniformly one")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-upstream", action="store_true", help="also fetch the original graph6 files")
    args = parser.parse_args()
    data = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    if set(data) != {row[0] for row in CATALOGUES}:
        raise ValueError("unexpected catalogue names")
    for name, digest, r, s, n, count in CATALOGUES:
        entry = data[name]
        raw = entry["graph6"].encode("ascii")
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"{name}: graph6 SHA-256 mismatch")
        if args.check_upstream:
            with urlopen(DIRECTORY + name, timeout=30) as response:
                if response.read() != raw:
                    raise ValueError(f"{name}: upstream download differs")
        lines, factors = raw.splitlines(), entry["factors"]
        if len(lines) != count or len(set(lines)) != count or len(factors) != count:
            raise ValueError(f"{name}: catalogue or factor count differs")
        full = (1 << n) - 1
        for index, (line, pair) in enumerate(zip(lines, factors), start=1):
            try:
                red = decode_graph6(line, n)
                blue = [full ^ adjacency ^ (1 << v) for v, adjacency in enumerate(red)]
                red_factor, blue_factor = pair
                check_factor(red, r - 1, red_factor)
                check_factor(blue, s - 1, blue_factor)
            except ValueError as error:
                raise ValueError(f"{name} row {index}: {error}") from error
        print(f"{name}: SHA-256 and both clique factors verified for {count} graphs")


if __name__ == "__main__":
    main()
