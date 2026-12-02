"""Replay priority certificates and the common-neighborhood quotient in small graphs."""

from collections import Counter
from itertools import combinations, product

from verify_polarity import labels, pairing, span


def replay_priority():
    edges = list(combinations(range(5), 2))
    triples = [sum(1 << edges.index(e) for e in combinations(vertices, 2))
               for vertices in combinations(range(5), 3)]
    all_edges = (1 << len(edges)) - 1
    outcomes = Counter()
    for red in range(all_edges + 1):
        original_blue = [t for t in triples if not t & red]
        for cut in range(1 << 4):  # Complementing every bit gives the same cut.
            crossing = sum(1 << i for i, (a, b) in enumerate(edges)
                           if (cut >> a ^ cut >> b) & 1)
            # Use one fixed edge-priority order on all graph and cut pairs.
            selected = {}
            for t in original_blue:
                candidates = t & crossing
                if candidates:
                    least = candidates & -candidates
                    selected.setdefault(least, []).append(t)
            final_red = red | sum(selected)
            if not any(t & final_red == 0 or t & final_red == t for t in triples):
                outcomes["avoiding"] += 1
            for t in triples:
                missing = t & ~red
                if missing and t & final_red == t:
                    greatest = 1 << (missing.bit_length() - 1)
                    for support in selected[greatest]:
                        assert support & t == greatest
                        assert greatest == ((support & crossing) & -(support & crossing))
                    outcomes["new red certificates"] += 1
    assert outcomes["avoiding"] and outcomes["new red certificates"]
    return dict(outcomes)


def check_neighborhoods(dim):
    population = labels(dim, 1)
    count = 0
    for (ax, bx), (ay, by) in product(population, repeat=2):
        if not pairing(ax, by):
            continue
        basis = []
        for v in range(1, 2**dim):
            if not pairing(v, by) and v not in span(basis):
                basis.append(v)
        coordinates = {0: 0}
        for i, v in enumerate(basis):
            coordinates.update({a ^ v: bits | (1 << i) for a, bits in coordinates.items()})

        def restrict(b):
            return sum(pairing(v, b) << i for i, v in enumerate(basis))

        d = coordinates[ay ^ ax]
        w = restrict(bx)
        base = labels(dim-1, 1)
        expected = [{(a, b) for a, b in base if not pairing(a, w)}, set(base),
                    {(a, b) for a, b in base if not pairing(d, b)}]
        groups = [[], [], []]
        for a, b in population:
            conditions = [not (pairing(a, bx) or pairing(a, by)),
                          not (pairing(ax, b) or pairing(a, by)),
                          not (pairing(ax, b) or pairing(ay, b))]
            qa = coordinates[a ^ (ax if pairing(a, by) else 0)]
            qb = restrict(b)
            for group, retain in zip(groups, conditions):
                if retain:
                    group.append((a, b, qa, qb))
        for i, group in enumerate(groups):
            histogram = Counter((qa, qb) for _, _, qa, qb in group)
            assert set(histogram) == expected[i] and len(set(histogram.values())) == 1
            for later in groups[i:]:
                for (a, _, qa, _), (_, b, _, qb) in product(group, later):
                    assert pairing(a, b) == pairing(qa, qb)
        count += 1
    return count


if __name__ == "__main__":
    print(f"Priority replay on all five-vertex graphs: {replay_priority()}")
    print(f"Three-interval quotient checked on {check_neighborhoods(3)} ordered blue root labels.")
