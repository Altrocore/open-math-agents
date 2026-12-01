#!/usr/bin/env python3
"""Classify cyclic (5,5;34) colorings and test odd-order circulants.

Each layer is indexed by Z/17. A cross edge from second-layer u to
seed-layer v is red iff v-u is in the cross mask. The second-layer red
edges are specified by eight undirected displacement bits. The verifier
also checks the addition of two fixed vertices and signings at orders 41 and 43.

For completeness at order 36, a single 17-cycle leaves too many fixed
vertices. Each of the two constant-color signature classes on that cycle
has at most four fixed vertices since the cycle has a triangle in each
color by R(3,5) <= 17. With two cycles the 34 orbit vertices have a K4 in
each color by R(4,5) <= 34, so both fixed vertices must be mixed. They
cannot have the same mixed signature, by the triangles on the cycles.
Opposite mixed signatures require each layer to avoid both colors of K4.
"""

import argparse
from collections import Counter
from itertools import combinations, product


P = 17
FULL = (1 << P) - 1
INNER = (1 << (P // 2)) - 1
SQUARES = {x * x % P for x in range(1, P)}
PALEY_MASK = sum(1 << (d - 1) for d in range(1, P // 2 + 1) if d in SQUARES)


def vertices(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length() - 1


def shift(mask, offset):
    return ((mask << offset) | (mask >> (P - offset))) & FULL


def difference_bit(a, b, order=P):
    delta = (b - a) % order
    return 1 << (min(delta, order - delta) - 1)


def shape(points, order=P):
    result = 0
    for a, b in combinations(points, 2):
        result |= difference_bit(a, b, order)
    return result


def circulant(inner, order=P):
    return [
        sum(1 << v for v in range(order) if v != u and inner & difference_bit(u, v, order))
        for u in range(order)
    ]


def complement(adjacency):
    full = (1 << len(adjacency)) - 1
    return [full ^ neighbors ^ (1 << v) for v, neighbors in enumerate(adjacency)]


def clique(adjacency, pool, size):
    if size == 0:
        return True
    while pool.bit_count() >= size:
        bit = pool & -pool
        pool ^= bit
        if clique(adjacency, pool & adjacency[bit.bit_length() - 1], size - 1):
            return True
    return False


def seed_tests(adjacency):
    """For each vertex mask, record existence of an edge and a triangle."""
    edge, triangle = bytearray(FULL + 1), bytearray(FULL + 1)
    for mask in range(1, FULL + 1):
        bit = mask & -mask
        rest = mask ^ bit
        neighbors = adjacency[bit.bit_length() - 1] & rest
        edge[mask] = edge[rest] or bool(neighbors)
        triangle[mask] = triangle[rest] or edge[neighbors]
    return edge, triangle


def scale_row(mask, multiplier):
    return sum(1 << (multiplier * bit % P) for bit in vertices(mask))


def transform_inner(inner, multiplier):
    scaled = sum(difference_bit(0, multiplier * (bit + 1)) for bit in vertices(inner))
    return scaled if multiplier in SQUARES else INNER ^ scaled


def orbit_and_stabilizer(cross):
    """Relabel seed v -> av and second layer u -> au-b.

    For nonsquare a, also swap colors to restore the seed convention.
    """
    orbit, stabilizer = set(), set()
    for multiplier in range(1, P):
        scaled = scale_row(cross, multiplier)
        if multiplier not in SQUARES:
            scaled ^= FULL
        for offset in range(P):
            image = shift(scaled, offset)
            orbit.add(image)
            if image == cross:
                stabilizer.add(multiplier)
    return orbit, stabilizer


def completions(cross, tests, inner_graphs, inner_valid, triangles):
    forbidden_triangles = [[], []]
    forced = [0, 0]
    for color, row in enumerate((cross, FULL ^ cross)):
        edge, triangle = tests[color]
        shifts = [shift(row, u) for u in range(P)]
        for d in range(1, P // 2 + 1):
            if triangle[row & shifts[d]]:
                forced[1 - color] |= 1 << (d - 1)
        # A matching seed edge plus a matching inner triangle would be K5.
        for a, b, displacements in triangles:
            if edge[row & shifts[a] & shifts[b]]:
                forbidden_triangles[color].append(displacements)
    require_red, require_blue = forced
    if require_red & require_blue:
        return None, []

    allowed = []
    valid = []
    for red in range(INNER + 1):
        blue = INNER ^ red
        if (red & require_red) != require_red or (blue & require_blue) != require_blue:
            continue
        allowed.append(red)
        if not inner_valid[red]:
            continue
        if any(red & required == required for required in forbidden_triangles[0]):
            continue
        if any(blue & required == required for required in forbidden_triangles[1]):
            continue
        red_graph, blue_graph = inner_graphs[red], inner_graphs[blue]
        # For seed vertex zero the second-layer neighbor sets are -C and -C^c.
        # Inversion preserves an undirected circulant, so test C and C^c.
        if clique(red_graph, cross, 4) or clique(blue_graph, FULL ^ cross, 4):
            continue
        valid.append(red)
    return allowed, valid


def join_layers(seed, cross, extension):
    combined = list(seed) + [row << P for row in extension]
    for u in range(P):
        for v in vertices(shift(cross, u)):
            combined[u + P] |= 1 << v
            combined[v] |= 1 << (u + P)
    return combined


def avoids_five(combined):
    full = (1 << len(combined)) - 1
    return not clique(combined, full, 5) and not clique(complement(combined), full, 5)


def full_avoider(seed, cross, extension):
    return avoids_five(join_layers(seed, cross, extension))


def add_two_fixed_vertices(adjacency, mutual_red=True):
    """Use opposite mixed signatures and choose the new vertices' mutual color."""
    x, y = 2 * P, 2 * P + 1
    old_rows = [row | (1 << (x if v < P else y)) for v, row in enumerate(adjacency)]
    return old_rows + [FULL | (int(mutual_red) << y), (FULL << P) | (int(mutual_red) << x)]


def has_layer_rotation(adjacency):
    rotation = [(v + 1) % P for v in range(P)]
    rotation += [P + (v + 1) % P for v in range(P)]
    rotation += list(range(2 * P, len(adjacency)))
    return all(sum(1 << rotation[u] for u in vertices(row)) == adjacency[rotation[v]]
               for v, row in enumerate(adjacency))


def classify_fixed_vertex_hosts(seed, inner_graphs, row_completions, allow_complement):
    """Classify via the normalizer of the common rotation.

    A Sylow 17-subgroup cannot be larger: an order-289 subgroup containing
    the rotation would centralize it and act by independent rotations on
    its two cycles. The resulting uniform cross color is impossible.
    Sylow conjugacy then allows every isomorphism to normalize the rotation.
    The normalizer uses a common multiplier, separate translations and a
    possible cycle swap. A common translation is already an automorphism.
    """
    remaining = {(cross, inner, mutual_red) for cross, inner in row_completions.items()
                 for mutual_red in (False, True)}
    representatives = []

    def build(cross, inner, mutual_red):
        return add_two_fixed_vertices(join_layers(seed, cross, inner_graphs[inner]), mutual_red)

    while remaining:
        cross, inner, mutual_red = representative = min(remaining)
        representatives.append(representative)
        original = build(*representative)
        source = (original, complement(original))
        if not avoids_five(original) or not has_layer_rotation(original):
            raise ValueError("invalid 36-vertex representative")
        images = set()
        for swap, multiplier in product((False, True), range(1, P)):
            # A nonsquare multiplier reverses the Paley convention. Swapping
            # the layers also reverses it when the second layer is non-Paley.
            flip = (multiplier not in SQUARES) ^ (swap and inner != PALEY_MASK)
            if flip and not allow_complement:
                continue
            scaled = scale_row(cross, -multiplier if swap else multiplier)
            if flip:
                scaled ^= FULL
            for offset in range(P):
                image = (shift(scaled, offset), inner, mutual_red ^ flip)
                if image not in remaining:
                    raise ValueError("the normalizer did not preserve the remaining hosts")
                # Explicitly verify the relabeling, including the fixed vertices.
                translate_second = offset if swap else -offset
                permutation = [P * swap + (multiplier * v) % P for v in range(P)]
                permutation += [P * (not swap) + (multiplier * v + translate_second) % P
                                for v in range(P)]
                permutation += [2 * P + (swap ^ flip), 2 * P + (not (swap ^ flip))]
                target = build(*image)
                for v, row in enumerate(source[flip]):
                    if sum(1 << permutation[u] for u in vertices(row)) != target[permutation[v]]:
                        raise ValueError("incorrect normalizer relabeling")
                images.add(image)
        remaining.difference_update(images)
    return representatives


def cyclic_k5_counts(order):
    """Mark 5-set supports and their supersets in the signing cube.

    Translation brings any candidate clique to a 5-set containing zero.
    Each upward-closure step adds one displacement to every marked signing
    lacking it. After all steps the marked signings contain a red K5.
    """
    dimension = order // 2
    signings = 1 << dimension
    byte_count = signings // 8
    supports = {shape((0, *points), order) for points in combinations(range(1, order), 4)}
    marks = bytearray(byte_count)
    for support in supports:
        marks[support // 8] |= 1 << (support % 8)
    upward = int.from_bytes(marks, "little")
    for bit in range(dimension):
        jump = 1 << bit
        if bit < 3:
            zero_bytes = bytes([(0x55, 0x33, 0x0F)[bit]]) * byte_count
        else:
            run = jump // 8
            zero_bytes = (b"\xff" * run + b"\0" * run) * (byte_count // (2 * run))
        zero_positions = int.from_bytes(zero_bytes, "little")
        upward |= (upward & zero_positions) << jump

    # Reversing the entire bitset maps signing s to its bitwise complement.
    reverse_bytes = bytes(int(f"{byte:08b}"[::-1], 2) for byte in range(256))
    blue = int.from_bytes(upward.to_bytes(byte_count, "little")[::-1].translate(reverse_bytes),
                          "little")
    return len(supports), upward.bit_count(), signings - (upward | blue).bit_count(), upward | blue


def check_odd_orders():
    supports_41, red_41, valid_41, bad_41 = cyclic_k5_counts(41)
    witness_41 = 51054
    if (bad_41 >> witness_41) & 1 or not avoids_five(circulant(witness_41, 41)):
        raise ValueError("the order-41 positive control failed")

    residues = {x * x % 41 for x in range(1, 41)}
    paley = sum(1 << (d - 1) for d in range(1, 21) if d in residues)
    paley_clique = (0, 1, 2, 10, 33)
    support = shape(paley_clique, 41)
    if paley & support != support or not (bad_41 >> paley) & 1:
        raise ValueError("the Paley-41 clique check failed")

    supports_43, red_43, valid_43, _ = cyclic_k5_counts(43)
    if (supports_41, red_41, valid_41) != (8434, 782606, 20):
        raise ValueError("unexpected order-41 counts")
    if (supports_43, red_43, valid_43) != (10437, 1616836, 0):
        raise ValueError("unexpected order-43 counts")
    print(f"Order 41: {supports_41} supports, {red_41} red-K5 signings, {valid_41} valid")
    print(f"Order 43: {supports_43} supports, {red_43} red-K5 signings, {valid_43} valid")
    print(f"Order-41 positive control, red displacements: {[bit + 1 for bit in vertices(witness_41)]}")
    print(f"Paley-41 contains the red K5 {paley_clique}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-direct", action="store_true",
                        help="also search for K5 directly in each forced-compatible representative")
    args = parser.parse_args()
    seed = circulant(PALEY_MASK)
    seed_blue = complement(seed)
    if clique(seed, FULL, 4) or clique(seed_blue, FULL, 4):
        raise ValueError("the planted graph must avoid both colors of K4")
    tests = (seed_tests(seed), seed_tests(seed_blue))
    inner_graphs = [circulant(bits) for bits in range(INNER + 1)]
    both_k4_free = {
        red for red in range(INNER + 1)
        if not clique(inner_graphs[red], FULL, 4) and not clique(inner_graphs[INNER ^ red], FULL, 4)
    }
    if both_k4_free != {PALEY_MASK, INNER ^ PALEY_MASK}:
        raise ValueError("unexpected K4-avoiding circulant on 17 vertices")
    inner_valid = [
        not clique(inner_graphs[red], FULL, 5)
        and not clique(inner_graphs[INNER ^ red], FULL, 5)
        for red in range(INNER + 1)
    ]
    triangles = [(a, b, shape((0, a, b))) for a, b in combinations(range(1, P), 2)]

    seen = set()
    histogram = Counter()
    inner_counts = Counter()
    cross_orbits = forced_rows = forced_pairs = pair_orbits = 0
    direct_count = 0
    representatives = []
    row_completions = {}
    for cross in range(FULL + 1):
        if cross in seen:
            continue
        orbit, stabilizer = orbit_and_stabilizer(cross)
        seen.update(orbit)
        cross_orbits += 1
        allowed, valid = completions(cross, tests, inner_graphs, inner_valid, triangles)
        if allowed is not None:
            forced_rows += len(orbit)
            forced_pairs += len(orbit) * len(allowed)
            if args.check_direct:
                direct_count += len(allowed)
                direct = [red for red in allowed if full_avoider(seed, cross, inner_graphs[red])]
                if direct != valid:
                    raise ValueError("the split test disagrees with direct search")
        histogram[len(valid)] += len(orbit)
        todo = set(valid)
        while todo:
            red = min(todo)
            images = {transform_inner(red, multiplier) for multiplier in stabilizer}
            if not images <= todo:
                raise ValueError("the row stabilizer did not preserve the completion set")
            todo.difference_update(images)
            if red not in {PALEY_MASK, INNER ^ PALEY_MASK}:
                raise ValueError("unexpected second-layer coloring")
            if not full_avoider(seed, cross, inner_graphs[red]):
                raise ValueError("a reported witness contains a monochromatic K5")
            extended = add_two_fixed_vertices(join_layers(seed, cross, inner_graphs[red]))
            if not avoids_five(extended) or not has_layer_rotation(extended):
                raise ValueError("a reported witness failed the 36-vertex extension")
            # Both Paley displacement masks are fixed by the normalized action.
            inner_counts[red == PALEY_MASK] += len(orbit) * len(images)
            row_completions.update(dict.fromkeys(orbit, red))
            pair_orbits += 1
            representatives.append((cross, red))

    if (cross_orbits, forced_rows, forced_pairs, pair_orbits) != (520, 64296, 284718, 7):
        raise ValueError("unexpected orbit or forced-pair counts")
    if histogram != {0: 129406, 1: 1666} or inner_counts != {False: 1632, True: 34}:
        raise ValueError("unexpected completion counts")
    if len(row_completions) != 1666:
        raise ValueError("unexpected number of extended rows before classification")
    print(f"Cross rows: {FULL + 1}; affine orbits: {cross_orbits}")
    print(f"Rows consistent with the forced pairs: {forced_rows}")
    print(f"Row/inner pairs consistent with the forced pairs: {forced_pairs}")
    print(f"Number of rows by number of valid completions: {sorted(histogram.items())}")
    print(f"Valid row/inner pairs: {sum(count * rows for count, rows in histogram.items())}")
    print(f"Affine orbits of valid pairs: {pair_orbits}")
    print(f"Inner Paley: {inner_counts[True]}; inner complement: {inner_counts[False]}")
    if args.check_direct:
        print(f"Forced-compatible representatives checked directly: {direct_count}")
    for cross, red in representatives:
        print(f"Witness red cross offsets: {list(vertices(cross))}")
        print(f"Witness red inner displacements: {[bit + 1 for bit in vertices(red)]}")
    print("All seven representatives extend to 36 vertices using opposite mixed signatures.")
    color_classes = classify_fixed_vertex_hosts(seed, inner_graphs, row_completions, False)
    complement_classes = classify_fixed_vertex_hosts(seed, inner_graphs, row_completions, True)
    if (len(color_classes), len(complement_classes)) != (16, 8):
        raise ValueError("unexpected order-36 isomorphism counts")
    print(f"Order 36: {len(color_classes)} color-preserving classes;")
    print(f"{len(complement_classes)} classes identifying color complements.")
    for cross, inner, mutual_red in complement_classes:
        print(f"Order-36 witness ({'Paley' if inner == PALEY_MASK else 'complement'}, "
              f"mutual edge {'red' if mutual_red else 'blue'}): {list(vertices(cross))}")
    check_odd_orders()


if __name__ == "__main__":
    main()
