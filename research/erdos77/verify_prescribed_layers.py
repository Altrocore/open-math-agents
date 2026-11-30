#!/usr/bin/env python3
"""Exhaust small weighted outer-layer instances of the prescribed-count construction."""

from itertools import combinations, product
from math import prod


TRANSITIONS = {"E": (0, 0), "L": (1, 1), "X": (0, 1)}


def red_between(first, second, reach):
    left_layer, left_block = first
    right_layer, right_block = second
    gap = right_layer - left_layer
    end = TRANSITIONS[left_block][1]
    start = TRANSITIONS[right_block][0]
    if gap == 1:
        return end == start
    return gap > reach or end <= start


def check_instance(base_cap, switch_cap, layers, base):
    reach = (switch_cap + base_cap - 1) // base_cap
    target = (layers - 1) * base_cap + switch_cap
    caps = {"E": base_cap, "L": base_cap, "X": switch_cap}
    full_patterns = set()

    for pattern in product((None, *TRANSITIONS), repeat=layers):
        occupied = tuple((i, block) for i, block in enumerate(pattern) if block is not None)
        cap = sum(caps[block] for _, block in occupied)
        if cap < target:
            continue
        if all(red_between(first, second, reach) for first, second in combinations(occupied, 2)):
            if cap > target:
                raise ValueError(f"cap exceeded by {pattern}: {cap} > {target}")
            full_patterns.add(pattern)

    expected_patterns = {
        ("E",) * i + ("X",) + ("L",) * (layers - 1 - i) for i in range(layers)
    }
    if full_patterns != expected_patterns:
        raise ValueError(f"unexpected tight patterns: {full_patterns ^ expected_patterns}")

    for left, right in combinations(range(layers), 2):
        for block in ("E", "L"):
            if not red_between((left, block), (right, block), reach):
                raise ValueError(f"blue pair of {block} blocks")
        if right - left > reach and not red_between((left, "X"), (right, "X"), reach):
            raise ValueError("blue pair of switches outside the allowed diameter")

    for count, digits in enumerate(product(range(base), repeat=layers)):
        total = 0
        for pattern in full_patterns:
            weights = {"E": 1, "L": base}
            total += prod(digit if block == "X" else weights[block]
                          for block, digit in zip(pattern, digits))
        if total != count:
            raise ValueError(f"digits {digits} yielded {total} instead of {count}")


def main():
    cases = ((2, 3, 7, 2), (2, 4, 7, 3), (2, 5, 8, 2), (3, 11, 8, 3))
    for case in cases:
        check_instance(*case)
    print(f"Verified red caps, blue block restrictions, and all digit counts in {len(cases)} cases.")


if __name__ == "__main__":
    main()
