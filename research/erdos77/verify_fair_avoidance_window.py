"""Bound -log P(no monochromatic K_t)/m using exact integer arithmetic."""

from fractions import Fraction
from math import comb


def avoidance_bounds(t, m):
    """Use one-color Janson and Harris below, and the local lemma above."""
    supports = comb(m, t)
    pair_count = comb(t, 2)
    color_denominator = 1 << pair_count
    # Supports sharing an edge with a given support, excluding itself.
    neighbors = supports - comb(m - t, t) - t * comb(m - t, t - 1) - 1
    mono_probability = Fraction(2, color_denominator)
    load = neighbors * mono_probability
    if not 0 <= load <= Fraction(1, 4):
        raise ValueError("The chosen local-lemma weight needs load at most 1/4")
    weight = mono_probability * (1 + 4 * load)
    assert weight < 1 and weight * (1 - neighbors * weight) >= mono_probability

    # Conditional on a red t-clique, expected other red cliques sharing an edge.
    overlap_numerator = sum(
        comb(t, shared) * comb(m - t, t - shared) * (1 << comb(shared, 2))
        for shared in range(2, t)
    )
    relative_overlap = Fraction(overlap_numerator, color_denominator)
    mean_per_vertex = Fraction(supports, color_denominator * m)
    lower = mean_per_vertex * (2 - relative_overlap)
    upper = Fraction(supports, m) * weight / (1 - weight)
    return lower, upper


def outward_decimal(value, places, upper=False):
    scale = 10 ** places
    scaled = value * scale
    units, remainder = divmod(scaled.numerator, scaled.denominator)
    units += int(upper and remainder != 0)
    return f"{units // scale}.{units % scale:0{places}d}"


if __name__ == "__main__":
    # Integers near the center x=0. The bounds use the displayed orders exactly.
    cases = [
        (64, 111475055301, "1.964741545", "1.966009138"),
        (128, 919452032291764814586, "2.047660408", "2.047660409"),
    ]
    for t, m, expected_low, expected_high in cases:
        lower, upper = avoidance_bounds(t, m)
        assert 0 < lower <= upper
        low = outward_decimal(lower, 9)
        high = outward_decimal(upper, 9, upper=True)
        assert (low, high) == (expected_low, expected_high)
        print(f"t={t} m={m}  [{low}, {high}]")
