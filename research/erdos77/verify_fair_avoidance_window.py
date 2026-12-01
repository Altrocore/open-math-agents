"""Bound -log P(no monochromatic K_t)/m using exact integer arithmetic."""

from fractions import Fraction
from math import comb


def clique_parameters(t, m):
    """Exact clique probabilities, overlap sums, and local-lemma weight."""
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
    return supports, mono_probability, neighbors, weight, relative_overlap


def avoidance_bounds(t, m):
    """Use one-color Janson and Harris below, and the local lemma above."""
    supports, mono_probability, _, weight, relative_overlap = clique_parameters(t, m)
    lower = Fraction(supports, m) * mono_probability * (1 - relative_overlap / 2)
    upper = Fraction(supports, m) * weight / (1 - weight)
    return lower, upper


def star_second_moment_bound(t, m):
    """Bound E[(S exp(lambda) - 1)^2] for the uniform old avoiding graph."""
    _, mono_probability, neighbors, weight, overlap = clique_parameters(t, m + 2)
    joint_factor_denominator = 1 - 2 * (neighbors + 1) * weight
    assert joint_factor_denominator > 0
    hazard_lower = mono_probability * (1 - overlap / joint_factor_denominator)
    added_supports = comb(m, t - 1)
    upper_error = 2 * added_supports * (mono_probability - hazard_lower)
    lower_error = added_supports * (weight / (1 - weight) - mono_probability)
    assert 0 <= upper_error < 1 and lower_error >= 0
    return upper_error / (1 - upper_error) + 2 * lower_error


def resampling_bounds(t, m):
    """Bound the exceptional old-host fraction and mean updates on good hosts."""
    _, mono_probability, neighbors, weight, _ = clique_parameters(t, m)
    r = t - 1
    expected_violations = mono_probability * comb(m, r)
    rooted_sets = comb(m - 1, r - 1)
    rooted_overlap = Fraction(sum(
        comb(r - 1, j - 1) * comb(m - r, r - j) * (1 << comb(j, 2))
        for j in range(1, r + 1)
    ), rooted_sets)
    one_support_load = (neighbors + 1) * weight
    assert 2 * one_support_load < 1
    mean_rooted_weight = r * expected_violations / m
    bad_fraction = ((4 * r) ** 2 * m * mean_rooted_weight ** 2
                    * rooted_overlap / (1 - 2 * one_support_load))
    assert 0 <= bad_fraction < 1
    event_weight = Fraction(2, 1 << r)
    mean_updates = (2 * expected_violations
                    / ((1 - event_weight) * (1 - one_support_load) * (1 - bad_fraction)))
    return bad_fraction, mean_updates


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
    max_bad_fraction = 10000 * star_second_moment_bound(128, cases[-1][1])
    assert max_bad_fraction <= Fraction(77162, 10 ** 10)
    print("Fraction of old 128-avoiders outside a 1 percent relative star error "
          f"is at most {outward_decimal(max_bad_fraction, 10, upper=True)}")
    bad_hosts, updates = resampling_bounds(128, cases[-1][1])
    assert bad_hosts <= Fraction(3110, 10 ** 10) and updates <= Fraction(524201228, 10 ** 6)
    print(f"Star resampling: exceptional host fraction <= {outward_decimal(bad_hosts, 10, upper=True)}"
          f", mean updates on other hosts <= {outward_decimal(updates, 6, upper=True)}")
