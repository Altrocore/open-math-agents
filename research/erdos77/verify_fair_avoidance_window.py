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


def check_global_samplers():
    """Compare one approximate and one exact sampler at the same Ramsey order."""
    t, m = 128, 790_000_000_000_000_000_000
    supports, mono_probability, neighbors, weight, overlap = clique_parameters(t, m)
    p = mono_probability / 2
    mu = supports * p
    load = neighbors * mono_probability
    tv_bound = mu * overlap + 8 * mu * load + supports * weight**2 / (2 * (1 - weight))
    updates = supports * weight / (1 - weight)
    assert tv_bound < Fraction(206, 100_000) and updates < 6_910_000_000_000

    exterior_supports = Fraction(comb(m, t - 2) * (t - 2) * (t - 3), t * (t - 1))
    exterior_degree = comb(t, 2) * comb(m - 2, t - 4)
    assert 4 * p * exterior_degree < Fraction(8, 10**59)
    exterior_log_cost = 4 * p * exterior_supports / (1 - 4 * p)
    assert exterior_log_cost < Fraction(349, 10**27)
    log_trials_lower = 2 * mu - mu * overlap - exterior_log_cost
    assert log_trials_lower > Fraction("6907689859810.6324401053")
    print(f"Global resampling: TV <= {outward_decimal(tv_bound, 8, upper=True)}. "
          f"Exact partial rejection: log expected trials >= {outward_decimal(log_trials_lower, 10)}.")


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


def resampling_bounds(t, first_m, last_m):
    """Bound qualifying-host errors uniformly from first_m through last_m."""
    assert first_m <= last_m
    _, mono_probability, neighbors, weight, _ = clique_parameters(t, last_m)
    r = t - 1
    expected_violations = mono_probability * comb(last_m, r)
    rooted_sets = comb(first_m - 1, r - 1)
    # Adding positions outside the first fixed r-set decreases the intersection
    # size stochastically when the second rooted r-set is sampled uniformly.
    rooted_overlap = Fraction(sum(
        comb(r - 1, j - 1) * comb(first_m - r, r - j) * (1 << comb(j, 2))
        for j in range(1, r + 1)
    ), rooted_sets)
    one_support_load = (neighbors + 1) * weight
    assert 2 * one_support_load < 1
    rooted_square_sum = ((r * expected_violations) ** 2 * rooted_overlap
                         / (first_m * (1 - 2 * one_support_load)))
    bad_fraction = (4 * r) ** 2 * rooted_square_sum
    assert 0 <= bad_fraction < 1
    event_weight = Fraction(2, 1 << r)
    old_mean_bound = expected_violations / (1 - one_support_load)
    mean_updates = 2 * old_mean_bound / ((1 - event_weight) * (1 - bad_fraction))

    # Upper bound log E[S] via the lower conditional hazard at order m+1.
    _, _, new_neighbors, new_weight, new_overlap = clique_parameters(t, last_m + 1)
    correction = 1 - 2 * (new_neighbors + 1) * new_weight
    assert correction > 0
    assert new_overlap < correction
    log_mean_star_upper = -mono_probability * comb(first_m, r) * (1 - new_overlap / correction)
    conditional_tv = (log_mean_star_upper + bad_fraction / (1 - bad_fraction)
                      + (old_mean_bound + 4 * rooted_square_sum)
                      / ((1 - event_weight) * (1 - bad_fraction)))
    assert conditional_tv >= 0
    return bad_fraction, mean_updates, conditional_tv


def outward_decimal(value, places, upper=False):
    scale = 10 ** places
    scaled = value * scale
    units, remainder = divmod(scaled.numerator, scaled.denominator)
    units += int(upper and remainder != 0)
    return f"{units // scale}.{units % scale:0{places}d}"


if __name__ == "__main__":
    check_global_samplers()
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
    moment_error = star_second_moment_bound(128, cases[-1][1])
    max_bad_fraction = 10000 * moment_error
    assert max_bad_fraction <= Fraction(77162, 10 ** 10)
    print("Fraction of old 128-avoiders outside a 1 percent relative star error "
          f"is at most {outward_decimal(max_bad_fraction, 10, upper=True)}")
    first_m = cases[-1][1]
    last_m = first_m + 99
    bad_hosts, updates, conditional_tv = resampling_bounds(128, first_m, last_m)
    assert bad_hosts <= Fraction(3110, 10 ** 10) and updates <= Fraction(524201228, 10 ** 6)
    print(f"Star resampling: exceptional host fraction <= {outward_decimal(bad_hosts, 10, upper=True)}"
          f", mean updates on other hosts <= {outward_decimal(updates, 6, upper=True)}")
    # The moment error terms (load and conditional overlap) increase with order.
    assert star_second_moment_bound(128, last_m) < Fraction(1, 35001 ** 2)
    old_marginal_tv = Fraction(1, 70000)
    total_tv = 2 * bad_hosts + conditional_tv + old_marginal_tv
    assert total_tv < Fraction(1, 10000)
    print(f"Each of 100 steps has total variation error <= {outward_decimal(total_tv, 9, upper=True)}"
          f"; cumulative bound <= {outward_decimal(100 * total_tv, 7, upper=True)}")
