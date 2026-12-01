"""Check the entropy parameters for the Ramsey star decision-tree lower bound."""


def check_exponents(host_hundredths, alpha, beta, sigma, leaf_hundredths):
    # All three time/deficiency parameters are given in units of 1/10,000.
    scale = 10_000
    assert 0 < 2 * sigma < min(alpha, beta - alpha)
    assert alpha < beta < 2 * scale and beta % 2 == 0
    # 2^[alpha * (1-H(sigma/alpha))] > host base, raised to scale.
    row_bound_numerator = 2**alpha * sigma**sigma * (alpha - sigma)**(alpha - sigma)
    assert 100**scale * row_bound_numerator > host_hundredths**scale * alpha**alpha
    # 2^[beta + (2h+sigma)H(h/(2h+sigma))] > leaf base.
    half_remaining = scale - beta // 2
    other_remaining = half_remaining + sigma
    total = half_remaining + other_remaining
    leaf_bound_numerator = 2**beta * total**total
    denominator = half_remaining**half_remaining * other_remaining**other_remaining
    assert 100**scale * leaf_bound_numerator > leaf_hundredths**scale * denominator


if __name__ == "__main__":
    check_exponents(381, 19_780, 19_880, 47, 401)
    check_exponents(349, 19_320, 19_640, 150, 403)
    check_exponents(145, 13_000, 16_700, 1830, 439)
    check_exponents(142, 12_800, 16_700, 1890, 440)
    assert 439 * 1000**4 > 100 * 1447**4
    assert 440**200 > 100**200 * 2**427
    print("Star query trees: host bases 3.81, 3.49, 1.45, 1.42 "
          "force leaf bases 4.01, 4.03, 4.39, 4.40.")
