"""Exact checks for the table and finite inequalities in MATCHED_CLIQUE_TRANSFER.md."""
from fractions import Fraction as R
from functools import cache
from itertools import combinations


def normalized_log_bounds(x):
    """Use 2 atanh((x-1)/(x+1)) with an upper bound on its positive tail."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    z2 = z * z
    terms = 17
    partial = 2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z2))
    return partial, partial + tail


@cache
def log_bounds(x):
    assert x > 0
    shift = 0
    while x < 1:
        x *= 2
        shift -= 1
    while x > 2:
        x /= 2
        shift += 1
    lo, hi = normalized_log_bounds(x)
    l2, u2 = normalized_log_bounds(R(2))
    return lo + min(shift * l2, shift * u2), hi + max(shift * l2, shift * u2)


def primitive(x):
    lo, hi = log_bounds(x)
    return x * (lo - 1), x * (hi - 1)


def integral(z, a, b):
    """Enclose the integral from a to b of log(z-v)."""
    first, last = primitive(z - a), primitive(z - b)
    return first[0] - last[1], first[1] - last[0]


def check_rates():
    theta, lam, host = R('.24994'), R('.8'), R('1.2472')
    m = theta / (1 - theta)
    cost = (1 + lam) * log_bounds(1 + lam)[1] - lam * log_bounds(lam)[0]
    assert cost < host and R('.5001') < 1 - 2 * theta
    assert R('.4999') * R('.5001') - theta > R('.00005')
    rows = [('0.005', '3.4780'), ('0.05', '3.4429'), ('0.10', '3.3728'),
            ('0.15', '3.2591'), ('0.19', '3.1271'), ('0.22', '2.9920'),
            ('0.25', '2.7810'), ('0.265', '2.6042')]
    for fraction, root in rows:
        u, lower = R(fraction), R(root)
        end = u / lam
        assert end < m
        knot = min(end, theta)
        integral_lower = 2 * (integral(2 * theta, R(0), knot)[0]
                              - integral(R(1), R(0), knot)[1])
        if end > theta:
            integral_lower += (integral(m, theta, end)[0]
                               - integral(R(1), theta, end)[1])
        assert host + lam * integral_lower > (1 - u) * log_bounds(lower)[1]
    return len(rows)


def check_harmonic_envelope():
    b = R('.24994')
    m = b / (1 - b)
    cases = 0
    for size in range(1, 25):
        for nx in range(size + 1):
            for ny in range(size + 1):
                x, y = R(nx, size), R(ny, size)
                if x * y <= b * (x + y):
                    continue
                for step in range(size):
                    v = R(step, size)
                    if v >= m:
                        break
                    bound = (2 * b - v) ** 2 if v <= b else (1 - v) * (m - v)
                    assert (x - v) * (y - v) >= bound
                    cases += 1
    return cases


def check_mixed_identity():
    # Use integer centering f=1_S-|S|/n, with common denominator n.
    cases = 0
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            rows = [0] * n
            for bit, (x, y) in enumerate(edges):
                if mask & (1 << bit):
                    rows[x] |= 1 << y
                    rows[y] |= 1 << x
            degrees = [r.bit_count() for r in rows]
            mixed = [[(a & ~b).bit_count() for b in rows] for a in rows]
            for subset in range(1 << n):
                f = [n * ((subset >> i) & 1) - subset.bit_count() for i in range(n)]
                lhs = sum((n + f[x]) * (n - f[y]) * mixed[x][y]
                          for x in range(n) for y in range(n))
                image = [sum(f[i] for i in range(n) if row & (1 << i)) for row in rows]
                rhs = sum((n*d + v) * (n*(n-d) + v) for d, v in zip(degrees, image))
                assert lhs == rhs
                cases += 1
    return cases


if __name__ == '__main__':
    print(f'{check_rates()} rationally certified scale bounds')
    print(f'{check_harmonic_envelope()} finite product inequalities')
    print(f'{check_mixed_identity()} finite graph and cut weight identities')
