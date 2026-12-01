"""Check the cross-scale Ramsey extraction certificate against the pinned CD3 bank."""

import argparse
from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))
from verify import BANK_GZIP_SHA, ZBS_SHA, read_bank_inputs, read_pinned


@cache
def log_interval(value):
    """Enclose a rational logarithm by the odd-power series and its geometric tail."""
    u = (value-1)/(value+1)
    total = sum(2*u**j/j for j in range(1, 62, 2))
    tail = 2*abs(u)**63/(63*(1-u*u))
    scale = 10**15
    return (Q((scale*(total-tail)).__floor__(), scale),
            Q((scale*(total+tail)).__ceil__(), scale))


@cache
def shape(key, index):
    entry = bank[key][index]
    return tuple(tuple(map(Q, entry[field])) for field in ('xs', 'ys'))


def witness_knots(key, index, left, right, density):
    if key == 'source':
        src = bank['sources'][index]
        a, b = Q(src['A']), Q(src['B'])
        return [(x, (1-x)*a+b) for x in (left, right)]
    assert key in ('raw', 'closed', 'added')
    assert Q(bank[key][index]['p']) <= density
    rs, vs = shape(key, index)
    nodes = [left, *(1-1/r for r in rs if left < 1-1/r < right), right]
    values = []
    for x in nodes:
        if (1-x)*rs[0] >= 1:
            height = (1-x)*vs[0]
        elif (1-x)*rs[-1] <= 1:
            height = vs[-1]/rs[-1]
        else:
            r = 1/(1-x)
            j = bisect_right(rs, r)-1
            height = (1-x)*(vs[j]+(vs[j+1]-vs[j])*(r-rs[j])/(rs[j+1]-rs[j]))
        values.append((x, height))
    return values


def verify_schedule(scenario):
    left = area = integral = Q(0)
    height = Q(scenario['a'])
    factor, rate = scenario['factor'], Q(scenario['base'])
    assert factor >= 1 and rate > 0 and rate*rate > 2
    assert log_interval(rate)[1] < height
    threshold = Q(1, factor)
    log_base = log_interval(rate)[1]
    margin = Q(1, 10**10)
    count = 0
    for end, probability, key, index in scenario['rows']:
        right, q = Q(end), Q(probability)
        assert left < right <= 1 and 0 < q < 1 and index >= 0
        lower, upper = log_interval(1/q)
        for x, value in witness_knots(key, index, left, right, q):
            assert value+margin <= height-upper*(x-left), (key, index, float(x))
            count += 1
        width = right-left
        # The minimum of the quadratic on the required subinterval is at an
        # endpoint or at its stationary point. Use a minorant of every cost.
        if right >= threshold:
            lo = max(0, threshold-left)
            points = [lo, width]
            curvature = lower-2*log_base
            if curvature > 0:
                turn = (2*left*log_base-integral)/curvature
                if lo < turn < width:
                    points.append(turn)
            for t in points:
                assert area + integral*t + lower*t*t/2 > (left+t)**2*log_base
        area += width*integral+lower*width*width/2
        integral += width*lower
        height -= width*upper
        left = right
    assert left == 1
    print(f"factor {factor}, host exponent {scenario['a']}, extracted base {rate}, "
          f"{count} rational height tests", flush=True)


def verify_sampling_profiles(nested):
    """Check the two random-sample sandwiches against their exact source profiles."""
    host_rate = Q('1.2472')
    assert host_rate < Q(nested['diagonal']['exponent'])
    rows = [
        (196, '0.506249001', '1.243067056982', '0.005', '0.48'),
        (481, '0.500099001', '1.247176644896', '0.00003', '0.4997'),
    ]
    for index, density, at_one, fraction, lower in rows:
        profile = nested['profiles'][index]['profile']
        p, z, kappa, p_lower = map(Q, (density, at_one, fraction, lower))
        assert Q(profile['p']) == p
        assert Q(profile['xs'][-1]) == 1 and Q(profile['ys'][-1]) == z
        assert p_lower < Q(1, 2) - 3 * (p - Q(1, 2))
        assert kappa * log_interval(1 / p_lower)[1] < host_rate - z
    assert Q('1.413') ** 2 * Q('0.5003') < 1
    assert Q('1.415') ** 2 * Q('0.4997') > 1
    print("verified two sampling profiles, cell-size margins and clique thresholds", flush=True)


def verify_scalar_projection(bank, root, zbs):
    """Check the scalar lower envelope used by the oscillating comparison table."""
    z = Q(root['exponent'])
    assert all(Q(s['A'])+Q(s['B']) >= z for s in bank['sources'])
    assert all(Q(a)+Q(b) >= z for a, b in zbs['lines'])
    assert all(Q(a)+Q(b) >= z for a, b in zip(zbs['A'], zbs['B'], strict=True))
    shapes = (zbs['raw'] + zbs['closed'] + bank['raw'] + bank['closed'] +
              [a['profile'] for a in root['auxiliary_profiles']])
    count = 0
    for profile in shapes:
        if Q(profile['p']) > Q(1, 2):
            continue
        count += 1
        rs, vs = (list(map(Q, profile[key])) for key in ('xs', 'ys'))
        assert all(y >= z*min(1, r) for r, y in zip(rs, vs, strict=True))
        if rs[0] < 1 < rs[-1]:
            j = bisect_right(rs, 1)-1
            at_one = vs[j]+(1-rs[j])*(vs[j+1]-vs[j])/(rs[j+1]-rs[j])
            assert at_one >= z
    # The additional constant direct root and its max(z,r*z) complementary
    # closure attain z at ratio 1, as checked by the upstream program.
    print(f"scalar projection verified for {count} eligible input profiles and both roots",
          flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checker', choices=['A', 'B'])
    parser.add_argument('repository', type=Path)
    parser.add_argument('zbs', type=Path)
    parser.add_argument('--original', action='store_true',
                        help='replay the earlier nested diagonal root')
    parser.add_argument('--write-delta', type=Path, help='save or compare the native checker input')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('run without -O so certificate assertions are checked')
    root = json.loads((HERE/'certificate.json').read_text())
    nested = json.loads((HERE/'nested.json').read_text())
    verify_sampling_profiles(nested)
    extra = nested['profiles']
    diagonal = nested['diagonal']
    if not args.original:
        refined = json.loads((HERE/'refined.json').read_text())
        diagonal = refined['diagonal']
        assert Q(diagonal['exponent']) < Q(nested['diagonal']['exponent'])
        extra = [*extra, *refined['profiles_append']]
    root.update(diagonal)
    root['auxiliary_profiles'].extend(extra)
    root['additional_controls'].extend(nested['controls'])
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)/'combined.json'
        path.write_text(json.dumps(root))
        command = [sys.executable, '-I', str(HERE/'verify.py'), args.checker,
                   str(args.repository), str(args.zbs), str(path)]
        if args.write_delta is not None:
            command.extend(['--write-delta', str(args.write_delta)])
        subprocess.run(command, check=True)
    bank = read_bank_inputs(args.repository/'certs/certCD3-full.json.gz', BANK_GZIP_SHA, root)
    bank['sources'].extend(root['additional_sources'])
    bank['added'] = [profile['profile'] for profile in extra]
    verify_scalar_projection(bank, root, read_pinned(args.zbs, ZBS_SHA))
    for scenario in nested['scenarios']:
        assert Q(scenario['a']) < Q(root['exponent'])
        verify_schedule(scenario)
