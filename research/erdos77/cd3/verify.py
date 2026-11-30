#!/usr/bin/env python3
"""Replay the appended Ramsey profiles, source covers and control with the
pinned upstream checker A (rational intervals) or B (Arb intervals).

See README.md in this directory for the pinned inputs and one-core replay.
The default reads the original bank one object at a time. Pass --write-bank
to export the entire enlarged bank for the original full-bank drivers.
"""
import argparse
import gzip
import hashlib
import io
import json
from fractions import Fraction as Q
from functools import cache
from math import floor
from pathlib import Path
import subprocess
import sys


REVISION = '1ea3344a24d995520927784329e0706eb1514bf9'
BANK_GZIP_SHA = '0b99798bb1093a38db80cb67abacde6bede10e84935c392ea57267e9657ef1fe'
BANK_JSON_SHA = '32bcafd3fccbf094c83cc942669b3b843f09a3b10f87a6bd6a465d112bb07af8'
ZBS_SHA = '2946c6561f562ea01a5f9b60ac0812c689af71985c60378e11c89e8cdc003bf0'
CODE_DIR = 'research/tier2/ramsey-zbs/code'
WITNESS_DENOMINATOR = 10**40


def read_pinned(path, expected):
    with path.open('rb') as f:
        assert hashlib.file_digest(f, 'sha256').hexdigest() == expected, f'unexpected hash for {path}'
        f.seek(0)
        if path.suffix == '.gz':
            with gzip.open(f, 'rb') as inflated:
                return json.load(inflated)
        return json.load(f)


def read_bank_inputs(path, expected, candidate):
    """Keep every stock shape while retaining full evidence only for used objects."""
    routes = [candidate, *candidate.get('auxiliary_profiles', [])]
    keep = {
        'raw': {r['inherited_root'] for r in routes if 'inherited_root' in r},
        'closed': set(),
        'controls': {r['root_control'] for r in routes},
        'sources': {r['terminal_source'] for r in routes},
    }
    fields = {'raw': ('p', 'xs', 'ys'), 'closed': ('p', 'xs', 'ys'),
              'controls': ('p', 'mu', 'w', 'x'), 'sources': ('A', 'B', 'eps', 'eta')}
    decoder = json.JSONDecoder()
    bank = {}
    with path.open('rb') as raw:
        assert hashlib.file_digest(raw, 'sha256').hexdigest() == expected
        raw.seek(0)
        stream = gzip.GzipFile(fileobj=raw) if path.suffix == '.gz' else raw
        with io.TextIOWrapper(stream, encoding='utf-8') as reader:
            buf = ''

            def refill():
                nonlocal buf
                chunk = reader.read(1 << 18)
                if not chunk:
                    raise ValueError('truncated JSON bank')
                buf += chunk

            def peek():
                nonlocal buf
                while not (buf := buf.lstrip()):
                    refill()
                return buf[0]

            def take(token):
                nonlocal buf
                assert peek() == token, f'expected {token!r}'
                buf = buf[1:]

            def value():
                nonlocal buf
                peek()
                while True:
                    try:
                        obj, end = decoder.raw_decode(buf)
                    except json.JSONDecodeError:
                        refill()
                        continue
                    buf = buf[end:]
                    return obj

            take('{')
            while True:
                name = value()
                take(':')
                if name in fields:
                    take('[')
                    items = bank[name] = []
                    while peek() != ']':
                        obj = value()
                        if len(items) not in keep[name]:
                            obj = {k: obj[k] for k in fields[name]}
                        items.append(obj)
                        if peek() != ']':
                            take(',')
                    take(']')
                else:
                    bank[name] = value()
                if peek() == '}':
                    take('}')
                    break
                take(',')
    return bank


def interior_points(left, right, knots):
    return [str(t) for t in sorted({left, right, *(u for u in knots if left < u < right)})]


@cache
def exp_neg_bounds(d):
    """Enclose exp(-d) by halving, a positive Taylor sum and its tail."""
    if d > 2:
        lower, upper = exp_neg_bounds(d / 2)
        return lower * lower, upper * upper
    lower = term = Q(1)
    assert d > 0
    for i in range(1, 81):
        term *= d / i
        lower += term
    upper = lower + (term * d / 81) / (1 - d / 82)
    return 1 / upper, 1 / lower


def interior_witness(lo, hi):
    assert lo < hi
    midpoint = (lo + hi) / 2
    z = Q(floor(WITNESS_DENOMINATOR * midpoint), WITNESS_DENOMINATOR)
    if z <= lo:
        z = midpoint
    assert lo < z < hi
    return str(z)


def make_terminal(data, cert):
    control_id, source_id = cert['root_control'], cert['terminal_source']
    assert 0 <= control_id < len(data['controls']) and 0 <= source_id < len(data['sources'])
    if 'inherited_root' in cert:
        original = data['raw'][cert['inherited_root']]
        assert len(original['pieces']) == 1
        t = original['pieces'][0]['t']
        assert t['c'] == control_id and t['src'] == ['n', source_id]
        return t
    a, B, b = map(Q, cert['terminal_bounds'])
    control, source = data['controls'][control_id], data['sources'][source_id]
    source_gap = B - Q(source['B'])
    assert source_gap > 0
    xi_upper = min(Q(control['x']), exp_neg_bounds(Q(source['A']))[0])
    xi = interior_witness(exp_neg_bounds(a)[1], xi_upper)
    nu = interior_witness(exp_neg_bounds(b)[1], Q(control['mu']))
    return {'c': control_id, 'src': ['n', source_id], 'xi': xi, 'nu': nu,
            'ys': str(source_gap), 'aU': str(a), 'bU': str(b)}


def make_direct(data, cert, profile, first_new):
    profile_knots = list(map(Q, profile['xs']))
    lo, hi = profile_knots[0], profile_knots[-1]
    terminal = make_terminal(data, cert)
    calls = []
    rows = cert['segments']
    knots = [Q(row['start']) for row in rows] + [Q(cert['end'])]
    for index, segment in enumerate(rows):
        keys = [k for k in ('child', 'closed_child', 'auxiliary') if k in segment]
        assert len(keys) == 1
        kind = keys[0]
        is_closed = kind == 'closed_child'
        child_id = segment[kind]
        assert child_id >= 0
        if kind == 'auxiliary':
            child_id += first_new
            assert child_id < len(data['raw']), 'auxiliary profile must precede its use'
        elif kind == 'child':
            assert child_id < first_new, 'child index must be in the original CD3 bank'
        child = data['closed' if is_closed else 'raw'][child_id]
        exp_upper = exp_neg_bounds(Q(segment['slope']))[1]
        calls.append({
            'ch': ['nc' if is_closed else 'nr', child_id],
            'z': interior_witness(exp_upper, 1 - Q(child['p'])),
            'bp': interior_points(knots[index], knots[index + 1], map(Q, child['xs'])),
        })
    margin = str(Q(1, WITNESS_DENOMINATOR))
    route = {'kind': 'route', 'lo': str(lo), 'hi': str(hi), 'bp': interior_points(lo, hi, knots + profile_knots),
             'us': list(map(str, knots)), 'ds': [r['slope'] for r in rows], 't': terminal,
             'g0': cert['initial_height'], 'hm': margin, 'margin': margin, 'calls': calls}
    return {**profile, 'min': str(min(map(Q, profile['ys'])) / 2), 'pieces': [route]}


def close_new_profile(raw_index, raw, z):
    """The complementary copy has height max(z, r*z) on a reciprocal interval."""
    left, right = map(Q, raw['xs'])
    hi = min(right, 1 / left)
    lo = 1 / hi
    assert lo < 1 < hi
    q = {'p': '1/2', 'xs': list(map(str, (lo, 1, hi))),
         'ys': list(map(str, (z, z, z * hi))), 'min': str(z / 2)}
    knots = [Q(1), left, right, 1 / left, 1 / right]
    q['pieces'] = [{'kind': 'pair', 'lo': str(lo), 'hi': str(hi), 'bp': interior_points(lo, hi, knots),
                    'R': ['nr', raw_index], 'S': ['nr', raw_index]}]
    return q


def main():
    if not __debug__:
        raise SystemExit('Run without -O so every assertion is active.')
    parser = argparse.ArgumentParser()
    parser.add_argument('checker', choices='AB')
    parser.add_argument('repository', type=Path)
    parser.add_argument('zbs', type=Path, help='pinned parsed zbs_bank.json')
    parser.add_argument('candidate', type=Path)
    parser.add_argument('--bank', type=Path, help='pinned compressed or expanded CD3 JSON')
    parser.add_argument('--write-bank', type=Path, help='write a new file in stock full-bank format')
    parser.add_argument('--write-delta', type=Path, help='write just the native addition')
    options = parser.parse_args()
    repo = options.repository.resolve()
    revision = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
    assert revision == REVISION, 'unexpected Quantavane checkout'
    subprocess.run(['git', '-C', str(repo), 'diff', '--quiet', 'HEAD', '--', CODE_DIR], check=True)
    letter = options.checker
    case = options.candidate
    candidate_bytes = case.read_bytes()
    cert = json.loads(candidate_bytes)
    bank_path = options.bank or repo / 'certs/certCD3-full.json.gz'
    expected_hash = BANK_GZIP_SHA if bank_path.suffix == '.gz' else BANK_JSON_SHA
    bank = (read_pinned(bank_path, expected_hash) if options.write_bank
            else read_bank_inputs(bank_path, expected_hash, cert))
    external = read_pinned(options.zbs, ZBS_SHA)
    first_new, closed_id = len(bank['raw']), len(bank['closed'])
    assert (first_new, closed_id) == (4099, 1015)
    first_source, first_control = len(bank['sources']), len(bank['controls'])
    assert (first_source, first_control) == (7574, 2747)
    sources = cert.get('additional_sources', [])
    controls = cert.get('additional_controls', [])
    bank['sources'].extend(sources)
    bank['controls'].extend(controls)
    # The self-contained bank theorem needs the source margins above
    # 2 h(10^-16), which is less than 8 * 10^-15 (P3.3).
    assert all(min(Q(s['eps']), Q(s['eta'])) >= Q(8, 10**15) for s in bank['sources'])
    z = Q(cert['exponent'])
    assert 0 < z < Q(bank['root']['z'])
    auxiliary = cert.get('auxiliary_profiles', [])
    source_ids = sorted({r['terminal_source'] for r in [cert, *auxiliary]}
                        | set(range(first_source, len(bank['sources']))))
    control_ids = range(first_control, len(bank['controls']))
    for route in auxiliary:
        bank['raw'].append(make_direct(bank, route, route['profile'], first_new))
    root_id = len(bank['raw'])
    lo, hi = cert['interval']
    assert 0 < Q(lo) < 1 < Q(hi)
    root_shape = {'p': '1/2', 'xs': [lo, hi], 'ys': [str(z), str(z)]}
    raw = make_direct(bank, cert, root_shape, first_new)
    bank['raw'].append(raw)
    combined = close_new_profile(root_id, raw, z)
    delta = {'raw_append': bank['raw'][first_new:], 'closed_append': [combined],
             'root': {'closed': closed_id, 'z': str(z)}}
    if sources:
        delta['sources_append'] = sources
    if controls:
        delta['controls_append'] = controls
    delta_bytes = (json.dumps(delta, sort_keys=True, separators=(',', ':')) + '\n').encode()
    bank['closed'].append(combined)
    bank['root'] = delta['root']
    sys.path.insert(0, str(repo / CODE_DIR / ('check' + letter)))
    if letter == 'A':
        import bankA, ctlA, ivA
        native = bankA.Bank(external, bank, lambda c: ctlA.check_control(c)[0])
        for index in control_ids:
            assert ctlA.check_control(bank['controls'][index])[0]
        for source in source_ids:
            assert native.source_ok(source)
        for index, entry in enumerate(delta['raw_append'], first_new):
            assert native.profile_ok(native.nr[index], entry['pieces'], Q(entry['min']), 'raw')
        assert native.profile_ok(native.nc[closed_id], combined['pieces'], Q(combined['min']), 'closed')
        assert native.nc[closed_id].at(Q(1)) == z
        assert ivA.exp(z).hif() < Q(cert['upper_base'])
    else:
        import bankB, ctlB
        import flint
        from flint import arb
        assert flint.__version__ == '0.9.0'
        native = bankB.BankB(external, bank, ctlB.check_control)
        for index in control_ids:
            native.ctrl(index)
        for source in source_ids:
            native.source(source)
        for index, entry in enumerate(delta['raw_append'], first_new):
            native.profile(native.P['nr'][index], entry['pieces'], entry['min'], True)
        native.profile(native.P['nc'][closed_id], combined['pieces'], combined['min'], False)
        native_z = native.P['nc'][closed_id](bankB.Q('1'))
        assert native_z == bankB.Q(str(z))
        assert arb(native_z).exp() < arb(bankB.Q(str(Q(cert['upper_base']))))
    hits = [p for p in combined['pieces'] if Q(p['lo']) <= 1 <= Q(p['hi'])]
    assert hits and all(p['kind'] == 'pair' for p in hits)
    if options.write_delta:
        if options.write_delta.exists():
            assert options.write_delta.read_bytes() == delta_bytes, 'existing native delta differs'
        else:
            with options.write_delta.open('xb') as handle:
                handle.write(delta_bytes)
    if options.write_bank:
        with options.write_bank.open('x', encoding='utf-8') as handle:
            json.dump(bank, handle, separators=(',', ':'))
    print(f'Stock checker {letter} accepted raw profiles {first_new} through {root_id} '
          f'and complementary closed root {closed_id}.')
    print('Number of directly used source covers checked', len(source_ids))
    print('Root cells', len(cert['segments']), 'auxiliary cells', sum(len(r['segments']) for r in auxiliary),
          'exponent', z, 'base upper', Q(cert['upper_base']))
    print('Candidate SHA256', hashlib.sha256(candidate_bytes).hexdigest())
    print('Native delta SHA256', hashlib.sha256(delta_bytes).hexdigest())


if __name__ == '__main__':
    main()
