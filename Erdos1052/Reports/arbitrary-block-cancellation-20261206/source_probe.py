"""Exploratory exact true-source chain audit. No conjectural bound is asserted.

Every admitted fixture starts with the factorization of beta**n + 1 and checks
u(empty)=1. This is one genuine source closure, not necessarily a paired exact-E
solution. SymPy supplies factorization; all cut identities use exact integers.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, log, prod
from pathlib import Path
import hashlib
import json
import signal
import time
import sympy

COUNTS = Counter()
PROFILES = []
CHEAP = []
COUNT_OBSTRUCTIONS = []
BEST = []


class Deadline(Exception):
    pass


def expired(signum, frame):
    raise Deadline('per-input factorization/closure deadline')


@lru_cache(None)
def factor(value):
    result = {int(p): int(e) for p, e in sympy.factorint(value).items()}
    assert prod(p ** e for p, e in result.items()) == value
    assert all(sympy.isprime(p) for p in result)
    return result


def vp(value, prime):
    exponent = 0
    while value % prime == 0:
        value //= prime
        exponent += 1
    return exponent


def source(beta, n):
    gamma, q = 7 - beta, beta ** n + 1
    fs = factor(q)
    roots = sorted(p for p in fs if p not in (2, 5))
    if any(fs[p] > 1 for p in roots):
        raise ValueError('repeated_source_ordinary_factor')
    labels, parent, children, multipliers = [], [], [], []
    seen = set()

    def visit(p, ancestor):
        if p in seen:
            raise ValueError('ordinary_collision')
        seen.add(p)
        if len(seen) > 18:
            raise ValueError('node_enumeration_cap')
        row = factor(p + 1)
        kids = sorted(r for r in row if r not in (2, 5))
        if any(row[r] > 1 for r in kids):
            raise ValueError('repeated_row_ordinary_factor')
        index = len(labels)
        labels.append(p)
        parent.append(ancestor)
        children.append([])
        multipliers.append(2 ** row.get(2, 0) * 5 ** row.get(5, 0))
        for r in kids:
            children[index].append(visit(r, index))
        return index

    root_indices = [visit(p, None) for p in roots]
    own = [vp(value, beta) for value in multipliers]
    cross = [vp(value, gamma) for value in multipliers]
    direct = fs.get(gamma, 0)
    d, k = n - sum(own), direct + sum(cross)
    abundance = prod((Fraction(p + 1, p) for p in labels), start=Fraction(1))
    assert prod(roots) * gamma ** direct == q
    if d < 1 or not beta ** d < gamma ** k < 2 * beta ** d:
        raise ValueError('source_transfer_interval')
    assert Fraction(gamma ** k, beta ** d) == Fraction(q, beta ** n) * abundance
    ideal_counts = [0] * len(labels)
    for i in range(len(labels) - 1, -1, -1):
        ideal_counts[i] = 1 + prod(ideal_counts[j] for j in children[i])
    if prod(ideal_counts[i] for i in root_indices) > 4096:
        raise ValueError('ideal_enumeration_cap')
    return dict(beta=beta, gamma=gamma, n=n, Q=q, roots=roots,
                labels=labels, parent=parent, children=children,
                multipliers=multipliers, own=own, cross=cross,
                direct=direct, d=d, k=k, t=gamma ** k - beta ** d)


def cuts(host):
    labels, par, children = host['labels'], host['parent'], host['children']
    count = len(labels)
    data = {}
    for mask in range(1 << count):
        if any(mask >> i & 1 and par[i] is not None and not(mask >> par[i] & 1)
               for i in range(count)):
            continue
        left = [i for i in range(count) if not(mask >> i & 1)]
        boundary = [i for i in left if par[i] is None or mask >> par[i] & 1]
        h = sum(host['own'][i] for i in left)
        w = sum(host['cross'][i] for i in left)
        spent_h = sum(host['own']) - h
        spent_w = sum(host['cross']) - w
        v = prod(host['multipliers'][i] for i in left)
        r = prod(labels[i] for i in boundary)
        reverse = v - r
        forward = host['gamma'] ** (host['k'] - w) * r - host['beta'] ** (host['d'] + h)
        g = gcd(reverse, forward)
        assert forward >= 1 and reverse >= 0 and host['t'] % g == 0
        prefix = prod((Fraction(labels[i] + 1, labels[i]) for i in range(count) if mask >> i & 1),
                      start=Fraction(1))
        assert host['beta'] ** spent_h * forward == 1 + host['Q'] * (prefix - 1)
        assert forward + host['gamma'] ** (host['k'] - w) * reverse == host['beta'] ** h * host['t']
        data[mask] = dict(g=g, u=forward, delta=reverse, R=r, V=v,
                          H=spent_h, W=spent_w, frontier=boundary)
        COUNTS['true_source_cut_identities'] += 1
    assert data[0]['u'] == 1 and data[0]['g'] == 1
    full = (1 << count) - 1
    assert data[full]['u'] == host['t'] == data[full]['g']
    for mask, row in data.items():
        for i in row['frontier']:
            nxt = data[mask | 1 << i]
            coefficient = row['R'] // labels[i]
            assert row['delta'] - coefficient == host['multipliers'][i] * nxt['delta']
            assert row['u'] + host['gamma'] ** (host['direct'] + row['W']) * coefficient == host['beta'] ** host['own'][i] * nxt['u']
            COUNTS['true_source_one_step_recurrences'] += 1
    return data


def audit(host):
    data = cuts(host)
    labels, children = host['labels'], host['children']
    count = len(labels)
    g_values = {row['g'] for row in data.values() if row['g'] > 1}
    moduli = set(g_values)
    changed = True
    while changed:
        old = set(moduli)
        moduli.update(gcd(a, b) for a, b in combinations(old, 2) if gcd(a, b) > 1)
        changed = old != moduli
    local_cheap = 0
    for a, row_a in data.items():
        if row_a['g'] == 1:
            continue
        for b, row_b in data.items():
            if a == b or a & b != a:
                continue
            common = gcd(row_a['g'], row_b['g'])
            if common <= 1:
                continue
            block = [i for i in range(count) if (a ^ b) >> i & 1]
            smooth = prod(host['multipliers'][i] for i in block)
            COUNTS['true_source_comparable_support_pairs'] += 1
            if common > smooth:
                local_cheap += 1
                CHEAP.append(dict(beta=host['beta'], n=host['n'], Q=str(host['Q']), t=str(host['t']),
                    roots=host['roots'], modulus=str(common), smooth_cost=str(smooth),
                    cut_a=[labels[i] for i in range(count) if a >> i & 1],
                    cut_b=[labels[i] for i in range(count) if b >> i & 1],
                    frontier_a=[labels[i] for i in row_a['frontier']],
                    frontier_b=[labels[i] for i in row_b['frontier']],
                    u_a=str(row_a['u']), u_b=str(row_b['u']),
                    delta_a=str(row_a['delta']), delta_b=str(row_b['delta']),
                    macroscopic_powers=[d for d in (2,3,4,6,8,12,16,32) if common ** d >= host['Q']]))
    masks = sorted(data, key=lambda mask: (mask.bit_count(), mask))
    child_masks = [sum(1 << j for j in kids) for kids in children]
    for modulus in sorted(moduli):
        dp, previous = {}, {}
        for mask in masks:
            predecessors = [mask ^ (1 << i) for i in range(count)
                            if mask >> i & 1 and not(mask & child_masks[i])]
            best = max(predecessors, key=lambda p: dp[p]) if predecessors else None
            dp[mask] = (dp[best] if best is not None else 0) + (data[mask]['g'] % modulus == 0)
            previous[mask] = best
        terminal = (1 << count) - 1
        support_count = dp[terminal]
        witness = []
        cursor = terminal
        while cursor is not None:
            if data[cursor]['g'] % modulus == 0:
                witness.append(cursor)
            cursor = previous[cursor]
        witness.reverse()
        record = dict(beta=host['beta'], n=host['n'], Q=str(host['Q']), modulus=str(modulus),
                      support_count=support_count, support_cuts=[[labels[i] for i in range(count) if mask >> i & 1]
                                                               for mask in witness],
                      score=(support_count-1) * log(modulus) / log(host['Q']))
        BEST.append(record)
        if modulus ** max(0, support_count - 1) >= host['Q']:
            COUNT_OBSTRUCTIONS.append(record)
        COUNTS['true_source_modulus_max_chain_checks'] += 1
    PROFILES.append({key: host[key] for key in ('beta','n','roots','labels','d','k','t','direct')} |
                    dict(cuts=len(data), moduli=len(moduli), cheap_pairs=local_cheap))


def main():
    started = time.monotonic()
    signal.signal(signal.SIGALRM, expired)
    attempted = 0
    for beta, last in ((2,80),(5,32)):
        for n in range(1,last+1):
            attempted += 1
            try:
                signal.setitimer(signal.ITIMER_REAL, 3.0)
                host = source(beta,n)
            except Deadline:
                COUNTS['input_timeout'] += 1
                continue
            except ValueError as exc:
                COUNTS[str(exc)] += 1
                continue
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
            audit(host)
            print(json.dumps({'progress':'admitted','beta':beta,'n':n,'cuts':PROFILES[-1]['cuts'],
                              'cheap_pairs':PROFILES[-1]['cheap_pairs']}), flush=True)
    result = dict(status='PASS', sympy=sympy.__version__, elapsed_seconds=time.monotonic()-started,
                  attempted_inputs=attempted, counts=dict(COUNTS), profiles=PROFILES,
                  cheap_true_source_return_pairs=CHEAP,
                  counterexamples_to_unproved_power_bound=COUNT_OBSTRUCTIONS,
                  largest_observed_scores=sorted(BEST,key=lambda row:row['score'],reverse=True)[:12],
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  scope='Exact one-source closures of beta^n+1, u(empty)=1 explicitly verified. Admission additionally requires the exact-E necessary transfer interval. These do not assert completion to paired E or H2. Nodes<=18 and ideals<=4096 are enumeration caps; factorization/closure has a 3-second per-input deadline. The power-count bound is a tested unproved conjecture, not an assertion; violations are recorded rather than rejected.')
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':result['status'],'profiles':len(PROFILES),'cheap_pairs':len(CHEAP),
                      'count_obstructions':len(COUNT_OBSTRUCTIONS),'counts':dict(COUNTS),
                      'elapsed_seconds':result['elapsed_seconds'],'script_sha256':result['script_sha256']},indent=2),flush=True)


if __name__=='__main__':
    main()
