"""Exact comparison against the specified old 2/3/4 allocation bound."""
from pathlib import Path
from math import gcd, lcm
import json

HERE = Path(__file__).resolve().parent
DS = (2, 3, 4, 5)


def plans(a):
    out = []
    for n5 in range(a // 5 + 1):
        for n4 in range((a - 5 * n5) // 4 + 1):
            for n3 in range((a - 5 * n5 - 4 * n4) // 3 + 1):
                rest = a - 5 * n5 - 4 * n4 - 3 * n3
                if rest % 2 == 0:
                    out.append((rest // 2, n3, n4, n5))
    return out


def cap(plan, bases, residuals, r):
    k = r - sum(c * n for c, n in zip(plan, bases))
    assert k >= 0
    value = sum(c * e for c, e in zip(plan, residuals))
    for i in sorted(range(4), key=lambda j: residuals[j], reverse=True):
        used = min(k, plan[i])
        k -= used
        value -= used * residuals[i]
    return value


def main():
    stats = dict(formats=0, raw_improved=0, old_raw_zero=0, new_raw_zero=0,
                 rounded_improved=0, old_gcd_zero=0, new_gcd_zero=0)
    examples = []
    for a in range(13, 52, 2):
        choices = plans(a)
        old = [p for p in choices if p[3] == 0]
        for m in range(a, 10 * a + 1):
            r = (a * m * m + a + 2 * m - 3) // (a + 2 * m - 2)
            L, H = 2 * m - 2, m * m - r
            bases = [d * H // L for d in DS]
            residuals = [d * H % L for d in DS]
            for t in (bases[3], bases[3] + 1):
                q, pad = divmod(t - m, 3)
                assert q >= 0 and m - 2 * q - pad >= 5
            old_cap = min(cap(p, bases, residuals, r) for p in old)
            new_cap, plan = min((cap(p, bases, residuals, r), p) for p in choices)
            divisor = lcm(gcd(r, a), gcd(r, m))
            assert new_cap <= old_cap
            stats['formats'] += 1
            stats['raw_improved'] += new_cap < old_cap
            stats['old_raw_zero'] += old_cap == 0
            stats['new_raw_zero'] += new_cap == 0
            stats['rounded_improved'] += new_cap // divisor < old_cap // divisor
            stats['old_gcd_zero'] += old_cap < divisor
            stats['new_gcd_zero'] += new_cap < divisor
            if old_cap >= divisor > new_cap and len(examples) < 24:
                examples.append({'a': a, 'm': m, 'r': r, 'divisor': divisor,
                                 'old_cap': old_cap, 'new_cap': new_cap, 'plan_2_3_4_5': plan})
    out = {'status': 'PASS', 'scope': 'odd a=13..51, a<=m<=10a; arithmetic comparison only',
           'counts': stats, 'examples': examples}
    (HERE / 'FIVE_SLICE_ALLOCATION_CHECKS.json').write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps(out))


if __name__ == '__main__':
    main()
