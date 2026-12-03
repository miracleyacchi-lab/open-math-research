"""Upper-bound the dyadic cost of prime runs at five anchors."""
from fractions import Fraction
from math import isqrt, prod


def primes_to(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


TRIAL = primes_to(2000)
PRIMITIVE = [p for p in TRIAL if p <= 53 and p > 2
             and len({pow(2, j, p) for j in range(p - 1)}) == p - 1]


def high_costs(B, threshold, max_length, locked_three=False):
    """Return overestimates for every base that could cost at least threshold."""
    out = {}
    for h in range(1, (B + 1).bit_length()):
        length = max(0, threshold - h)
        if length > max_length:
            continue
        odd_mod = prod(p for p in PRIMITIVE if p - 2 <= length)
        step = (2 ** h) * odd_mod
        residue = (-1 + 2 ** h * (2 * pow(2 ** h, -1, odd_mod) % odd_mod)) % step
        for b in range(residue, B + 1, step):
            if b <= 53 or (b + 1) % (2 ** (h + 1)) == 0:
                continue
            x = b
            for j in range(max_length + 1):
                if any(x != p and x % p == 0 for p in TRIAL):
                    break
                x = 2 * x - 1
            else:
                j = max_length + 1
            effective_h = 1 if locked_three and b % 3 == 2 else h
            if j > 0 and effective_h + j - 1 >= threshold:
                out[b] = effective_h + j - 1
    for b in [p for p in TRIAL if 3 <= p <= min(B, 53)]:
        x, length = b, 0
        while all((2 * x - 1) % j for j in range(2, isqrt(2 * x - 1) + 1)):
            x, length = 2 * x - 1, length + 1
        h = ((b + 1) & -(b + 1)).bit_length() - 1
        cost = (1 if locked_three and b % 3 == 2 else h) + length
        if cost >= threshold:
            out[b] = cost
    return out


if __name__ == "__main__":
    upper = Fraction(314804224, 157402115)
    T26 = Fraction(2 ** 27, 2 ** 26 + 1)
    B = ((T26 + upper) / (T26 - upper)).__floor__()
    # If b is small the length is strictly below b-1, even when b itself
    # is one of the congruence primes.
    assert prod(PRIMITIVE) > B
    assert PRIMITIVE == [3, 5, 11, 13, 19, 29, 37, 53]
    max_length = 50
    # length >=51 would already impose all eight congruences.
    max_prefix = [Fraction(1), Fraction(8, 5), Fraction(128, 65),
                  Fraction(25088, 12545), upper]
    caps = []
    for i, M in enumerate(max_prefix):
        lo, hi = 1, B + 1
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if T26 < M * Fraction(mid + 1, mid - 1) ** (5 - i):
                lo = mid
            else:
                hi = mid
        caps.append(lo)
    print("sorted anchor ceilings", caps)
    max_costs = []
    for cap in caps:
        threshold = max(2, (cap + 1).bit_length() - 7)
        bounds = high_costs(cap, threshold, max_length)
        cost = max([threshold - 1, *bounds.values()])
        max_costs.append(cost)
        largest = sorted(b for b in bounds if bounds[b] == cost)
        print("cost cap", cap, cost, "maximal candidates", largest[:8])
    print("dyadic exponent upper bound", sum(max_costs) - 1)
    restricted = [3, 4]
    for cap in caps[2:]:
        threshold = max(2, (cap + 1).bit_length() - 10)
        values = high_costs(cap, threshold, max_length, locked_three=True)
        restricted.append(max([threshold - 1, *values.values()]))
    print("costs with singleton 3, 5, 7 and locked 3", restricted)
    print("restricted dyadic exponent at most", sum(restricted) - 1)
