"""Provide conservative dyadic ceilings for six or seven unrestricted anchors."""
from fractions import Fraction
from math import isqrt


def least_factors(limit):
    sieve = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if sieve[p] != p:
            continue
        for x in range(p * p, limit + 1, p):
            if sieve[x] == x:
                sieve[x] = p
    return sieve


class PrimitivePrimes:
    """Stop after the accumulated certified moduli exceed the size bound."""
    def __init__(self, limit):
        self.sieve = least_factors(limit)
        self.last = 2
        self.bits = 0
        self.records = []

    def length_upper(self, bits):
        for cumulative, p in self.records:
            if cumulative >= bits:
                return p - 3
        for p in range(self.last + 1, len(self.sieve)):
            if self.sieve[p] != p:
                continue
            n, good = p - 1, True
            while n > 1:
                q = self.sieve[n]
                if pow(2, (p - 1) // q, p) == 1:
                    good = False
                    break
                while n % q == 0:
                    n //= q
            if good:
                self.bits += p.bit_length() - 1
                self.records.append((self.bits, p))
                if self.bits >= bits:
                    self.last = p
                    return p - 3
        raise ValueError("prime table too short")


def ceil_log_recip(gap):
    k = max(0, gap.denominator.bit_length() - gap.numerator.bit_length())
    return k + int(gap.numerator << k < gap.denominator)


def run():
    primitive = PrimitivePrimes(4200000)
    # If a run contains l itself, the obstruction 1+2^j(b-1)=l
    # can occur at j=0. For b<=l use L<b-1, hence L<=l-2.
    def lengths(bits):
        return [primitive.length_upper(k) + 1 for k in bits]

    M = [Fraction(1), Fraction(8,5), Fraction(128,65),
         Fraction(25088,12545), Fraction(314804224,157402115)]
    gap_bits = [ceil_log_recip(2-z) for z in M]
    for r in (5, 6, 7):
        # Near 2, every ordered root satisfies b_j < 1+8(r-j+1)2^K_{j-1}.
        # n < c*2^k+1 implies n <= c*2^k. Use b<2^bits.
        bits = [(8*(r-j)).bit_length() + gap_bits[j] for j in range(r)]
        lens = lengths(bits)
        H = sum(b + l for b, l in zip(bits, lens))
        # For exact N and a >= K_{r-1}+2, odd abundancy is in the same interval.
        a_upper = max(gap_bits[-1]+1, H-1)
        print("r",r,"base bit ceilings",bits,"length ceilings",lens,
              "dyadic exponent <=",a_upper)
        if r < 7:
            K = (2**r)*H + (2**r-1)*(8*r).bit_length() + 1
            gap_bits.append(K)
            print("r",r,"any subcritical run product F has 2-F >= 2^-",K)
    print("last certified primitive prime",primitive.last)


if __name__ == '__main__':
    run()
