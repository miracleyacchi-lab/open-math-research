# Finite matched windows and a sublinear side-product budget

2026-12-09. Paper deduction from the existing modular path and finite-word machinery. This does not prove fixed-e finiteness or H2. No bound on the number of side primes, charges, or path rows is assumed.

## 1. Inputs and notation

Use the exact positive E setup of `exact-denominator-order-20261208/PROOF.md`, section 5. In a 3-free actual path, a pure row has odd height h. A positive reduced rational state A/B, with B>1 odd and 0<A<B odd, evolves along matched pure rows by A <- (A+B)/2^h. Its denominator stays B, and the total height of its rational cycle is L=ord_B(2). Let k=ceil(log2 B).

Let N(k) count binary words of length k in which every internal zero gap between successive 1s is 0 modulo 4. The companion language with zero gaps 2 modulo 4 has no larger count. This is the class-language count supplied by the accompanying independent audit. Its exact initial values and recurrence are

    N(0),N(1),N(2),N(3) = 1,2,4,7,
    N(k)=N(k-1)+N(k-4)+3   (k>=4).

Let lambda>1 solve lambda^4-lambda^3-1=0, and beta=log2(lambda). Since N(k)+3 obeys the homogeneous recurrence and its initial values are 4,5,7,10,

    N(k)+3 <= 4 lambda^k.                         (1)

Indeed lambda>11/8, and all four initial comparisons hold; induction uses lambda^k=lambda^(k-1)+lambda^(k-4). Also k<=2 lambda^k: check k=0,1,2,3, then use (k+1)/k<=4/3<lambda. In particular 4/9<beta<1/2.

## 2. Finite-window lemma

Assume L>N(k). Suppose a fully matched contiguous part of the actual pure path has ALL heights congruent to the same a in {1,3} modulo 4 and total height H. Its H binary digits, read in the appropriate direction, concatenate blocks 0^(h-1)1. Thus every internal length-k window belongs to the corresponding class language; arbitrary leading/trailing zeros are allowed.

If H>=N(k)+k, its first N(k)+1 windows have distinct starting positions modulo L. They are distinct words: the corresponding fractions (2^j A mod B)/B are distinct, separated by at least 1/B>=2^(-k), so no two lie in the same half-open binary interval of length 2^(-k). There are at most N(k) allowed words, a contradiction. Therefore

    H <= k+N(k)-1.                               (2)

No full period need be traversed. Windows may cross a period boundary; only their starting positions must be distinct. This avoids the vacuity of an estimate that waits L=2a bits when the actual source suffix has height<a.

The prior `mod5-monotone-compression-20261208/PROOF.md`, section 1, gives at most four homogeneous mod-4 class runs after deleting at most one boundary row. That boundary row, if present, has height at most k, since 2^h<=A+B<2B<2^(k+1). Apply (2) to each remaining run. Every fully matched pure run therefore satisfies

    H <= 4N(k)+5k-4 < 26 lambda^k               (3)

whenever L>N(k). Allowing five class runs instead gives the alternative 5[k+N(k)-1]. The first form has the better bound used below.

## 3. Combination with good denominator primes

Retain the old notation J,K,Q,M,r,D:

    M=J5^K,  r=K+omega(J),  D=ceil(log2(6M)),
    Q=largest prime divisor of J (Q=1 if J=1).

Put Q*=max(Q,7). At each pure run, let P be the accumulated positive side product, so B<=3P and P<=M. Assume every encountered denominator satisfies either S(B) nonempty or L>N(k).

If L>N(k), (3) gives H<4Q* lambda^k. If L<=N(k) and J>1, a good prime q<=Q gives the inherited H<(q-1)L<4Q* lambda^k. If J=1, B=3*5^b and the old parity argument gives H<L, so the same inequality holds. Consequently in every case

    H < 4 lambda 3^beta Q* P^beta.               (4)

Here lambda^k<lambda B^beta. Products P of successive nonempty pure runs grow by factors at least 5. Thus their beta-powers sum to at most M^beta/(1-5^(-beta)). The total pure height is strictly less than

    20 Q* M^beta.                                (5)

The constant requires no numerical approximation: lambda<7/5<sqrt(2), so beta<1/2 and 3^beta<7/4. Also lambda>11/8 and 11^9>16*8^9 imply beta>4/9; hence 5^beta>2 since 625>512. Therefore

    4 lambda 3^beta/(1-5^(-beta))
      < 4*(7/5)*(7/4)*2 = 98/5 <20.

The positive rows and precision allowance are exactly those in the preceding theorem. Replacing its pure-height sum by (5), its precision induction gives

    k_source+1 <= 20 Q* (J5^K)^beta
                    +(K+omega(J)+1) ceil(log2(6J5^K)).       (6)

The old linear side-product estimate may still be numerically smaller for small parameters; one may use the minimum of the two proven bounds. For fixed Q this replaces its large-M pure-height term by O(M^beta), with beta<1/2. Q,J,K remain unrestricted.

Without the stated order hypothesis, a violation of (6) forces, before precision fails, an actually visited denominator B satisfying BOTH

    ord_(B rad(B))(2)=ord_B(2),
    ord_B(2)<=N(ceil(log2 B)).                    (7)

Only fully matched rows are bounded. The inherited induction excludes precision exhaustion first under the contradictory hypothesis k_source+1 exceeding the displayed budget. No unproved future endpoint is used.

## 4. Provenance and limitation

The exact mod-five monotone graph and the at-most-four-run partition are prior results in `mod5-monotone-compression-20261208`. Short-word injections and the Fibonacci even-run count are already in `Research/2026-12-02/gap-automaton/README.md`, section 2; `support-cuts-20261204/PATH_PLATEAUS.md` supplies related higher-prime sieve languages. The good-prime translation and side-product geometric budget are from `exact-denominator-order-20261208`, with denominator persistence clarified in the next report. The present additional deductions are the mod-4 class finite-window stopping estimate and its explicit M^beta aggregate application. The class count and mixed-cycle residual are independently audited by the parallel source audit.

This is a conditional quantitative bound plus an unconditional residual alternative. It gives neither an upper bound on J,K nor a contradiction for all stable short-order denominators. Near-correlated-rays still needs its own fixed-data and correlation hypotheses; none is inferred here from bounded five-charge.
