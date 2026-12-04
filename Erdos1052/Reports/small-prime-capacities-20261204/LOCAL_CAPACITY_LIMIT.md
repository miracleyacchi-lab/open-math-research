# Exact balances at every singleton and any finite set of small primes

Let Q≥3, let T be any nonempty finite set of odd primes greater than Q, and prescribe K,M and ε>0. There exists a deficient integer N with more than M anchors and
$$
                  2-\epsilon<\sigma^*(N)/N<2
$$
having the following simultaneous properties.

* The dyadic valuation is exact. At every odd prime up to Q and at **every singleton prime dividing N**, the incoming valuation equals its target. At **every** prime divisor of N the incoming valuation is at most that of 2N.
* The full prime support of the binary source and of **every singleton source** lies in N. Each surplus is at an outside prime larger than Q supplied by a repeated odd source.
* The only odd prime of N up to Q is 3 and it is a singleton. Every r in T is a repeated base and receives at least K **distinct singleton leaves**. If T contains the first prime after Q, that prime is exactly the least repeated odd base.

In particular a fixed list of exact small-prime balances, exact incoming and supported outgoing factorizations at every singleton, the binary budget and binary-root demand, as well as arbitrarily large harmonic mass of repeated primes with arbitrarily many singleton suppliers, all coexist with an arbitrarily small strict abundance deficit and unbounded anchor count. Here “supported outgoing” means all prime factors belong to N, not that their valuations as targets must be exact at the repeated bases. The construction confines all excessive supplies to the unexamined primes outside N. It does not give any new unitary perfect number. With Q tending to infinity and ε tending to zero, every fixed local valuation is eventually exact.

## Shifted primes with mutually nondividing successors

For any reduced progression b mod L there exist sets of primes p≡b mod L of arbitrarily large total weight s(p)=log(1+1/p), with no distinct p,p' satisfying p|p'+1. We can discard any fixed initial interval. To prove this, fix a finite target S>0; start above all prime factors of L and above 3. Given an earlier selected set E with total weight below S, impose at each v in E the additional restriction p not congruent to −1 mod v on new primes. The fraction of reduced classes in the combined modulus remaining is
$$
 \rho_E=\frac1{\varphi(L)}\prod_{v\in E}(1-1/(v-1))
          \ge \varphi(L)^{-1}e^{-3S}.
$$
Indeed log((v−1)/(v−2))≤1/(v−2)≤3 log(1+1/v) for v≥5. For each fixed E the weight of these primes in [Y,Y²/2] tends to ρ_E log 2 as Y→∞ by Mertens' theorem in fixed arithmetic progressions. The modulus is fixed before choosing Y; a uniform error over growing moduli is unnecessary. Take Y above all earlier primes plus one and large enough for half this limiting lower bound. Within this block join distinct primes q<p when q|p+1. Each vertex has at most one smaller neighbor: two would have product ≥Y², whereas p+1≤Y²/2+1. The underlying graph is a forest, since a cycle's largest vertex would have two smaller neighbors. One of the two colors therefore has at least half the block weight. Selecting that color increases the weight by at least exp(−3S)log(2)/(4φ(L)) until the target is reached. Earlier selected primes are unable to be supplied by later ones by the residue restriction, and later primes exceed all earlier p+1. Taking primes above an arbitrarily large cutoff also makes every single increment arbitrarily small. This gives products approaching any prescribed target >1 strictly from below. [Williams, Mertens' theorem for arithmetic progressions](https://doi.org/10.1016/0022-314X(74)90032-8)

## Matching the capacities

Put S equal to all odd primes ≤Q. Choose a finite set P as above with
$$
 p\equiv3\pmod8,\qquad p\equiv1\pmod{s}\ (s\in S),\qquad
 p\equiv-1\pmod r\ (r\in T).
$$
CRT gives a reduced progression. Take all p larger than Q and the elements of T. The product F=(4/3)∏_{p∈P}(1+1/p) can be made strictly between 2−ε and 2 by aiming slightly below 3/2 before multiplying by 4/3. Taking all p sufficiently large forces |P|≥K. Every p is an anchor, since (p+1)/2 is even. Every odd divisor of p+1 lies outside S∪P, and every r in T divides every such p+1.

Let 3 together with the primes in P be the singleton prime blocks. For arbitrarily large a take a≡1 modulo 6 and all ord_s(2) for s in S∪P. The source 2^a+1 contains exactly one copy of 3, and none of the other primes in S∪P. Designate as compulsory repeated bases all the other prime factors of that source, and all odd prime factors of ∏_{p∈P}(p+1). This includes T. These bases are all greater than Q and are disjoint from P. The number of odd binary roots is at most log(2^a+1)/log 3 < 0.7a for all large a. Thus there is room in the dyadic budget for these compulsory bases, one further helper base for each p∈P, and the fixed cost 2+2|P| of the singleton rows. Add distinct generic prime bases larger than Q until the total number of repeated bases **including the reserved helper places** is a−1−2|P|. Each will cost exactly one dyadic unit. We may take a as large as needed relative to P to make m=a−|P|>M and to keep F(1+2^(−a))<2.

For each p∈P, choose a new helper prime z via CRT and Dirichlet. Require z≡p−1 mod p², z≡1 mod 4, and z≡1 modulo every prime in S∪P and all generic/compulsory bases and previous helpers, with p omitted. Give the helper exponent 3. Choose successive helpers larger than all previous helper cubes plus one. Then v_p(z³+1)=1 since p>3, every other selected singleton receives zero from this helper, and no helper supplies any repeated base. The forward implication for a future helper target uses its size and the backward implication uses the congruence. All helpers can be chosen sufficiently large for their total contribution ∏(1+1/z³) to leave positive room below 2.

Finally choose one common even exponent t≥2 for every generic/compulsory base, divisible by r−1 for all r in the final support and all odd r≤Q. For each generic row its value h^t+1 is 2 modulo every such odd prime except h, where it is 1. Take t larger than every already received valuation at the generic targets and sufficiently large to preserve strict deficiency. All generic/compulsory rows and all helper rows contribute exactly one dyadic unit. This proves all the incoming equalities and inequalities claimed; the prescribed sources are supported by construction. Since every p+1 has only repeated odd targets, these are singleton leaves in the sense of the previous heavy-supplier theorem. Factorizations of repeated sources outside N are deliberately unrestricted. Each such generic row in fact has an outside odd factor, since its dyadic valuation is one and its value exceeds two.

The only external input in the construction is the fixed-progression distribution of primes. The [finite replay](verify_local_capacity_limit.py) records exact examples illustrating the separate valuation checks. Its base template also tests the known squarefree odd part of 87360 to start closer to 2. The asymptotic antichain argument establishes the existence statement.
