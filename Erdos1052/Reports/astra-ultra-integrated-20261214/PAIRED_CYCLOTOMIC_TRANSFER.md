# Erdős 1052: paired-scale transfer with unrestricted foreign factors
2026-12-14. M / O: paper proof, no Lean or submission. Not a solution to H2.

## 1. Statement

Write log for log base 2. Let n be any unitary perfect number. A hub is 2 or an odd prime whose exponent in n is at least 2. Every other prime of n is ordinary. For any odd hub β write N=v_β(n)=b u, b a power of two, u odd, T=τ(u), r=max(1,ω(u)). The following proof also works for β=5 marked as a hub in a single-five balance with N≥1. Attach each ordinary prime p to its unique supplier (a numerator factor x^f+1 divisible by p). Ordinary-to-ordinary edges descend, so each ordinary prime belongs to exactly one hub forest.

Form M_β by multiplying all factors at hubs OTHER than β, with full multiplicity, from β^N+1 and the p+1 of ordinary vertices in this forest. Write S_β=log M_β. The estimate, uniform even when the hub set and its values move, is

    S_β ≥ T log N / (6r),                                         (1)
    S_β ≥ (1−o(1)) T log N / (3r)  as N→∞.                       (2)

If u is squarefree the denominators 6r,3r can be replaced by 4r,2r. In fact stronger bounds below use the prime-power profile. They hold simultaneously across hubs, without any requirement of a clean packet. In terms of A=v₂(n), and B the product of all odd foreign factors from odd-hub forests including their source numerators, this gives

    Σ_(odd hubs β) T_β log N_β / (6 r_β) ≤ Σ S_β ≤ A+1+log B.

Setting B=1 is allowed only when there are no such odd transfers.

For the exact single-five balance

    (2^a+1)(5^e+1)∏(p+1) = 2^(a+1)5^e∏p

with the ordinary primes distinct and different from 2,5, let X be the five-charge from the binary source (direct and ordinary) and Y=Σ_(p in D5) v₂(p+1), EXCLUDING the one direct factor 2 in 5^e+1. Then Y*=Y+1=S₅, as foreign factors can only be binary. By exact cancellation

    2^(Y*) / 5^X = (1+5^(−e)) ∏_(p in D5) (1+1/p) ∈ (1,2).

The upper bound is strict because the complementary binary product is >1 and the two products multiply to 2. Hence X≥1, X log 5 < Y* < X log 5 + 1, and Y*≤a+1. Here N=e. In particular

    X + log₅ 2 > T log₅ e / (6r);
    if X ≤ C log₅ e, C≥1, then T ≤ 9Cr ≤ 9C max(1, log T),
    so T ≤ 18C log(18C).

Indeed Y* < (3/2) X log 5. For T≥2 use r≤log T, and t/log t is increasing for t≥3. At t=18C log(18C), log t≤2 log(18C), giving t/log t≥9C; T=1,2 are immediate. With squarefree u the corresponding constants are 6C and 12C.

## 2. Disjoint grouping and its integer gap

The equation ∏_(x^f || n)(x^f+1)=2n follows by taking each prime-power block in full or not at all. Odd n is impossible by the 2-adic valuation if there are at least two blocks, and by direct inspection otherwise. Ordinary supply has multiplicity exactly one. Partition β^N+1 into Q_d=Φ_(2d)(β^b), d|u. For each packet take its direct foreign factors and all descendants of its ordinary factors. Distinct packets have disjoint ordinary vertices even if they share a prime at another hub; the foreign valuations add. Denote the ordinary product ∏(1+1/p) of a packet or a union by F. Then 1≤F<2 by the global equation. Internal ordinary factors cancel, giving Q F=β^W M for any such group, Q the product of its packets, W≥0 its return charge to β, M its foreign product. Every odd-source packet has M≥2: Φ_(2d)(β^b)>1 and is coprime to β, so either it contains a foreign factor directly, or an ordinary root contributing at least one factor 2 through p+1. Thus S_β≥T. For a group with l ordinary vertices M≥2^l.

Choose any q^k || u, k≥1. For each d₀|u/q^k use the pair {d₀,q d₀} and the singletons {q^j d₀}, 2≤j≤k. Since q does not divide 2d₀, Φ_(2d₀)(z)Φ_(2qd₀)(z)=Φ_(2d₀)(z^q), by root orders. The pair therefore has Q=Φ_(2d₀)(β^(bq)). A singleton retains its own Q. If u=1 take just the singleton d=1. Write Q=Φ_(2d')(β^b'), D=b'φ(d'), m=b'd'/rad(d'), f=Q/β^D. The grouping for a given axis is disjoint; different axes CANNOT be summed as disjoint groups.

By Möbius inversion, f=∏_(v|rad(d'))(1+β^(−m v))^μ(rad(d')/v). Thus |ln f|≤β^(−m)/(1−β^(−m)). For m≥2 this implies f≥7/8 and |f−1|≤(9/7) β^(−m), from exp(t)−1≤t/(1−t) for 0≤t<1. Let H=log M≥1 and U=fF=M β^(W−D). Its reduced denominator B₀ is a power of β, at most 8M/7 (use U≥7/8 and gcd(M,β)=1). U is not 1 since M>1. No nonempty ascending prefix F_i of F equals U either: its largest ordinary prime survives in its denominator since earlier p+1 have no such factor and p+1 is coprime to p. In particular δ=|F−U|>0 and δ<4β^(−m).

For l≥1 put C₀=4l B₀. We claim δ≥C₀^(−2^l). Otherwise set P_i=∏_(j≤i)p_j in ascending order. Induct that P_i≤C₀^(2^i−1). At each i≤l the integer gap gives |F_i−U|≥1/(B₀ P_i)>2δ. If i<l then

    1/(2 B₀ P_i) < F−F_i ≤ 2l/(p_(i+1)+1),

where the final inequality follows by bounding 1−∏(1−1/(p+1)) by the sum of its subtracted terms. Thus P_(i+1)≤C₀ P_i², and i=l is a contradiction. Consequently, for m≥2,

    m log β < 2 + 2^l log(4l B₀).                                 (3)

If l=0 instead, δ≥1/B₀ gives m log β < 2+log B₀.

## 3. Absolute constants for each group

We claim m≤M² and m≤3HM. For m=1 both are immediate. For l=0 the bound just given and log β>3/2 suffice since log B₀≤H+1 and H≥1. For l≥1, l≤H and log l≤l−1 (l integer). Using log(32/7)<9/4 in (3) gives

    m log β < M (2/M + 2H + 5/4) ≤ M (2H + 9/4) < (9/2) HM.

This proves m≤3HM. For M≥4, H≥2 and 2/M+2H+5/4 ≤ 2H+7/4 ≤ (3/2)·2^H, the latter by checking H=2 and derivatives. Hence m≤M². If M=2 or 3, l=1. For M=2, B₀≤16/7 is a power of an odd prime, so B₀=1: (3) gives m log β<6≤(3/2)M². For M=3, B₀≤24/7<4 and (3) gives m log β<10<(3/2)M². This proves the claim.

## 4. Summation over a whole axis

For a fixed q-axis let G=kT/(k+1) and L=Σ_groups log m. Directly from the pairing, putting k_p=v_p(u),

    L/T = k/(k+1) · (log b + Σ_(p≠q, p|u) k_p(k_p−1)/(2(k_p+1)) · log p)
          + (1+k(k−1)/2)/(k+1) · log q.

In fact the q powers in m have exponents 1 for the pair and j−1 for the singletons. For each other prime the independent uniform exponent j=0,...,k_p contributes max(0,j−1). For u=1 use G=T=1, L=log b. The two group bounds and concavity of log imply for EACH axis

    L ≤ 2 S_β,      L ≤ S_β + G log(3 S_β/G) ≤ S_β + T log(3 S_β/T).

The last comparison uses S_β≥T and monotonicity of t ln(3 S_β/t) for t≤T. Since (1+k(k−1)/2)/(k+1)≥k/3 by (k−2)(k−3)≥0 for integer k≥1, choosing q with the largest k log q gives L/T≥(log b+max k log q)/3 ≥ log N/(3r). If u is squarefree both nonzero coefficients are 1/2, giving log N/(2r). This proves (1) and the squarefree version. More precisely, with V=log N/(3r) or the squarefree improvement and V≥1, S_β/T≥V−log(3V) by separating the cases S_β/T≥V and S_β/T<V. As N→∞, V→∞ uniformly since for unbounded r, N≥(r+1)! and for bounded r this follows directly. This proves (2).

## 5. Comparison and open cases

Pairing and its normalization are inherited from [paired cyclotomic packets](../paired-cyclotomic-superlinear-20261212/PROOF.md) and [joint full-lattice transfer entropy](../joint-lattice-entropy-20261214/PROOF.md). The rational gap is adapted from [weighted packet gap](../weighted-packet-gap-20261214/PROOF.md). The added step is to charge the logarithm of the effective scale in every paired group to its foreign product, then sum the exact exponent profile on a chosen axis. For squarefree u with r→∞, T/r=2^r/r grows faster than (3/2)^r in the earlier single-five weighted bound. This is not a pointwise improvement over every previous bound; use their maximum. In particular no comparison with a divisor-count-only bound should ignore log N. No priority claim outside those comparisons.

Applies to odd e, even e and the 8|e sibling. No upper bound on X, no excluded unbounded prime e sequence, and no fixed-e bound on a follows. The [official H2 target](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2) and [original problem](https://lefttosolve.com/p/Erdos1052.erdos_1052) remain open. For background see [Subbarao–Warren](https://doi.org/10.4153/CMB-1966-018-4) and [Maciejewski's updated bounded-box study](https://certxiv.org/abs/certxiv%3A2611.00005); no 3-Higgs assumption, finite enumeration, prior analytic estimate, or external computer certificate is needed here.
