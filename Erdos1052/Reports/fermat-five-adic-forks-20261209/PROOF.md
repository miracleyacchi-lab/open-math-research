# Fermat-packet five-adic escape and branching terminal-denominator products

2026-12-09 JST. M: paper consequences of established all-size lemmas; C: finite exact regression; O: assigned H2 and Erdős 1052 remain open. No new Lean/official-checker acceptance.

## Target and exact assumptions

Keep the original target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, including e >= 41, both e parities, all original exponent filters and the goal of an ABSOLUTE bound on a=v2(n). Work under the broader necessary exact balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1)
     = 2^(a+1) 5^e prod_(p in P)p.                    (E)

P consists of distinct primes excluding 2 and 5. Since each ordinary prime appears once on the right, the primes supplied by the two sources and the p+1 rows form disjoint complete forests, each row being p+1=2^h 5^w prod(children), h>=1. A path is p_0=r,...,p_(l-1),p_l=1, ending with a virtual 1 (NOT prime). Put m_i=(p_i+1)/p_(i+1), x_0=1, x_(i+1)=(x_i+1)/m_i, and let B(gamma) be the positive reduced denominator of x_l. Let W(gamma)=sum_i v5(m_i).

The prior paper theorem [global-denominator-finite-windows-20261209](../global-denominator-finite-windows-20261209/PROOF.md) proves, for N>=2 and W(gamma)<=K, a bound r<P_(K+pi(2N)+floor(log2 N)+2), where P_0=2N and P_(j+1)=2N P_j 2^(N P_j). Its proof covers arbitrary depth, side branching and all prime sizes; this note does not claim to re-prove it. This report draws two further consequences and checks them independently. Compare also [denominator-persistence-return](../denominator-persistence-return-20261208/PROOF.md) and [first-fork-simultaneous](../first-fork-simultaneous-20261208/PROOF.md); the latter studies binary first-fork signatures, not the product of terminal denominators below.

## Theorem A: five-adic escape, independent of e

For N>=2, define L5(N)=floor(log_5 N), L2(N)=floor(log_2 N), s(N)=pi(2N), and

    G_N(t)=P_(t+L5(N)+s(N)+L2(N)+2).

Suppose a genuine ordinary root r has ANY full path gamma with B(gamma)<=N. If v5(r-1)<=t then

    r<G_N(t).                                            (A1)

In particular, if r is not congruent to 1 mod 5, the bound r<G_N(0) does NOT depend on e.

Proof. Let T=prod_i m_i. Telescoping the exact path gives p_i-x_i=(r-1)/T_i, where T_i=prod_(j<i)m_j. Therefore B(gamma)=T/gcd(r-1,T) and

    v5(B(gamma))=max(0,W(gamma)-v5(r-1)).             (A2)

It follows that W(gamma)<=v5(r-1)+v5(B(gamma))<=t+L5(N). Substitute this K into the inherited root bound. If r is not 1 mod 5 then v5(r-1)=0. This proves (A1).

For a sequence r_j->infinity with B(gamma_j)<=N, the v5(r_j-1) cannot remain bounded along any subsequence by (A1), hence tends to infinity. The path five charge W(gamma_j) must also tend to infinity: otherwise a bounded-W subsequence contradicts the previous all-size root bound. The latter conclusion is NOT implied by (A2) alone.

### Corollary A: Fermat-packet escape for high dyadic a

In an actual (E), write a=2^k u, u odd, k>=3. The Fermat number F_k=2^(2^k)+1 divides 2^a+1. Since 2^k is a multiple of 4, F_k=2 mod 5. Thus at least one prime r|F_k is NOT 1 mod 5. Every such r is an ordinary true binary-source root in (E).

For every prime divisor r|F_k,

    r=1 mod 2^(k+2).                                   (A3)

Proof: ord_r(2)=2^(k+1), so 2^(k+1)|r-1. Since k>=2, r=1 mod 8, hence 2 has a square root modulo r. Such a square root has order 2^(k+2), establishing (A3) by Lagrange (the classical Fermat-factor congruence).

Combining (A1) at t=0 with (A3), for ANY full path gamma from such r,

    B(gamma)<=N  ==>  2^(k+2)+1 <= r < G_N(0).        (A4)

Consequently, for each fixed N>=2, if 2^(k+2)+1>=G_N(0), then ALL paths from ALL Fermat factors r that are not 1 mod 5 must have B(gamma)>N. This is uniform in e and the odd multiplier u of a. It does not bound k absent a uniform bound on B(gamma), and does not bound u even if k is fixed.

## Theorem B: arity-sensitive fork penalty

At any genuine vertex p with d>=2 distinct ordinary children q_1,...,q_d, write p+1=s prod_i q_i with s=2^h5^w>=2. Fix a common root-to-p path, with its exact positive rational state x (0<x<=1). Select ANY complete path below each child, and let D_i be the FULL root-to-leaf terminal denominator along that path. Then

    prod_i D_i >= s (p+1)^(d-1)/(1+x)^d
                >= ((p+1)/2)^(d-1).                    (B1)

For any two distinct children i,j,

    D_i D_j >= (p+1) s prod_(h not i,j)q_h/(1+x)^2
            >= ((p+1)/2) prod_(h not i,j)q_h.         (B2)

Proof. The multiplier on the row selecting q_i is m_i=(p+1)/q_i. The next state is x_i=(1+x)/m_i. The reduced denominator of x_i divides the terminal denominator D_i by the global persistence theorem, and x_i>=1/D_i. Thus m_i<=(1+x)D_i. Taking all products gives prod_i m_i=s(p+1)^(d-1), proving (B1), since 1+x<=2 and s>=2. Taking a pair gives m_i*m_j=(p+1)s prod_(h not i,j)q_h, proving (B2).

In particular, if each selected D_i<=N then p+1<=2 N^(d/(d-1))<=2N^2. Even stronger: if p+1>2N^2, at most ONE child admits any full path whose terminal denominator is <=N. This holds without bounding e, charged vertices, or depths. At a true root (x=1), D_i is divisible by m_i/2, providing an additional exact divisibility test.

## Relevance and limitations

The result gives an e-uniform obstruction for the high-dyadic Fermat packet and forces a growing fork to have expensive sibling paths. Neither supplies the required upper bound for any terminal denominator, and neither proves the two structural children of merged Left to Solve [PR #169273](https://github.com/lefttosolve2/open-math-agents/pull/169273). All-size fixed-e finiteness, the assigned absolute H2, and global Erdős #1052 remain OPEN. The two-source completion, arbitrarily growing side products and stable-short-order denominators are still unbounded. No worldwide priority is asserted; constituents of these deductions are credited to the cited earlier reports.

## Finite arithmetic regression

Run python3 check.py (Python standard library). It enumerates locally genuine complete prime trees, checks exact whole-path denominator and five valuations, sibling pair products, and sample Fermat factorizations; all checks pass. It is NOT an exhaustive search for E/H2 witnesses and cannot replace the universal paper proofs. See verification.json. External status: [Erdős #1052](https://www.erdosproblems.com/1052), [Formal Conjectures 1052.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean). Previous literature audit: [SOURCE_REVIEW](../global-denominator-finite-windows-20261209/SOURCE_REVIEW.md).