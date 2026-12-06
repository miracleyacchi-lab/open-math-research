# Independent review: cancellation packing at arbitrary Hamming radius

Reviewed 2026-12-06 JST by the literature-audit subagent. This is an independent mathematical review of the proposed Boolean-frontier extension of `research/Erdos1052/Reports/dual-residual-ratios-20261206/PROOF.md`. It is not a Lean verification, a proof of original H2, or a literature priority claim. No external publication or repository mutation was performed by this reviewer.

## Verdict

The general cut-gcd statement, the radius-s packing divisibility, and the resulting height inequality are valid under the displayed source-forest assumptions. The proof below does not invert any frontier prime. In particular, it covers a cancellation prime equal to one of the changed frontier primes.

One statement needs a small correction: the integer D_1 built from **reduced** numerator differences need not literally equal the raw lcm E of pairwise differences and sums. It divides E. For an actual independent source frontier, reduction removes only the two distinguished smooth primes, so gcd(t,D_1)=gcd(t,E); this is the equality relevant to the packing theorem.

## 1. Fixed notation and exact cut identities

Use the notation of the existing report. In particular beta,gamma are the two distinct primes 2 and 5, t=gamma^k-beta^d is positive, and gcd(t,beta*gamma)=1. Fix a cut A with complement I, smooth mass V_0=beta^h gamma^w, and root product R_0. Let p_1,...,p_r be distinct available roots, with r>=1.

For each root write p_i+1=m_i s_i, where m_i is supported on beta,gamma and s_i is the product of its ordinary children. For B subset of [r], put

    A_B = A union {p_i : i in B},
    mu_B = product_(i in B) m_i,
    F_B = product_(i in B) (p_i+1)/p_i.

These are the cuts in the Boolean subcube obtained by adding only the original available roots. Adding another original root does not change whether the remaining original roots are available.

The exact mass and root formulas give

    V_B = V_0/mu_B,
    R_B = R_0 product_(i in B) s_i/p_i,
    mu_B delta_B = V_0 - R_0 F_B.                    (1)

All quantities on the two sides of (1) are integers. In particular R_0 F_B is an integer because the distinct p_i in B divide R_0. Let

    g_B = gcd(u_B,delta_B).

The previously established identities imply g_B | t. Hence gcd(g_B,V_0)=1. Adjacent vertices B,C have gcd(g_B,g_C)=1. Empty complements, for which delta_B=0 and g_B=t, are allowed throughout.

## 2. General cut-gcd lemma without any denominator inversion

Take distinct B,C subset of [r]. Let U=B\C and W=C\B. Write the positive rational number F_B/F_C=F_U/F_W in lowest terms as a/b, with a,b positive coprime integers. Put Delta(U,W)=|a-b|.

Let z_B=mu_B delta_B and z_C=mu_C delta_C. From (1),

    b z_B - a z_C
      = b(V_0-R_0 F_B)-a(V_0-R_0 F_C)
      = (b-a)V_0,                                   (2)

because b F_B=a F_C exactly. Let h_BC=gcd(g_B,g_C). It divides z_B and z_C, so (2) gives h_BC | (a-b)V_0. But h_BC | t and gcd(t,V_0)=1. Therefore

    gcd(g_B,g_C) | Delta(U,W).                       (3)

This proof only multiplies integer identities. It never divides a congruence by p_i, R_0, a, or b. Thus no exception is needed when a prime ell dividing the proposed common gcd is itself one of the changed p_i. Indeed, if ell divides a or b, reducedness would make ell not divide a-b; (3) then shows that ell cannot divide both cancellation factors.

Reducedness is useful for making Delta smaller; it is not a hidden condition needed to justify (2).

## 3. Positivity of every included difference

If U and W are disjoint and U union W is nonempty, then F_U != F_W. Choose the largest odd prime p in their union. Suppose p is in U, interchanging U and W if necessary. Equality F_U=F_W would give

    product_U(p_i+1) product_W p_i
      = product_W(p_i+1) product_U p_i.

The right side is divisible by p. The left side is not: every p_i in W is smaller than p; p+1 is not divisible by p; and every smaller odd prime p_i has p_i+1<p. This is a contradiction.

Thus Delta(U,W) is a positive integer, and the lcm used next is well-defined. The argument uses that all ordinary frontier primes are odd, as holds here.

## 4. Arbitrary radius-s packing theorem

Fix an integer radius s with 1<=s<=r. Define

    D_s = lcm Delta(U,W),

where U,W range over disjoint subsets of [r] with

    1 <= |U|+|W| <= min(2s,r).

Reversing U,W repeats the same difference harmlessly. Define

    N = 2^r,
    B_s = sum_(j=0..s) binom(r,j),
    q_s = floor(N/B_s),
    c_s = gcd(t,D_s).

Then

    product_(B subset [r]) g_B
      divides t^q_s c_s^(N/2-q_s).                  (4)

### Proof prime by prime

Fix a prime ell dividing t. Put a_ell=v_ell(t) and b_ell=min(a_ell,v_ell(D_s)). For 1<=j<=a_ell let

    C_j = {B subset [r] : ell^j divides g_B}.

At every level j the adjacent-cut coprimality prevents C_j from containing an edge of the Boolean cube. A perfect matching in any one coordinate therefore shows |C_j|<=N/2.

If j>b_ell and j<=a_ell, then j>v_ell(D_s). Were two distinct points of C_j at Hamming distance <=2s, their symmetric difference would define a Delta included in D_s. By (3), ell^j would divide that Delta and hence D_s, a contradiction. Thus C_j has minimum Hamming distance at least 2s+1.

The Hamming balls of radius s around points in C_j are pairwise disjoint, since an intersection would make two centers have distance <=2s. Every such ball has exactly B_s points. Consequently |C_j|<=floor(N/B_s)=q_s.

Summing the valuation levels yields

    sum_B v_ell(g_B)
      = sum_(j=1..a_ell) |C_j|
      <= b_ell N/2 + (a_ell-b_ell) q_s
      = a_ell q_s + b_ell(N/2-q_s).

This is exactly the ell-adic valuation bound in (4). Every prime divisor of a g_B divides t, so applying it to all primes proves the integer divisibility.

The exponent N/2-q_s is nonnegative: B_s>=r+1>=2. No asymptotic argument or assumption on the sizes of D_s or t occurs.

### Boundary cases

* r=1,s=1: N=2,B_s=2,q_s=1,D_s=1. The result is the ordinary adjacent product bound g_empty g_{1} | t.
* s=r: B_s=N and q_s=1. At high valuation levels the support contains at most one vertex. The proof remains valid.
* 2s>=r: a support with minimum distance >=2s+1 has at most one point; the Hamming bound also gives q_s=1.
* t=1: every g_B=1 and the divisibility is trivial.

## 5. Comparison with the raw radius-one pair invariant

For two distinct odd roots p,q, the distance-one differences are 1. The two kinds of distance-two differences are

    Delta({p,q},empty)
      = (p+q+1)/gcd((p+1)(q+1),pq),

    Delta({p},{q})
      = |p-q|/gcd(p+1,q+1).

Therefore the reduced D_1 divides

    E = lcm_(i<j)(|p_i-p_j|,p_i+p_j+1),

but need not equal E as an integer. For instance, for independent intrinsic leaf roots p=3,q=7 the two reduced differences are 11 and 1, so D_1=11 whereas E=44. This is an arithmetic forest illustration, not a claim that this two-root configuration is an exact H2 solution.

For an actual source frontier, no root divides another root plus 1, since that would make it a child rather than an available root. Hence the gcd in the same-direction difference is 1. Also distinct source rows have no shared ordinary child, since an ordinary prime has total target valuation one. Thus gcd(p+1,q+1) is supported on beta,gamma. As gcd(t,beta*gamma)=1, reduction changes no t-primary valuation. It follows that

    gcd(t,D_1)=gcd(t,E)

in the exact source-forest setting. This equality of cancellation factors, rather than the literal integer equality D_1=E, is the correct specialization statement. The general theorem (4) does not require this specialization or these extra observations.

## 6. Height inequality

Let M=product_(i=1..r)m_i. Each original frontier root belongs to exactly N/2 subsets, so

    product_B V_B = V_0^N/M^(N/2).

The existing local inequality L_B>=t V_B/(2 gamma^k g_B), multiplied over all B and combined with (4), gives

    (product_B L_B)^(1/N)
      >= t^(1-q_s/N) V_0
         / [2 gamma^k sqrt(M) c_s^(1/2-q_s/N)].       (5)

Since M divides V_0, one may replace V_0/sqrt(M) on the right by the weaker sqrt(V_0). The displayed exact mass factor is preferable when the frontier multipliers are known.

For c_s=1, the exponent q_s/N decreases with larger packing balls, giving a dimension- and radius-dependent improvement over adjacent matching. For c_s=t, (4) becomes product_B g_B | t^(N/2), and (5) reduces exactly to the adjacent-matching geometric-mean bound.

## 7. Limits and reporting recommendation

This is a theorem for every finite frontier and every radius 1<=s<=r. Its content is a bound on repeated use of prime-power cancellation across the entire cut cube. It is not restricted to individual four-cut examples.

However increasing the radius is not automatically stronger: D_s is nondecreasing under divisibility, and c_s may grow while q_s decreases. One may validly use the strongest of the finitely many radius bounds and the separate all-pair-gcd diamond bound. No unconditional uniform smallness of c_s has been established here.

The theorem supplies a lower bound on ratio heights. Unrestricted large heights are not a contradiction. Neither this review nor (4)-(5) supplies an upper bound on a,e,X or proves original H2 or Erdős #1052. Finite regression is useful for implementation errors but is not the reason the arbitrary-r,s assertion holds; the proof is the exact valuation-level argument above.
