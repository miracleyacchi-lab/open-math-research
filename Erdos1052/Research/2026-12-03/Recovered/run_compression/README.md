# Erdős 1052 — constant-multiplier run compression for all parities

2026-12-03 JST. **Original H2 is not proved.** M = mathematical proof, C = executed regression, P = uncompiled Lean candidate, O = open. This report gives a new sufficient structural condition, allowing unbounded run lengths AND unbounded multipliers. It supplies an effective elementary version for bounded transfer and a non-effective version for arbitrary transfer. It does not establish the missing uniform structural bound.

## 0. Domain, provenance, and exact budgets

Unchanged official ID `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`; historical proof path and recovered displayed type in `target_from_log.txt`. Historical parent blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`; historical target blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623` at `2e097d213e8b7e4447bcde38f84bdfc2da48dc40`. The original source and checker are not present. Historical mathlib manifest revision `0df444a360eaa60ab8c11dca51a86af692955474` (reported v4.33.1). No GitHub communication, remote update, lease operation, or official submission. Prior local reports on the two exact forests, valuation skeleton, and pruning blocks are used, not recounted. Prior R2 bound on leaves/exceptional internal vertices is known from the saved conversation, but the complete prior proof is unavailable; novelty is relative to the accessible materials.

We work on the following exact-balance domain, inherited from the unitary perfect factorization in the previous reports:

    a,e positive integers, P finite set of distinct primes other than 2,5,
    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P} p.    (E)

A positive unitary-perfect n with the H2 support assumptions has this form: it cannot be odd, since then the valuation at 2 of the unitary divisor sum forces a single odd prime power, which cannot equal twice itself after adding 1. The factorization of the odd part is 5^e times a squarefree product, by H2. The parent-to-Lean bridge itself has not been recompiled. Every ordinary prime has exactly one supplier (the two source factors or an ordinary p+1); ordinary children of p are strictly less than p. Hence the complete source forests D2,D5 are disjoint and exhaust P. For each p, with ordinary children C(p), put

    p = m_p prod_{q in C(p)}q - 1,  m_p=2^h_p 5^t_p, h_p>=1,t_p>=0.
    H_i=sum_{D_i} h_p, W_i=sum_{D_i} t_p,
    c=v5(2^a+1), X=c+W2, Y=H5.

Since v2(5^e+1)=1, exact valuation balance gives H2+H5=a and X+W5=e. Write F(S)=prod_{p in S}(1+1/p). Telescoping yields

    F(D2)=2^H2 5^X/(2^a+1),
    F(D5)=2^(Y+1) 5^W5/(5^e+1),
    F(P)=2/[(1+2^-a)(1+5^-e)]<2.

The first inequality F(D2)>=1 forces X>=1; the two separate inequalities give 2^Y<5^X<2^(Y+1). Thus Y=floor(log2(5^X)), 2X<=Y<=a, X<=e, Y<3X. These facts apply without the additional parent congruence exclusions, so the results below hold for a larger exact-balance domain than H2. They do not weaken or replace the official target.

## 1. M — structural quantity and exact compression

A unary vertex has exactly one ordinary child. Partition the unary vertices into maximal consecutive upward runs with a CONSTANT multiplier m. Let

    R(D) = (# vertices in D with zero or at least two ordinary children)
           + (# maximal constant-multiplier unary runs in D).

A run of length ell contains ell ordinary vertices. The bottom child x is not one of those ell vertices. Replacing a subtree by its actual root value as a terminal preserves the child slot, and cannot increase R (the retained vertex itself is no longer active). Replacing an entire source root by its terminal removes its run/subtree; no new run is created. Retaining the leaf 3 in the anchor argument likewise does not increase R. The number of active vertices is NOT assumed bounded. In particular one very long run of multiplier 8 contributes just one to the second count, regardless of its length. We do not assert that such a run occurs in actual H2; primality remains a separate restriction. This is a different, more permissive structural cap than counting each exceptional internal vertex separately.

If x_{j+1}=m*x_j-1 for ell steps, exactly

    x_ell = m^ell*x_0 - (m^ell-1)/(m-1)
          = m^ell*x_0 - m^ell/(m-1) + 1/(m-1).                 (1)

For a prime d, suppose all output vertices of this run are primes DIFFERENT from d. If d divides m-1 then x_j=x_0-j modulo d, so among the first d output vertices one is divisible by d, impossible. Thus

    ell >= d  ==>  gcd(d,m-1)=1.                             (2)

This applies even if the bottom input x_0 is d itself. When retaining d, no active output is d. Choose a fixed integer threshold L>=max(2,d). Expand each shorter run vertex by vertex, and replace each longer run by (1). Expand all non-unary vertices using their defining formula. Keep individual signed summands indexed, without collecting or cancelling equal values.

If R(D)<=K, there are at most K long runs, and at most dK non-unary plus short-run active vertices when L=d (or at most LK for general L). Each expanded ordinary vertex contributes at most twice the product of its child term counts; each compressed run increases term count from A to A+2<=3A. Thus the number of raw terms is at most 2^(LK)3^K. Every raw term is a signed monomial in actual multipliers, source scalar, and retained terminal label, divided by a product of DISTINCT indexed denominators m_i-1 from long runs. A raw term uses a particular denominator at most once. Its numerator has absolute value at most the top mass T = source scalar times all active multipliers times retained labels. This holds by induction because (1) chooses either m^ell times a child term, or one of the two constant terms with numerator at most m^ell. More precisely a term obtained by cutting an uncompressed source root r at its -1 has numerator at most T/M_r, where M_r is that root subtree's top mass. Telescoping gives

    T=(b^E+1) F(active vertices) < 2(b^E+1) <= 3 b^E,
    M_r=r F(active vertices in its subtree) >= r.             (3)

Here b=2,E=a or b=5,E=e. Retained terminal values are included in the mass. Every numerator factor is accounted for by its tree slot; no product is counted twice. All m_i>=2.

Multiply the source equality by D=prod_{long runs}(m_i-1) and expand every unused denominator factor as m_i-1, keeping the two indexed monomials. This cancels every denominator. Expand D in both source terms -b^E D and -D as well. The resulting integer zero sum has at most

    J(K,L) = 2^((L+1)K) 3^K + 2^(K+1)                       (4)

nonzero indexed signed terms. It consists of forest terms, source type I (signed b^E prod_{i in I}m_i), and source type II (signed prod_{i in I}m_i). All terms are S-units for the fixed prime set {2,5} together with any retained FIXED terminal prime. In particular there is no need to bound prime factors of m_i-1. We only include those primes if deliberately leaving fixed denominators un-cleared in Section 3.

## 2. M — common-divisor case, arbitrary multiplier sizes and run lengths

We use the following consequence of Evertse–Schlickewei–Schmidt (ESS), Ann. of Math. 155 (2002), 807–836, DOI 10.2307/3062133. For a fixed finite prime set S and a fixed maximum number J of terms, in any nondegenerate signed S-unit zero sum, ratios of its terms belong to a finite set. Divide by one term and apply ESS to the remaining n<=J-1 variables in a finite-rank subgroup of (Q*)^n. A relation is nondegenerate if it has no nonempty proper vanishing indexed subcollection. In particular there is a uniform positive lower bound delta for absolute ratios, and a uniform bound on absolute b-adic valuations of ratios, for b=2 or 5. ESS gives finiteness, not a numerical bound on heights used here.

Every finite indexed zero sum of nonzero terms partitions into nondegenerate blocks: choose a minimal nonempty vanishing subcollection, remove it, and repeat. This handles actual degeneracy and duplicate values without assuming that the expanded forest relation is nondegenerate as a whole.

Suppose a fixed prime d not dividing b divides EVERY forest term after clearing the denominators. This is true when d divides the source scalar or d is retained as a source-root terminal, with L>=d as in (2). In these cases d does not divide D. If no block contains both source types, sum ALL blocks containing type I terms. Their total is zero, they contain all type I terms and no type II terms, and their forest contributions are divisible by d. This implies d|b^E D, impossible. So at least one block contains a term of each source type.

The valuation at b of their ratio has magnitude at least

    E - sum_{compressed runs i} v_b(m_i) >= E - E/L >= E/2.  (5)

The budget is H2<=a for b=2 and W5<=e for b=5. A run of length ell>=L consumes ell times v_b(m_i), so the unweighted sum over compressed runs is at most E/L. This is why unbounded m_i cannot offset an unbounded source exponent inside the ratio. ESS with the fixed prime set and J(K,L) bounds (5), hence E is uniformly bounded for fixed K,d.

Applications to E:
- Five source: always d=2 from the source scalar 2, b=5; no assumption on X or on the binary forest. Thus R(D5) bounded implies e bounded and consequently X<=e bounded.
- Binary source, a=2 mod4: d=5 divides the source scalar 5^c. No assumption on X or e.
- Binary source, a odd: 3 is a source root since 3|2^a+1. Retain 3 as a terminal. All forest terms have factor 3, so d=3. No assumption on X or e.
- Binary source with any fixed retained ordinary root r: d=r; this gives the last step of the remaining parity case.

## 3. M — 4|a: obtain a FIXED anchor without assuming bounded multiplier alphabet

For 4|a, 2^a+1 is 2 modulo 3 and 2 modulo 5. Its ordinary root product therefore has a root r=2 modulo 3. Such a root supplies 3 via r+1, so uniqueness of ordinary supply gives exactly one such r. The prime 3 is its direct ordinary child and is a leaf. This is inherited from the valuation-skeleton/pruning reports. Retain 3 as a scalar terminal; r itself is a source root and is uncompressed for L=3: if unary its only child is 3, and this run has just one active vertex; otherwise it is non-unary. Its expansion is m_r*3*product(other child expansions)-1. Terms not cut at r have factor 3.

Suppose for contradiction there is a sequence a_j->infinity in this branch with R(D2_j)<=K. Compress runs of length at least 3. Pass to a subsequence with a fixed number of compressed runs, order their multipliers, then pass to further subsequences so each multiplier position is either constant or tends to infinity. This uses only the finite number of positions, not a bound on their lengths or labels. Let I_var consist of the latter positions and put

    M_j=prod_{i in I_var}m_{i,j},
    D_j=prod_{i in I_var}(m_{i,j}-1).

An empty product is 1. Multiply the forest equality ONLY by D_j and expand its unused variable factors and both source expressions. Leave the constant denominators as rational coefficients. All terms are now S-units for one FIXED finite set S={2,3,5} plus the prime factors of the finitely many constant denominators. Their number is at most J(K,3). By (2), none of those denominators is divisible by 3, and D_j is coprime to 3. Thus every term lies in the localization of Z at 3 (rational with denominator coprime to 3); reduction modulo 3 is valid there. This separation of fixed and escaping denominators is ESSENTIAL. Applying ESS directly to arbitrary denominators m_i-1 would not fix the prime set.

There is exactly one distinguished source term

    z_j = -2^a_j * M_j,

obtained by selecting m_i in every variable factor of type I. Each other type I term has ratio in absolute value to z_j at most 1/min_{i in I_var}m_{i,j} ->0, if there are any; each type II term has ratio at most 2^-a_j ->0. All terms in the nondegenerate block containing z_j have ratios bounded below in absolute value by the same delta>0 from ESS. Hence for all sufficiently large j no other source term belongs to this block. The distinguished term is nonzero modulo 3 (all m_i are 2,5-smooth). Its block must therefore contain a forest term nonzero modulo 3. By the expansion of r and denominator coprimality, that term MUST be cut at r. Every forest term after multiplication and expansion of D_j is bounded in magnitude by M_j times the corresponding raw numerator bound: unused variable denominator factors expand into monomials of magnitude <=M_j, and constant denominator factors are >=1. Consequently a term cut at r has absolute value <= M_j T_j/M_{r,j}. By (3),

    delta <= |cut term| / (2^a_j M_j) <= 3/r_j.

So r_j<=3/delta uniformly along this subsequence. Pass to a subsequence on which r is fixed; retain that whole source-root subtree and apply Section 2 with d=r. This bounds a_j, contradiction.

Thus the high-dyadic branch is closed within the fixed-R(D2) class, with NO fixed alphabet of multipliers, no bound on run lengths, no bound on X and no bound on the other source forest. The argument would fail if we simply treated all m_i-1 as belonging to a fixed prime set, or if we assumed the whole zero sum was nondegenerate. Both issues are explicitly handled above.

## 4. M — all-parity theorem and exact status

For every integer K there are finite constants A(K), E(K) such that every exact balance (E) satisfies

    R(D2)<=K  ==>  a<=A(K),
    R(D5)<=K  ==>  e<=E(K).                                  (6)

First assertion: the two branches in Section 2 plus Section 3; if unbounded choose a divergent sequence and a fixed parity branch. Second assertion: Section 2. The conclusions require no upper bound on X, individual multipliers, lengths of constant runs, ordinary prime sizes, or the size of the other source. The constants in (6) are non-effective via the cited theorem. They are not the explicit cap in Section 5.

If a bounded, R(D2)<=|D2|<=H2<=a, so the exact H2 uniform-bound question is equivalent to uniform boundedness of this new specific run complexity. If a bounded, X bounded as well, and R(D5)<=|D5|<=Y<3X, so (6) also bounds e. The prior result with bounded leaves and number of exceptional internal vertices (counting multiplier !=2) leads to a bounded run count: branching vertices are at most the number of leaves minus roots, and each exceptional unary vertex or branch can interrupt only finitely many runs of multiplier 2. The present condition instead counts each entire same-multiplier run once, including for m!=2. We do not claim that the two classes are strictly different on actual H2 solutions; that is not established. The complete earlier R2 proof and remote ledger are unavailable; no claim of full historical novelty or duplication-free declaration count.

Bounded X: if a_j diverges, R(D2_j) necessarily diverges, even if all 5-valuations remain bounded; R(D5_j) is bounded by 3X. Unbounded X: a>=2X and e>=X imply both R(D2) and R(D5) tend to infinity along a divergent-transfer sequence. These are necessary residuals, not an unconditional bound. In particular the exact budgets alone do not give an upper bound on run count: a relaxed unary chain alternating multipliers 2 and 8 has arbitrarily many runs with zero five-charge; this is only an arithmetic tree, not claimed to consist of primes or satisfy (E). No proof was found that primality and the full source equations exclude such arbitrary run complexity or an equivalent obstruction. No progress percentage increased.

## 5. M — effective elementary cap when X<=X0 (no ESS needed for this subcase)

This is useful for Lean because it avoids requiring the very deep S-unit theorem in the bounded-transfer part. The cap is intentionally huge. Define bitlen(n)=floor(log2 n)+1 for n>=1, and for positive J,C define

    Rgap(J,C)=(J-1) bitlen(J*C), Qgap(J,C)=C*2^Rgap(J,C).

Elementary gap lemma: in a nondegenerate integer zero sum with at most J terms z_i=c_i b^u_i (b>=2 integer, u_i>=0, 1<=|c_i|<=C), sort by u_i. A gap u_(i+1)-u_i>=bitlen(J*C) would make the lower partial sum of absolute magnitude <=J*C*b^u_i<b^u_(i+1); the upper part is divisible by b^u_(i+1). The lower sum is then a multiple of b^u_(i+1) with absolute value strictly smaller, hence zero, contradiction. Thus max u-min u<=Rgap(J,C); any pairwise absolute ratio is >=1/(C*b^Rgap(J,C)). For b prime, use the actual b-adic exponents after removing b factors from the coefficients. This is a paper proof for arbitrary exponents and block lengths, not a finite test.

Fix X0>=1 and R(D2)<=K. All binary expansion numerators use at most X0 units of 5-valuation (including the binary source scalar). After clearing long-run denominators and expanding unused factors, at most another X0 units occur, because the sum of t-values of the unweighted long-run multipliers is no larger than the original sum. Thus if a fixed ordinary terminal q is retained, every resulting term is c_i*2^u_i with odd coefficient of magnitude <=q*5^(2X0) (replace q by 1 if there is no retained terminal). When some small denominators are cleared by multiplying the entire relation by their product, without expanding those factors, that product contributes an additional multiplicative coefficient bound.

In the high-dyadic branch use the retained 3 and L=3. Set J=J(K,3), B_0=1 and recursively for i=0,...,K define

    C_i=3*5^(2X0)*B_i^K,
    Q_i=Qgap(J,C_i),
    B_(i+1)=max(B_i+1,Q_i+1).

There are at most K compressed multipliers, so at least one of the K+1 disjoint intervals (B_i,B_(i+1)] contains none of them. For such i split the multipliers into small (<=B_i) and large (>B_(i+1)). Let D_s be the product of the small denominators (<=B_i^K), D_l the product of large denominators, M the product of large multipliers. Clear D_s as an integer coefficient, without expanding it; clear and expand D_l as in Section 3. Every integer term now has odd coefficient bounded by C_i. In fact any surviving small denominator divides D_s as an indexed product, and D_s is odd. The additional 5 weights from expanded large factors are at most X0. D_s is coprime to 3 by (2). The number of terms is <=J.

If 2^a<=Q_i, a<=bitlen(Q_i). Otherwise the distinguished term -2^a D_s M is isolated from all other source terms in its nondegenerate block: other type I terms have ratio <=1/min large m<1/Q_i, other type II terms ratio <=2^-a<1/Q_i. This follows from the elementary gap lemma, not ESS. The empty large set is harmless. The same mod-3 argument forces a cut at r, now of magnitude <=D_s M T/r, so r<=3Q_i. Therefore either a is already bounded, or r is bounded by a fixed explicit number.

Set

    Q_* = max_{0<=i<=K} Q_i,
    d_* = max(5,3Q_*),
    J_* = J(K,d_*), C_* = d_* * 5^(2X0).

Use threshold L=d_* for the scalar-case compression in all parities, retaining 3 for odd a and the now bounded r for the high-dyadic branch when needed. For a=2 mod4 the divisor is 5. Every compressed denominator is coprime to the relevant divisor d by (2), since L>=d. Now clear ALL denominators, expand into indexed monomials, and apply the aggregate block argument of Section 2 (elementary). All coefficients are bounded by C_* after removing powers of 2, and the valuation difference of the two selected source terms is >=a/2 by (5). The gap lemma bounds this difference by Rgap(J_*,C_*). We have proved the explicit upper bound

    a <= max(bitlen(Q_*), 2 Rgap(J_*,C_*)).                 (7)

Every operation defining (7) is integer arithmetic on fixed K,X0. Its size makes direct numerical evaluation unnecessary. The proof does NOT assume any bound on m or ell and is fully elementary. It requires BOTH the bound on binary run complexity and the bound on X. It does not bound X in general. For arbitrary X use the qualitative (6).

For completeness the previously known fixed-X => fixed-e implication also has an elementary version by the same argument: |D5|<=Y<3X, so R(D5)<=3X0. Use d=2,L=2, clear all denominators, work in base 5 in the gap lemma. All coefficients after removing 5 powers have magnitude <=2^(2(3X0+1)) because total binary weight including source scalar is Y+1 and clearing adds at most another Y. Equation (5) gives e/2 as lower bound on the selected valuation difference. Thus e<=2 Rgap(J(3X0,2),2^(2(3X0+1))). This re-establishes the fixed-transfer implication in this proof, not a claimed new independent unconditional theorem.

## 6. C/P/O — regressions, formalization, limitations

Run `bash RUN.sh`. Standard-library Python only. `audit.py` uses rational indexed expansions and recurrence evaluation; `verify.py` uses an integer numerator recursion with product denominator, independently computes residues by geometric sums, and factors the ratio controls. `anchor_audit.py` locally clears denominator factors before multiplying root expansions; `anchor_verify.py` instead multiplies raw terms with denominator masks and expands the remaining factors globally. Their exact results agree, including 540 relaxed tree cases / 3,204 indexed terms; 21,660 modular runs (16,777 forced-zero checks); 6,720 exponent-gap algebra controls; 3,240 relaxed anchored forests / 162,000 indexed terms (81,000 noncut, 81,000 cut); 7,290 source monomials; 11,074 constructed exact zero sums (9,780 nondegenerate and 142 beyond the loose gap-range bound, all degenerate). These samples do not enumerate real H2 solutions. Anchor cases are deliberately relaxed trees; they test the algebra even with possible composite labels and do not claim prime-supply feasibility. Three already known balances (a,e)=(2,1),(6,1),(18,4) were checked by exact source-tree reconstruction, budget identities, and both compression implementations; all are outside H2 and are sanity checks only. See known_balance.json. In particular no new exact H2 solution was obtained. The elementary gap lemma and the two fixed-run-complexity implications are paper arguments, not consequences of finite regression counts.

`RunCompressionArithmetic.lean` has seven auxiliary candidates for the affine formula, modular iteration, hit of a residue, small divisible integer, gap contradiction, exponent separation and anchor inequality. No formal forest expansion, minimal block partition theorem, ESS theorem, or full explicit cap integration is yet verified in Lean. No new axioms or proof placeholders were inserted. `environment.log` records tool discovery: Lean/Lake/Elan and authenticated parent/checker are unavailable here. No compilation, no official checker, no axiom audit; new kernel-accepted declarations = 0. This file is NOT the official one-file H2 submission. The exact parent type is only the prior recovered display; see UCRT64.md for offline checks.

Next priority: derive a uniform bound on the run complexity or a genuinely unconditional substitute using the simultaneous source equations and unique prime supply. In bounded transfer, the elementary result identifies a precise obstacle (many changes/non-unary vertices) without needing any additional S-unit formalization. In unbounded transfer, both sources must have unbounded run complexity. Proving just more lower bounds on these quantities does not close H2. No finite congruence sweep, no expansion of the prior finite search region, no claim of general resolution or increased completion percentage. The remaining mathematical obligation is not discharged by the reduction (6).

Sources: preceding local `erdos1052_pruning_blocks_20261203.zip` for exact indexed expansions and the retained-3/retained-r strategy; preceding local `erdos1052_valuation_skeleton_20261203.zip` for the actual anchor; `erdos1052_persistent_core_20261203.zip` for exact two-source normalization and bounded-X residual. Evertse, Schlickewei, Schmidt, *Linear equations in variables which lie in a multiplicative group*, Ann. of Math. 155 (2002), 807–836, https://annals.math.princeton.edu/2002/155-3/p04 ; DOI 10.2307/3062133. Its abstract was checked during this run. The elementary bounded-X theorem does not rely on ESS. No remote GitHub source was retrieved or written.
