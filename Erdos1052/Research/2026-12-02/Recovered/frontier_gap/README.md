# Erdős 1052 — frontier-sensitive tails and simultaneous exponent caps (2026-12-02)

M = paper proof; C = exact arithmetic regression; P = uncompiled Lean candidate; O = open. Original H2 remains O. No new kernel acceptance and no claimed increase in completion percentage. This is a different approach from enlarging the finite multiplier alphabet. It removes arbitrary restrictions on multiplier, branching, depth and counts from the tail estimate; it does not prove the final gap condition for every original H2 solution.

## Provenance and recovery

The shared research index and ledger were fetched at the beginning. Index blob 9f2b67a992aa5ffe9f874c499fa78db58c0702fc; initial ledger content was retrieved, but its SHA was not retained in the truncated tool output. Follow-up reads (including source_count_matveev_20261201) returned 429, so do not claim exhaustive novelty comparison or a fresh parent/PR check. Use the pinned exact H2 definition at integration 2e097d213e8b7e4447bcde38f84bdfc2da48dc40, target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. In particular K05/K06 exact complete two-source forest and unique supply, K13 a>=14, K25 uniform tail, K29/30 prefix/root-product and boundary results are inherited. Prior analogous prefix arithmetic is not counted as a new theorem merely because it is restated. The novel part of this report is the explicit frontier/leaf tail estimate and its application to the exact total-target discretization, including the unconditional 19-leaf count at B=65536. Historical priority beyond the records accessible here is not asserted.

Local previous ZIP manifests rechecked: affine_source_cap 9, charged_prefix 8, mixed_tree_cap 19, quotient_descent 9, root_core_packet_cap 7, triple_quotient 9 entries matched, zero failures. These are old files, not new proof or calculation counts. Previous pending ledger/index updates are not silently treated as published.

## M1. Complete forest and cutoff

Let P be the distinct ordinary primes other than 2,5 in a positive exact balance (E):

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1)5^e prod_{p in P}p.

Each p+1 has the complete factorization 2^h 5^t times the product of its ordinary children, h>=1, t>=0. Each ordinary prime has exactly one supplier (source or parent), and a child q is strictly smaller than p. The two source forests D2,D5 partition P. Define X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h=floor(log2(5^X)), so 1<=X<=e and Y<=a. Define F(P)=prod(1+1/p)=2/((1+2^-a)(1+5^-e)).

For integer B>=3, let S={p in P:p<=B}, a descendant-closed prefix. Its frontier roots are those with no parent in S. Let r be their count, R their product, H=sum_S h and W=sum_S t, N=2^H5^W. Telescoping gives F_B=N/R. Empty products are 1 and the empty frontier has r=0. All these definitions can also be applied to one complete source forest separately, or to the union of separate cutoffs in the two forests.

## M2. Frontier-sensitive tail

For each internal vertex outside S select one of its children. The selected links inside the outside set form disjoint upward paths covering all outside vertices: uniqueness of supply gives indegree at most one in the upward direction and the selection gives at most one predecessor. Each path starts at an actual leaf outside S, or at a vertex whose selected child is a frontier root of S. Such low children are distinct, so there are at most r anchored paths. Along any upward edge p->q we have q>=2p-1, since q+1 is a multiple of 2p. Thus a path starting at p0 has reciprocal sum <=2/(p0-1). For an anchored path p0>B, this is <=2/B. For an actual leaf p0=2^h5^t-1>B, p0>=3, it is <=4/(p0+1).

Define k=floor(log_5(B+1)), and for 0<=t<=k let h_t be the least positive integer with 2^h_t*5^t>B+1. Then the exact geometric sum over all smooth pairs with 2^h*5^t>B+1 is

    G(B) = sum_{t=0}^k 2/(2^h_t*5^t) + 1/(4*5^k).

No primality is imposed in this geometric majorant. Consequently

    sum_{p>B} 1/p <= U*(B,r) := 2r/B+4G(B)
                      <= U(B,r) := 2r/B + (8(k+1)+5)/(B+1).

The last inequality uses each t<=k summand <2/(B+1), and 1/(4*5^k)<5/(4(B+1)). Every actual outside prime is included; there is no depth/label/root/leaf bound on the whole forest. For fixed B, r itself is bounded by the number of possible actual leaves <=B: every component of the descendant-closed prefix has at least one distinct actual leaf. In particular r<=L_smooth(B), the finite count of ordinary primes 2^h5^t-1<=B.

Since F(P)<2, the product union bound gives F(P)-F_B <=2 sum_{p>B}1/p <=2U*. Independent cutoffs B2,B5 give the sum of the corresponding U* values. This sharpens the old K25 cutoff tail in favorable cases rather than replacing it everywhere: take the minimum of valid bounds.

For a single forest with remaining total five-valuation budget J, at most J outside leaves have t>0; each contributes at most 2/B for its path. Pure leaves contribute at most 8/(B+1) by the dyadic geometric sum. Hence another bound is

    U_X(B,r,J) = 2(r+J)/B+8/(B+1).

For D2, J=X-v5(2^a+1)-sum_{D2 intersect S}t>=0. The minimum of U*, U_X and inherited bounds is valid.

## M3. Direct a cap without fixing e or X

Let T_e=2*5^e/(5^e+1) and d=2R-N>0. Then F(P)=T_e/(1+2^-a) and F_B<T_e. Let e_min be the least integer j>=41 with d*5^j>N. The exact H2 exponent e satisfies e>=e_min. Thus

    T_e-F_B >= g := 2*5^e_min/(5^e_min+1)-N/R > 0.

This ignores additional excluded congruence classes of e, safely. A weaker bound requiring no search is obtained with u=d*5^e-N>=1:

    T_e-F_B = u/[R(5^e+1)] = d*u/[R(u+2R)] >= d/[R(2R+1)].

The exact target correction is T_e-F(P)=T_e/(2^a+1). Therefore for any valid tail bound U, if delta=g-2U>0 then

    2^a+1 <= T_e/delta < 2/delta.

In particular a has an explicit upper bound, uniform over all e>=41, all X and all possible high-prime completions of the given prefix. The weaker d/[R(2R+1)] can replace g. Example sufficient gap condition 2U<=d/[2R(2R+1)] gives 2^a<4R(2R+1)/d. No claim that every solution has a cutoff satisfying such a gap condition uniformly.

## M4. Transfer cap and the two divergent regimes

For eta=2-F_B-2U>0, use the exact abundance to obtain

    eta <= 2-F(P) <= 2(2^-a+5^-e) < 6*5^-X.

Here 2^-a<=2^-Y<2*5^-X, since Y=floor(log2(5^X)), and e>=X. Hence 5^X<6/eta. This is a direct upper bound on X without assuming X bounded. If a_j->infty, X_j->infty, then no fixed stabilized prefix can have eta>0. More strongly, a stabilized prefix with delta>0 excludes both regimes. Stabilization is by a subsequence of finite prefix choices at each cutoff.

For bounded X, pass to a subsequence with constant X. The inherited five-source theorem already bounds e in terms of X; this is not a new result. For D2 alone, T_X=5^X/2^Y and F(D2)=T_X/(1+2^-a). For a D2 prefix with ratio N2/R2, let g2=T_X-N2/R2>0, whose exact numerator over 2^Y R2 is 5^X R2-2^Y N2>=1. If delta2=g2-2*min(U*,U_X)>0 then 2^a+1<=T_X/delta2, hence 2^a<2/delta2. Therefore every surviving bounded-X divergent subsequence must fail this test at every stabilized cutoff. The remaining multipath/branching/infinite-leaf possibilities are not ruled out. For unbounded X, the simultaneous exact source compatibility of prefixes with small eta remains open. The sufficient gap test is not a proof that it occurs uniformly. A finite covering certificate proving delta>0 at a fixed cutoff (or at one of finitely many cutoffs) for every admissible prefix would prove H2, but no such complete certificate was obtained.

## M/C5. Whole-region exclusion with no root-count assumption

Set B=65536. Two independent enumerations (smooth exponent pairs and trial-factorization of each odd candidate) give exactly 19 possible ordinary leaf primes:

    3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,
    12799,20479,31249,49999,51199.

Thus every complete prefix has r<=19, regardless of number or size of higher vertices. Exact geometric calculation gives G=155473/1024000000. Therefore for all actual prefixes at B,

    F(P)-F_B <= 4*19/65536 + 8*G = D=607821/256000000.

Put Theta=2*5^41/(5^41+1)-D-1/8192. Since e>=41, F_B<=Theta implies delta>=1/8192, hence a<=13, contradicting inherited K13 a>=14. This excludes the entire region of possible low prefixes with F_B<=Theta (approximately 1.99750362890625). It does not classify all prefixes. For the smaller threshold F0=32768000/16410277, we get the stronger uniform a<=11 and X<=5, even without knowing r. If the actual frontier has r=4 and the prefix ratio is F0, the looser U still gives a<=10 and X<=5; earlier K25 tail at m=16 was 291/16384, insufficient for this gap. These are upper-bound applications, not new lower-bound-only searches. F0 is the low-support product of the known solution outside H2 with a=18,e=4; it is not assumed to be the whole H2 support.

Limitation witness: P0={3,7,11,13,19,37,79,109,157,313}; add the disjoint smooth leaves 1249 and 1279. The resulting finite relaxed ordinary support is closed under ordinary children, with unique supply among its nodes. Its ratio is 52428800000000/26214941609467, between Theta and 2. It is NOT an H2 solution, and we have not assigned its roots to the two exact sources. Local closure alone cannot imply F_B<=Theta. Future work must use the source order and full source-product equalities in precisely this near-2 region, not simply enlarge the cutoff or the multiplier list.

## C/P/O. Verification

Run `bash RUN.sh` (Python 3.10+, standard library). Main regression generated 241 genuine finite prime forests (including one known-solution support), 11455 cutoffs, 52739 selected paths (20780 anchored, 31959 actual-leaf), 75516 discrete target gaps, 267887 exact-a arithmetic controls, 57 transfer and 57 binary gap controls. Independent verifier reconstructs complete factorization and unique supply; all 241 forests and 11455 cutoffs agree, 2785 factorizations, independent grid-tail checks, independent integer cross-products for 75516/267887 cases. Independent candidate enumeration 32767 odd integers at B=65536, with 5 excluded from actual test. Standalone cutoff_certificate.py verifies exact leaf list, rational constants, both exponent caps and relaxed witness. These are finite regression checks and an exact finite leaf count, not an exhaustive H2 proof. Numeric cutoffs in the random regression generator impose no cutoff on the universal inequalities.

FrontierGap.lean is an uncompiled arithmetic candidate (two statements, not the H2 proof, no sorry/new axioms). No lean/lake executable here, no kernel acceptance and no axiom audit. Old K counts unchanged. Original H2 and both R2 children remain open. No official assignment/lease/beat/note/submission or automation frequency changed.
