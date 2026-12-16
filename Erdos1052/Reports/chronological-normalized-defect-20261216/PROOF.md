# Chronological normalized defects and delayed-parent obstruction (2026-12-16 JST)

M: paper proofs using the Evertse–Schlickewei–Schmidt S-unit theorem. C: exact arithmetic regressions of the identities only. O: original H2 and both R2 children remain open. No Lean/kernel verification or official submission. This is an alternative to bounding leaf counts or comparing exponent divisibility. It permits an arbitrary number of intervening vertices, leaves, branches, and arbitrary multipliers. Scoped prior-art review, not a worldwide novelty assertion.

## 1. Exact prefix coordinates

Fix distinct primes b,q. Ordinary labels are distinct primes outside {b,q}; each has at most one ordinary supplier, all children smaller. Each row is p+1=b^h q^w J, with J the product of its distinct children, h,w>=0 and multiplier >=2. Insert all vertices in increasing-label order. At cut j let R_j be the product of current roots, H_j,W_j cumulative own/foreign exponents. Fix integers K,L>=0 with W_j<=K. Define

    z_j = q^(K-W_j) R_j - b^(L+H_j).

Assume positive z at the cuts used below. On inserting p=mJ-1, with m=b^h q^w and old root product R=JU, the new product is pU. Direct cancellation gives the exact update

    z_new = b^h z_old - q^(K-W_new) U.                 (1)

In an actual single-five UPN n=2^a 5^e prod ordinary p, each ordinary prime has unique supply of multiplicity one, by the balance identity. Complete forests D2,D5 are disjoint. Set c=v5(2^a+1), X=c+sum_D2 v5(p+1), Y=sum_D5 v2(p+1). Cancellation gives

    (1+2^(-a)) F2 = 5^X/2^Y,
    (1+5^(-e)) F5 = 2^(Y+1)/5^X,
    X>=1, Y=floor(X log_2 5), X<=e, Y<=a.

Use (b,q,K,L)=(2,5,X,Y) for D2 and (5,2,Y+1,X) for D5, with own and foreign charges oriented accordingly. Prefix abundance b^H q^W/R is <= full forest abundance, strictly below q^K/b^L. Hence all z_j are positive integers. At the full forest the exact root products and charge totals give z_N=1 on BOTH sides: on binary side 5^c*((2^a+1)/5^c)-2^a=1; on five side 2*((5^e+1)/2)-5^e=1. This needs neither parity restrictions nor comparable exponents, and all original H2 filters may be retained.

## 2. Fixed-rank leading-term lemma

In a sequence of homogeneous relations with a fixed finite number of nonzero rational terms in a fixed finitely generated multiplicative group (adjoin -1 and fixed coefficient primes), suppose exactly two terms dominate all others in absolute value, with opposite signs and ratio of magnitudes tending to 1. Then on an infinite subsequence those two terms cancel EXACTLY. Indeed partition each relation into minimal nonempty zero-sum blocks and thin to a fixed partition. The dominant terms must be in the same block: the sum of all other terms is o(the dominant magnitude). Divide that block by one of the dominant terms. ESS Theorem 1.1 gives finitely many nondegenerate ratio tuples, since minimality excludes a proper zero subsum. The dominant ratio tends to 1, so after thinning it is exactly 1. The same theorem gives finiteness of nondegenerate S-unit tuples for a fixed nonzero inhomogeneous constant. These uses do not assume independence of exponents or bounded heights. Zero terms are omitted before taking a partition.

## 3. Uniform normalized delayed-parent theorem

For every fixed b,q and integer B>=1 there is a finite threshold C_*(b,q,B) with the following property. In ANY finite forest as in section 1, choose a vertex p created at step i and consumed as the SOLE child of its ordinary parent at step j>=i+2. Intervening steps are arbitrary and leave p an active root. If

    b^(L+H_(i-1)) > C_*(b,q,B),

then at least one of z_(i-1), z_i, z_(j-1), z_j, when all are positive, exceeds B. No bound on K,L, the size or shape of the forest, intervening charges, or the child count at creation of p. The threshold is uniform over all forests; no numerical value is claimed.

Proof by contradiction: take a sequence of instances with M=b^(L+H_(i-1))->infinity and all four defects in [1,B]. Thin to fixed positive d0,d1,d2,d3 respectively. Let mu=b^(h_i), nu=b^(h_j), C=M mu, P=b^(H_(j-1)-H_i), Q=q^(W_(j-1)-W_i), ell=q^(w_j). Then P,Q>=1 and PQ>=2 because at least one intervening multiplier >=2. Write the current root product just after i as pU, just before j as pV. Put A1=q^(K-W_i), A2=A1/Q, A3=A2/ell. By (1),

    B1=A1 U=mu d0-d1>0,  B2=A3 V=nu d2-d3>0.
    A1 p U=C+d1,         A2 p V=P C+d2.
    ell B2/B1=(P C+d2)/(C+d1).                       (2)
    C(ell B2-P B1)=d2 B1-d1 ell B2.                  (3)

The exact equality ell B2=P B1 is impossible: it implies V=PQ U, whereas U,V are coprime to bq and PQ>1 is b,q-smooth.

If P is bounded, (2) implies ell B2=O(B1); B1<=B mu. Divide (3) by C=M mu. Its integer left bracket tends to 0, hence vanishes eventually, contradiction. This includes P=1 (zero intervening own charge).

Otherwise thin to P->infinity. Then ell B2/(P B1)->1. For mu bounded, thin to constant B1 and put T1=B1; for mu->infinity put T1=mu d0. For nu bounded thin to constant B2 and put T2=B2; for nu->infinity put T2=nu d2. In all cases B1/T1->1 and B2/T2->1. Expand (3) using B1=T1 or T1-d1 and B2=T2 or T2-d3 as applicable. The two leading terms are C ell T2 and -C P T1. All others are o(C P T1): replacement terms lose a factor tending to infinity when the replacement is needed, and the right side loses the factor C. Each term is a fixed rational coefficient times a b,q-unit; there are at most eight terms. The lemma of section 2 yields

    ell T2 = P T1                                           (4)

exactly on an infinite subsequence. Since T1,T2 are fixed coefficients times b-powers and b!=q, q-adic valuations in (4) fix ell. Thus nu cannot be bounded, because then ell T2 would be constant while P T1->infinity. So T2=nu d2.

If mu->infinity, (4) yields ell nu d2=P mu d0, hence ell B2=P B1+P d1-ell d3>P B1 eventually. But (2) gives ell B2<P B1 since d2<P d1. Contradiction.

If mu is bounded, B1=T1 is constant. Now ell B2=P B1-ell d3. Substitution in (3) gives

    d1 P B1 - C ell d3 = d2 B1 + d1 ell d3 > 0.

The right side is a fixed integer, while the left side is divisible by arbitrarily high powers of b, since P,C are b-powers tending to infinity. Contradiction. All cases exhausted.

In particular, for every B there is X_*(B) such that in ANY actual single-five UPN with X>X_*(B), every delayed unary consumption in either colored forest contains a normalized defect >B among its four cuts. Indeed L=Y or X tends to infinity with X. This is an unconditional necessary condition, NOT an absolute X cap; no premise that such a four-cut window must have bounded defects has been established. The arbitrary intervening steps may include branches, new leaves and large charges. One may also allow a bounded product J of additional children at the second step: thin to fixed J, replace ell B2 by J ell B2 in (2),(3), and the identical proof works, with J absorbed into the fixed coefficients; V=PQ U/J remains impossible by b,q-adic valuation because J is ordinary.

## 4. Bounded-child and bounded-row corollaries for normalized defects

For fixed B and child-product bound J0, sufficiently large b^(L+H_old) prohibits two positive defects <=B on the two sides of ANY insertion with J<=J0. Indeed fix J,d0,d1 on a hypothetical sequence and put C=b^(L+H_old), mu=b^h, ell=q^w. The exact identity is

    ell J (mu d0-d1) = C+d0.

If mu stays bounded, fix it; this is a two-variable S-unit equation with fixed nonzero constant d0, impossible for C->infinity. Otherwise mu->infinity, the two leading terms ell J mu d0 and -C have ratio tending to 1 and dominate ell J d1 and d0. Section 2 forces equality, leaving ell J d1+d0=0, impossible. Includes all leaf insertions and all fixed-child transitions, without bounding foreign charge.

For each fixed k,B, there is a bound on L whenever a prefix of <=k rows has 1<=z<=B. Expand its root product R recursively as a signed sum of monomials in the row multipliers; each monomial chooses some rows at most once, so own degree <=H, foreign degree <=W; the number of terms is <=2^k. Thus q^(K-W)R-b^(L+H)-z=0 is a bounded-length S-unit relation (thin to a fixed finite expansion pattern and fixed z). If L->infinity, the b-adic valuation of the distinguished term b^(L+H) exceeds that of every other monomial by at least L and exceeds v_b(z) by a diverging amount. In its minimal vanishing block ESS gives fixed finitely many ratios to another term, which is impossible by those valuations. This needs no bound on the multiplier magnitudes, branches, K, or X. Consequently on X-divergent actual solutions, any prefix with bounded normalized defect must have a diverging number of rows. The terminal z=1 is compatible with this and does not prove finiteness.

## 5. Raw integer defect: arbitrary finite multiplier alphabet and arbitrary number of rays

Let S be any fixed finite set of primes. Ordinary labels are distinct primes outside S, each has at most one parent, all children smaller, and p+1=m J with m>=2 supported on S. For a fixed rational target A/D>1 with positive integers A,D define raw defects d_j=A R_j-D M_j where M_j is the product of ALL prefix row multipliers. The update is d_new=m d_old-A U.

The delayed-parent theorem for raw defects holds with threshold on M_(i-1), for every B, with fixed S,A,D. In (2),(3) replace C by D M_i, mu,nu by the two full row multipliers, P by the product of all intervening multipliers, ell=1, and A1=A2=A3=A (Q=1). The same leading-term proof works over S-units with fixed coefficient primes and C/mu=D M_(i-1)->infinity. Bounded P is impossible as before. For P->infinity, (4) holds; nu bounded impossible; mu unbounded contradicts (2) as before. For mu bounded the final equation is d1 P B1-C d3=d2 B1+d1 d3>0, impossible for C,P->infinity by the two-variable S-unit theorem. This proves the chronological obstruction with arbitrary intervening steps, not requiring simultaneous cubes or a bound on the number of rays.

**Effective bounded-raw-defect finiteness theorem.** For fixed S,A,D,B, only finitely many finite ordinary forests satisfy 1<=d_j<=B at EVERY cut, including empty and terminal cuts. There is a terminating exact enumeration, without any a priori bound on leaf count, branching, multiplier sizes, labels, or number of rows.

To prove this, first exclude an infinite legal ordered forest with bounded d. If infinitely many new leaves are added, their multipliers tend to infinity. The leaf recurrence is m d_old-D M_old=d_old+d_new. Along a subsequence some prime r in S occurs to unbounded exponent in m and its accumulated valuation in M_old tends to infinity (earlier such leaf multipliers persist). Both left terms are divisible by arbitrarily high powers of r, contradicting the positive bounded right side. Thus there are finitely many leaves; then finitely many branching rows (each consumes at least two roots and creates one, while leaves are the only root-count increases). After finitely many steps there are finitely many disjoint unary rays, at least one infinite. If two or more rays are infinite, one has arbitrarily late pairs of consecutive updates with an intervening update of another ray. The raw delayed-parent theorem excludes these since all four defects are bounded and M_(i-1)->infinity.

If just one infinite ray remains, the product U of all other roots is fixed. The recurrence is m d=d'+A U with d,d' bounded. Let S_infty be the primes occurring in infinitely many multipliers on this ray; all late multipliers are supported there. For r in S_infty, v_r(M_j)->infinity while R_j is coprime to S, so v_r(d_j)=v_r(A) eventually. Divide all states and A by g=prod_(r in S_infty) r^v_r(A). The positive integer states z=d/g belong to a fixed finite set and are coprime to S_infty. The incoming multiplier is exactly the S_infty-part of z'+(A/g)U, so each successor state has at most one predecessor. The recurrent finite directed graph has indegree and outdegree one (every recurrent state has at least one recurrent predecessor and successor). Hence eventual periodicity of states and multipliers. A period acts on the prime label by an affine map p->M p-V with M>=2 supported on S. Modulo any sufficiently late prime label p outside S this is a permutation; the orbit starting at 0 returns to 0, giving a strictly larger later prime divisible by p. Contradiction. No infinite legal forest.

Enumeration: start at empty prefix R=M=1, d=A-D; if d outside [1,B], no eligible forest. At any state choose a subset of current roots (product J), and d' in [1,B]. Put U=R/J and m=(d'+A U)/d. Check integral m>=2, support in S, and p=mJ-1 a prime outside S larger than last label. Add that row and update products. Every genuine next row occurs among these finitely many choices. The search tree is finitely branching; an infinite tree would have an infinite branch by Koenig's lemma, just excluded. Thus exact enumeration terminates and yields an effective absolute label and row-count bound for this class, even though the local ESS thresholds are not computed. This is not an executed enumeration for H2. In fixed-X binary forests the target is A/D=5^X/2^Y, and terminal raw defect is 5^(X-c); boundedness of ALL intermediate raw defects would imply a bound on a via this theorem, but terminal boundedness does not imply that premise. Known fifth UPN already shows large intermediate defects despite normalized terminal 1.

## 6. Verification, prior-art comparison and open gap

Exact checker `python3 check.py` executed on 1,000 synthetic integer forests, 1,180 delayed windows (both normalized orientations and raw identities), plus known fifth UPN a=18,e=4,X=3,Y=6. Known normalized binary cuts [61,119,577,1433,1491,2389,1203,1], five cuts [3,7,3,1]; exact multiplicative balance verified. Synthetic labels are not claimed to be primes or actual UPNs; checker verifies algebra, not ESS or the universal theorem.

Prior reports read selectively: two-ray-switch-defect-20261215 (chronological switches for TWO rays), multiray-defect-cube-20261215 (arbitrary finite ray number but requires simultaneous cubes), irrational-prime-rays-20261216 (one-ray and off-path exceptions), exact-target-prefix-20261215 (unbounded relaxation witness), protected-support-gaps-20261216 (polynomial supports), five-frontier-valuation-20261215 (e<5^X), incomparable-overlap-cell-contrast-20261216 (arbitrary pairs), descendant-leaf-lattice-20261216. Here new coordinates strip accumulated foreign prime powers so BOTH sources end at 1; the delayed-parent identity handles arbitrary intervening steps and uniform varying transfer; raw theorem eliminates the need for an a priori leaf count in the bounded-prefix-defect subclass. The previous full multiray cube results are retained, not replaced. Main and ledger inspected selectively; no claim all 5,331 archived tree entries were independently re-proved.

External theorem: J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt, Linear equations in variables which lie in a multiplicative group, Annals of Mathematics 155 (2002), 807–836, Thm 1.1, https://doi.org/10.2307/3062133 ; https://arxiv.org/abs/math/0409604. Official target https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, both R2 children open; PR169273 reduction only. Erdős 1052 remains open: https://www.erdosproblems.com/1052. Classical Graham 1989 squarefree odd part https://www.fq.math.ca/Scanned/27-5/graham.pdf .

No absolute X, a, e, leaf or exception upper bound for the unrestricted H2. To close H2 it remains necessary to prove a global restriction forcing bounded intermediate defects (or exclude the unbounded spikes that the present theorem requires), not merely terminal defect 1. In particular the existence of a delayed-parent window with all four normalized defects bounded is NOT established for any X-unbounded family. No claim of solution, percentage, or formal acceptance.
