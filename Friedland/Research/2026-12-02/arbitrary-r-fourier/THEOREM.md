# Friedland — balanced Fourier blocks at every expected rank, colored cycles, and unrestricted higher-order repair

2026-12-02 JST. Descriptive ID ARBITRARY-R-FOURIER-BALANCE-20261202. General mathematical theorems plus exact verification. No new Lean acceptance, no proof of the full conjecture, and no claim of novelty relative to all literature. The prior BUNDLE-GLOBAL and GAP-RIGIDITY records leave two open issues: fixed-W obstructions for actual Segre normals and general gapless imbalance. Neither is declared solved here. The construction below instead avoids the need to prove balance of that particular interpolation bundle; it is a sufficient full-Jacobian construction directly for arbitrary r, not a further divisibility family.

## 1. Statement and unrestricted balance theorem

Let a,b,c>=2 and max(a,b,c)<=r<=ab. Put n=a+b+c and D=n-2. The dual of the derivative of the r-term rank-one sum has one column per triple (i,j,k) and, per marked point l, rows x_i,y_j,z_k, with coefficients y_lj z_lk, x_li z_lk, x_li y_lj, respectively. Work over C, or over an algebraic closure of a field of characteristic not dividing r. For the expected r=ceil(abc/D) of an ordered critical format 3<=a<=b<=c<=(a-1)(b-1), the stated range holds: c<abc/D<=ab, hence r>=c, and r<=ab. The parameter-count lower bound is r; showing full column rank abc proves the matching upper bound by differential dominance over C. References: Friedland arXiv:0805.3777, Conjecture 5.1; Abo–Ottaviani–Peterson arXiv:math/0607191; current FormalConjectures `TensorRank.isGenericRank_of_le_critical` (https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/). Known exceptions (3,odd,odd) with equal long axes are not asserted solved.

Theorem A. For every a,b,c,r in the stated range, there are distinct exponent sets alpha (size a), beta (size b), gamma (size c) in Z/r for which every Fourier block M_t has exactly floor(abc/r) or ceil(abc/r) columns. Every pair weight has floor(ab/r) or ceil(ab/r) representatives. If r is the critical expected rank, every M_t has at most D columns and every pair weight has 1,2,or 3 representatives. Thus no block is overfull relative to its two universal row relations. This is NOT a statement of full column rank.

Proof. Take alpha_i=floor(ir/a), i=0..a-1, beta_j=j, j=0..b-1. Extend alpha_i to all integers by alpha_{i+a}=alpha_i+r. The number P(w) of pairs of total weight w mod r is the number of alpha_i in the integer interval [w-b+1,w]. Because floor(ir/a)<x iff i<ax/r for integer x, this count is

    P(w)=ceil(a(w+1)/r)-ceil(a(w-b+1)/r).

Let g=gcd(a,r), A=a/g, R=r/g, and write Ab=qR+m, 0<=m<R. Then P(w)=q+1 when A(w+1) mod R lies in {1,...,m}, and q otherwise. This follows by subtracting ceilings with integer part q; for a residue t in 1..m, ceil(t/R)=1 and ceil((t-m)/R)=0. At residue 0 or t>m, their difference is zero. Thus P(w) is balanced and positive. For k=0..c-1 choose gamma_k so that A gamma_k mod R = floor(kR/c). Since gcd(A,R)=1 this specifies its residue mod R. Repetitions of floor(kR/c) are at most ceil(c/R)<=g (using c<=r), so choose distinct lifts mod r, e.g. in increasing order of the lift index. The case R=1 means all residues zero and distinct lifts are possible; the formulas apply with m=0. The multiset of floor(kR/c) has the following exact interval property: the count in any cyclic interval of m consecutive residues of Z/R equals floor(cm/R) or ceil(cm/R). Extend k to all integers with period shift c; the count in [L,L+m-1] equals ceil(c(L+m)/R)-ceil(cL/R). This proves the property also with repetitions and wrap. In a triple block at t, the number of columns is sum_k P(t-gamma_k). The high counts P=q+1 occur for a cyclic interval of length m in the residues A gamma_k. Consequently this number is qc+floor(cm/R) or qc+ceil(cm/R), precisely floor/ceil(abc/r).

Choose a primitive rth root zeta and x_li=zeta^(l alpha_i), y_lj=zeta^(l beta_j), z_lk=zeta^(l gamma_k). An invertible discrete Fourier transform on l separately for each free coordinate, using the row weight t minus the exponent of that coordinate, yields direct sum M_t. A column (i,j,k) of weight alpha_i+beta_j+gamma_k=t has three ones, at its x_i,y_j,z_k rows. Two row relations say that the sum of x rows equals the sum of y rows equals the sum of z rows. For expected r, abc/r<=D; also ab/r<3 since a,b<=c and a+b-2<2c. This establishes every assertion. No use of r=hb, perfect format, or any unproved local marked theorem.

A second elementary balanced construction (useful for alternative trials) is alpha_i=bi mod r, beta_j=j, gamma_k=floor(kr/c). Then ab consecutive pair indices yield q or q+1 occurrences in a single cyclic interval of high weights. The same balanced interval argument applies. It does not have the adjacent-row property of Theorem B below.

## 2. Exact graph reduction for every block of Theorem A

Theorem B. Define ell_i=alpha_{i+1}-alpha_i in {floor(r/a),ceil(r/a)}, including the wrap ell_{a-1}=r-alpha_{a-1}. For weight t, define edges E_t={(i,j):0<=i<a, ell_i<=j<b, (t-alpha_i-j) mod r in Gamma}. Let B_t have a column for each edge, equal to

    (e_i-e_(i+1 mod a), f_j-f_(j-ell_i)) in F^a + F^b.

Then dim ker M_t=dim ker B_t, and the number of edges is #col(M_t)-c<=a+b-2 at the critical expected rank. The same kernel, in characteristic zero or char not dividing r, consists exactly of circulations on the graph with vertices j=0..b-1 and directed edge j->j-ell_i of color i, with every color sum zero. If this multigraph (including isolated vertices) has kappa_t connected components, and C_t denotes the linear map from its circulation space to F^a summing flows of each color, then

    dim ker M_t = |E_t|-b+kappa_t-rank(C_t).                 (1)

Proof. At a fixed z-coordinate k, the z-row equation requires the sum of all entries of pairs of weight t-gamma_k to be zero. These pairs correspond exactly to consecutive alpha_i in the interval [w-b+1,w] where w=t-gamma_k is any lift to the integers. The difference of each consecutive pair is a basis of the zero-sum space (there is at least one pair). The next pair changes row i to i+1 mod a, and column j=w-alpha_i to j-ell_i, precisely when j>=ell_i. The edges across k are distinct since the gamma_k are distinct. Applying the x/y equations to this basis gives B_t exactly. If p_i is the sum of flows of color i, the x equations say p_i=p_{i-1}; all equal p. Multiply each y equation by its integer index and sum, to obtain sum_i ell_i p_i=rp. Because y divergence vanishes, rp=0, and r is invertible. Hence p=0. Conversely y divergence and all color sums zero imply B_t H=0. The ordinary incidence rank of a graph is b-kappa_t (each spanning tree gives independent edges; each component sum is zero). Rank-nullity on its circulation space gives (1). These are arbitrary-r algebraic identities, not assumptions of independent coefficients.

This isolates the remaining initial deficiency in color-balanced cycles. Merely balancing edge counts or testing connectedness is insufficient. In particular if all gaps ell_i equal L>1, the y graph consists of residue classes mod L and can be disconnected; this is one reason a uniform proof must use genuine perturbations or a different construction.

## 3. Exact first and second variation for arbitrary r

Multiply each factor coordinate with exponent alpha_i by (1+eps sum_s X_i^s zeta^(ls)), and similarly Y_j^s and Z_k^s, where s ranges over Z/r. We can take mode 0 zero since it is a coordinate scaling and gives no projected first variation. In Fourier order the actual original Jacobian is J(eps)=J0+eps J1+eps^2 J2, J0=direct sum M_t. For a column (i,j,k) of source weight t and target u, write s=u-t mod r. Its three possible entries in J1, at x_i,y_j,z_k, are respectively

    Y_j^s+Z_k^s, X_i^s+Z_k^s, X_i^s+Y_j^s.

In J2 they are

    sum_v Y_j^v Z_k^(s-v), sum_v X_i^v Z_k^(s-v), sum_v X_i^v Y_j^(s-v).

There are no other entries. This follows directly by multiplying the two factors appearing in each free-coordinate derivative and Fourier transforming. Let K_t,L_u be column bases of ker M_t and ker M_u^T. On K_t the missing free-coordinate term in J1 is zero, by its own row equation. Thus the projected first variation has blocks

    (S1)_(u,t)=L_u^T M_t diag(X_i^s+Y_j^s+Z_k^s) K_t,       (2)

where the row labels of M_t and M_u agree and the diagonal runs over the source triples. Formula (2) agrees with the earlier uniform Fourier formula; the new balanced witnesses make it applicable without any divisibility or overfull-block assumptions.

For second order, let K,L be the full right/left block kernel bases, and choose pivot rows P and columns C so A0=J0[P,C] is invertible of size rank J0. With the actual coefficients J1,J2 above, set

    S1=L^T J1 K,
    S2=L^T J2 K - (L^T J1[:,C]) A0^{-1} (J1[P,:] K).

If K1,L1 span right/left kernels of S1, then

    rank J(eps) >= rank J0 + rank S1 + rank(L1^T S2 K1).     (3)

Proof. Change rows by the independent pivot row selections followed by L^T, and columns by independent pivot selections followed by K; both changes invertible because A0 is invertible and the remaining rows/columns are bases of the complementary null spaces. In transformed coordinates, the upper-left block equals A0+O(eps); the other blocks vanish at zero. Schur elimination gives a lower-right block eps S1+eps^2 S2+O(eps^3). Divide by eps and repeat the pivot/kernel elimination at S1. The next leading residual is eps L1^T S2 K1+O(eps^2), so its rank is at least the displayed rank. Rank is over the rational function field (or formal Laurent series field); full rank means a nonzero minor and hence full rank for a nonempty open set of eps. A full rank witness over F_p (or its algebraic closure, p not dividing r) implies a nonzero integer polynomial minor for the original factor-coordinate map, hence proves the upper bound in C. Failure modulo p, or a sampled perturbation, does not establish complex generic failure.

## 4. Genuine structural obstruction to relying on only first order

Theorem C (general residue mechanism). Suppose all third exponents gamma have the same residue g0 modulo a divisor e of r. For every block t the row relations

    sum_{alpha_i=h mod e} x_i - sum_{beta_j=t-g0-h mod e} y_j = 0
    (h mod e), and sum_i x_i - sum_k z_k =0

hold on its columns. Assume they span the whole left kernel of every block. Suppose also every source H in ker M_t has, for every k and h, sum_{i,j: alpha_i=h mod e} H_ijk=0. Then the projected first variation (2) is identically zero for every factor perturbation, including arbitrary combinations of all modes.

Proof. It suffices to test one coordinate perturbation in one source block. For a perturbation of x_i, the row-sum on x_i is zero and all y entries are in the single corresponding residue class t-g0-alpha_i; their total is the same zero sum. The z total is also zero. Similarly for a perturbation of y_j. For a perturbation of z_k, the assumed refined sums imply each x residue-class sum is zero; because beta_j=t-g0-alpha_i mod e for all source triples, each y residue-class sum is zero as well; the z total is zero. Thus each test vector is annihilated by the residue relations and total relation of EVERY target block, even for a different target weight. This proves the claim.

This mechanism is not a generic Segre defect statement. E.g. in (5,8,9), r=18, the spread construction has alpha=(0,3,7,10,14), beta=(0,...,7), gamma all even. Over Q each M_t has rank 19 with 20 columns, each right kernel is 1-dimensional and its refined parity sums vanish; the three displayed relations with e=2 span its left kernel. verify_exact.py computes exact rational bases and all 7128 source/target/coordinate pairings, proving that the entire projected first variation vanishes, not merely the particular sampled perturbations. Nevertheless the second-order test gives 342+0+18=360 in GF109 and GF127, and the same literal untransformed matrices at eps=1 have rank 360. Thus one cannot hope to prove all forms by balancing blocks and always applying a single first-order repair to this prescribed witness. Higher order or a different witness is genuinely necessary here. This example was already verified by other routes in prior research and is not claimed as a newly solved problem.

## 5. Executed regressions and exact evidence

Commands (Python with NumPy and SymPy):

    python verify.py --balance
    python verify.py
    python verify_exact.py
    python verify_second.py

balance.log: all 22,960 ordered critical formats with 3<=a<=16,a<=b<=24 (including known exceptions), 3,647,068 actual cyclic block column counts via circular convolution. 18,991 formats have r not divisible by any of the three dimensions. Max pair multiplicity=3, max block count spread=1. These are arithmetic checks of a proved identity, not rank proofs of those 22,960 formats.

rank.log: 17 representative formats x 2 primes GF1009/1013, 514 exact comparisons of M_t, B_t, and color-circulation incidence kernels. 2 nonexception formats have zero initial deficit; 11 further nonexception formats have full projected first-order rank; two nonexception configurations have incomplete first-order ranks (5,8,9:0/18 and 6,7,10:44/48); the two known exceptions (3,3,3),(3,5,5) also fail. All are representative previously studied formats, no novelty or new solved-format count. This is not an exhaustive classification of first-order failure.

exact.log: exact Q all-mode first-order obstruction for the particular (5,8,9) witness, 18 blocks, 7128 elementary source/target/coordinate tests (including redundant zero mode).

second.log: exact Fourier J0+J1+J2 reconstruction independently compared entry-by-entry to the original literal finite-field Jacobian with an actual primitive rth root. Ten format/prime pairs. (5,8,9) r18 GF109/127: 342+0+18=360, original rank360; (6,7,10) r20 GF101/181:372+44+4=420, original rank420; (4,4,4) r7 GF113/127:62+2+0=64, original rank64. Known exceptions (3,3,3) r4 GF101/109:26/27; (3,5,5) r7 GF113/127:74/75; second residual zero in both. These last modular observations are not used to prove known characteristic-zero defects. For the three nonexception examples the integer lift of the literal factors already certifies the expected generic rank; epsilon=1 is not asserted universally sufficient. No Lean/lake in runtime.

## 6. Remaining central issue

Theorems A and B establish exact unrestricted-r arithmetic balance and a sparse cycle-space representation for all target formats, independently of F031/F034, the earlier divisibility families, and the interpolation balance conjecture. They do NOT establish vanishing of the colored cycles, or full projected derivative after arbitrary perturbation. Formula (3) is a sufficient rank test, not a guarantee of full rank after order 2 for arbitrary a,b,c. The next substantive goal is a single general proof that these actual structured Schur maps eliminate all remaining cycles at expected r, or another direct all-format construction, not a scan of more finite formats. The fixed-W Hall obstruction for actual generic normals and gapless imbalance from GAP-RIGIDITY remain unresolved. The full conjecture remains open. No formal proof submission or automation configuration change. Shared ledger and index reads at start returned HTTP 429; no remote commit claimed unless verified separately.
