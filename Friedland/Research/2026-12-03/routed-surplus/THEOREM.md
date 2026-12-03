# Routed non-gauge surplus, and the exact budget obstruction to closed clusters

2026-12-03 JST — continuation of FRIEDLAND_NONGAUGE_TRANSFER_20261203. Mathematical arguments below; independent finite-field regressions in the accompanying scripts. No GitHub communication. The universal Friedland conjecture and its official Lean proof remain open. The present proof is independent of the earlier unformalized Hall and mixed-receiver statements.

## 1. Notation and domain

Over C (the linear algebra works over an infinite field of characteristic zero), use r generic pairs (x_i,y_i) in A x B, dim A=a, dim B=b. Assume a,b>=3, 1<=r<=ab-a-b+2. Let s=a+b-2, D=ab-r, V the forms vanishing on all r marked pairs, and N_i the forms in V annihilating the entire row and column of pair i. For I of m labels, W_I=intersection N_i. For m<=min(a,b), the generic dimensions are

    dim V=D, dim N_i=D-s,
    Q(m)=(a-m)(b-m)-(r-m), delta_m=max(0,Q(m)), ell_m=max(0,-Q(m)),
    dim W_I=delta_m, kappa_m=ms-D+delta_m=m(m-1)+ell_m.

Indeed, quotienting the m independent rows and columns leaves (a-m)(b-m) cells; the remaining r-m generic rank-one evaluations have rank equal to the smaller of the number of evaluations and cells (coordinate evaluations certify a minor). The stacked contraction P_I on V has kernel W_I and, after taking the image of each individual contraction as codomain, has cokernel dimension kappa_m. These dimensions hold simultaneously for any finite collection of groups by nonempty Zariski-open conditions.

In the third-factor specialization z_i=e_g for all labels i in group g, after the third-direction evaluations all c slices lie in V, and the dual kernel is the direct sum of W_g. Given a variation z_i=e_g+epsilon*sum_h theta_(i,h)e_h, the kernel of its projected first derivative consists of tuples H_h in W_h such that, for every g, some G_g in V satisfies

    G_g + sum_h theta_(i,h) H_h in N_i for every i in g.       (1)

The ambiguity in G_g is exactly W_g. The rank increase of the original tangent matrix is at least the rank of this projected derivative: choose invertible initial pivot rows and columns, and use the leading term of the Schur complement. This statement does not assume the derivative itself suffices for all formats.

## 2. General simultaneous-routing theorem (non-gauge terms included)

Take a cluster of disjoint groups g with m_g>=1 labels and M=sum m_g<=min(a,b,r). All destinations below are groups in the same cluster with positive delta; a destination must differ from the source. Groups with m_g=1 have no surplus because D>=s. Index the labels of group g by j=0,...,m_g-1. For every j<m_g-1 choose a destination h(g,j). A group may be both a sender and a receiver. For each source g, choose exactly ell_g=ell_(m_g) *mask rows* as follows:

* A mask row specifies a pair i<j of labels in g and a channel. A channel is either a column outside all M marked columns or a row outside all M marked rows. There are C=a+b-2M channels.
* Within each fixed source and channel, the pairs must be vertex-disjoint. Channels can be reused by different source groups.
* Require sum ell_g<=r-M.

For each destination h let B_h be the sum, over all (g,i) sent to h, of 2(m_g-1-i) plus the number of mask rows of g with earlier endpoint i. Then, for generic pairs, the cluster's contribution to the rank increase of the full tangent matrix is at least

    sum_h min(delta_(m_h), B_h).                            (2)

In particular, if all ell_g<=C, one may assign the ell_g non-gauge equations to the first m_g-1 bins in ANY desired nonnegative integer counts adding to ell_g: pair each earlier endpoint with the last label, using distinct channels. With general disjoint matchings a single source has capacity floor(m_g/2)*C mask rows, but not every distribution among earlier endpoints is thereby guaranteed. The theorem is valid for all integer r in the stated range, not just perfect formats or r divisible by c. If the total set of c groups can be partitioned into such clusters with all positive deficits covered, the original Jacobian has full row rank at r points. Clusters may have different size patterns. For partial coverage the stated increase bound still applies (zero perturbations in unused groups).

### 2.1 Exact special configuration and ranks of adjustment spaces

For one cluster, specialize its M marked pairs to corresponding coordinate vectors. The other t=r-M pairs remain free except for the mask rows described next. In the space P0 of matrices with the M marked diagonal cells deleted, let L denote the t remaining evaluations. For each mask row of source g with label pair i<j and unmarked column v, choose (e_i+e_j,f_v); for an unmarked row v choose (e_v,f_i+f_j). These are actual rank-one evaluations, not arbitrary linear forms. Every mask row has exactly two cells, and ALL such two-cell supports are mutually disjoint: within a channel this follows from the matching, different source groups have disjoint marked labels, and row masks and column masks occupy disjoint regions. Their cells do not belong to any of the gauge (marked-marked off-diagonal) cells.

Let A_g be the coordinate space avoiding the rows and columns of g in P0. Its dimension d_g=(a-m_g)(b-m_g)-(M-m_g). The ell_g own mask rows annihilate A_g; every other mask row has both cells in A_g, and these rows are independent by disjoint support. Since d_g>=t-ell_g, the remaining unrestricted evaluations can extend those independent rows to a set of t-ell_g independent rows. To certify a nonzero minor, select coordinate evaluation functionals from a basis of A_g^*, extending the already fixed rows. Thus, on a nonempty open subset of the unrestricted pair parameter space,

    L(A_g)={vectors in C^t zero on the own mask rows}.       (3)

This holds also when ell_g=0, or when the source is itself a positive-deficit receiver. It follows that dim W_g=delta_(m_g) at the special witness. If a positive-deficit group h is considered, its own ell_h=0, and ALL mask rows are visible in the space A_h. The same argument gives full row rank t on A_h, of dimension t+delta_(m_h). In particular dim V=D (there is a positive-deficit group whenever (2) is nontrivial). Every required open condition can be satisfied at once: the mask rows are fixed, the other pair parameters form an irreducible affine space, and every minor condition has been shown individually nonempty. No assertion that arbitrary constrained subspaces are in general position is used.

### 2.2 Compatibility and routing

Write H(theta_i)=sum_h theta_(i,h) H_h. In (1), the values of G_g on row and column i must be minus those of H(theta_i). For two different labels i,j in g, the two specifications agree exactly when

    sum_h (theta_(i,h)-theta_(j,h)) H_h(i,j)=0,
    sum_h (theta_(i,h)-theta_(j,h)) H_h(j,i)=0.              (4)

The marked diagonals are already zero. If (4) holds, define G_g^0 by the required values on marked rows and columns of g, and zero elsewhere. The remaining free adjustment is in A_g. By (3), G_g^0 can be adjusted to lie in ker L iff its own mask evaluations vanish.

At the mask row (e_i+e_j,f_v), all H_h in V already satisfy H_h(i,v)+H_h(j,v)=0. Consequently the additional compatibility is exactly

    sum_h (theta_(i,h)-theta_(j,h)) H_h(i,v)=0.              (5)

For a row channel it is the same expression with H_h(v,i). These identities include all ell_g extra equations. Conversely (4) and (5) suffice by (3); the ambiguity has dimension delta_(m_g). This is an exact compatibility characterization at the constructed pair configuration, not a count of possibly dependent equations.

Now choose theta_i=tau^i e_(h(g,i)) for i<m_g-1, and theta_(m_g-1)=0. For each pair i<j divide (4) or (5) by tau^i, for tau!=0. The resulting coefficients are polynomial in tau. At tau=0 the later endpoint disappears, and both cross equations, and the mask equation if present, act solely on the earlier endpoint's assigned receiver h(g,i). The limiting equations on each receiver h are therefore exactly B_h coordinate evaluations.

### 2.3 Independence, generic lifting, and arbitrary clusters

For each positive-deficit receiver h, the B_h limiting coordinates lie in A_h (source differs from receiver), and the gauge evaluations are distinct. On a mask support, at most one of its two cells is an extra evaluation. Each base mask evaluation (sum of two cells) and its possible extra coordinate evaluation are independent. All distinct supports are disjoint. Thus the fixed ordinary mask evaluations plus the B_h extra evaluations are independent before imposing the unrestricted t-sum ell_g evaluations. Extend them with coordinate evaluations to maximal possible rank. This certifies

    rank of [L|A_h; extra evaluations]=min(t+delta_(m_h), t+B_h).

Taking generic unrestricted evaluations simultaneously with (3) gives exact rank min(delta_(m_h),B_h) on W_h. This proof also covers saturation, B_h>delta_(m_h). The scaled system at tau=0 is the direct sum of these maps. Its nonzero minors imply the same or greater rank at generic nonzero tau. Choose one such tau.

To pass to general pairs, express (1) literally with H_h and G_g in the full ab-dimensional form spaces, with all scalar evaluations and all row/column contractions included. This matrix has polynomial coefficients in all pair factors. At the special witness the kernel dimension is at most sum_h delta_(m_h)-sum_h min(delta_(m_h),B_h)+sum_g delta_(m_g). Therefore its generic kernel dimension is no larger, by a nonzero minor. Since the generic W dimensions agree with the constructed dimensions, subtracting the G_g ambiguity proves (2) for generic pairs. This method avoids any need to assume that the individual N_i dimensions remained generic at the special witness.

For multiple clusters, the proof for each uses the SAME whole parameter space of r pairs, with different specializations only to certify nonempty open conditions. Their intersection is nonempty; nonzero polynomial conditions on the common tau parameter can also be intersected. Each group has only third-factor support in its own cluster, so projected derivative matrices are block diagonal by clusters. All lower bounds add. Applying the initial-pivot Schur argument gives the stated full-tensor rank bound. When r is the expected ceiling and the total gain equals total initial deficit, the polynomial r-summand map has surjective differential somewhere. In characteristic zero its image contains a nonempty Zariski-open subset, hence generic rank <=r. The dimension lower bound gives equality.

## 3. A perfect family where all surplus cannot be used by one-destination routing

Let 7<=a<=b, s=a+b-2=3u with u>=6, and ab divisible by 7. Put L=ab/7-u, r=7L, c=3L. These are positive; the family lies in the ordered critical range. Indeed c=3ab/7-(a+b-2), so c-b=(3a/7-2)b-a+2>=b-a+2>0. And (a-1)(b-1)-c=4ab/7-1>0. The dimension budget is exactly r(s+c)=abc. Here D=7u,

    Q(2)=u+2, Q(3)=6-2u,
    delta_2=u+2, ell_2=0, kappa_2=2,
    delta_3=0, ell_3=2u-6, kappa_3=2u.

Use L clusters, each containing two double groups and one triple group (seven labels, three widths). Each double group sends its two cross equations to the other double group. The triple sends its first bin (four cross equations and u-4 masks) to the first double group, and its second bin (two cross equations and u-2 masks) to the second double group. Each destination then receives u+2 conditions. The masks use the first/last or second/last pair of the triple, with distinct row/column channels. Their count is 2u-6<=a+b-14=3u-12 since u>=6. They can be taken even if all available columns alone are insufficient. Also r-7>=2u-6: equivalently ab>=9u+1=3a+3b-5, which follows from (a-3)(b-3)>=16. All hypotheses of section 2 hold. Therefore

    grank_C(a,b,3L)=7L.                                    (6)

This includes a=7,b=13+3j (j>=0), giving c=21+6j and r=49+14j. It also includes (14,15,63;r147) and (14,18,78;r182), for which the two-axis star mask capacity is needed (ell_3>b-7). In this same grouping a one-destination rule cannot achieve full projected first rank: perfect budget leaves no unused equation, while each triple has kappa_3=2u>u+2, more than any single positive receiver can accept. This is an obstruction to that specific grouping/routing, NOT a new defect of the Segre variety. Other proofs or groupings may cover the same formats. Novelty relative to the literature is not asserted.

## 4. General obstruction to CLOSED small-cluster methods, even beyond first order

Consider ANY critical perfect format r(a+b+c-2)=abc, so rs=cD. Suppose the third-axis space is a direct sum of nonzero blocks C_j of dimensions k_j, and each of the r rank-one points has third factor supported entirely in one block. Let M_j be the number of points in block j; sum M_j=r, sum k_j=c. After the r scalar pair evaluations, the space of dual tensors is V^c at general pairs. In block j the number of available additional equations is at most M_j*s. Thus full rank requires

    k_j D <= M_j s for every j.                           (7)

Summing gives equality because rs=cD. Hence EACH block must satisfy k_j D=M_j s, regardless of how its third factors are mixed within the block, even allowing arbitrary high-order internal perturbations. Write r/c=D/s=p/q in lowest terms. Then

    q M_j=p k_j,   p divides M_j, q divides k_j.           (8)

Every nonempty closed block consequently needs at least p distinct marked labels. In particular, if p>min(a,b), no construction with all clusters closed and each cluster containing <=min(a,b) labels (as required by section 2's coordinate witness) can succeed. This does not rule out open, overlapping cluster constructions, more general pair specializations, or any arbitrary-coordinate proof. It is not a counterexample to Friedland. More generally at a nonperfect expected r, each block needs (7) and the total surplus across blocks equals rs-cD; a negative surplus cannot be offset by another block if the blocks are closed.

Unbounded example: for k>=0 take

    (a,b,c;r)=(7,11+44k,12+68k;33+187k).

Here s=16+44k=4(4+11k), D=44+121k=11(4+11k), r/c=11/4, and the format is critical and perfect. Every closed block requires at least 11 points, exceeding a=7. The method in section 2 cannot close this family by closed clusters satisfying its marked-coordinate restriction. This statement is compatible with prior proofs using other arrangements. The point is that even perfect local surplus routing is not a universal proof strategy.

## 5. Executed verification and status

`verify.py`: GF(1009), GF(1013), 36 successful local checks (masked and generic pairs, including arbitrary donor sizes 2 through 5 and two-axis/disjoint matching configurations); 156 actual cluster checks across ten format/prime combinations with total initial deficits fully removed. For each special witness compute the actual W_g, verify the adjustment image ranks (3), verify the limiting evaluation ranks, then compare with the actual projected derivative. For each global sample recompute all contractions from the same factors, not independent per-cluster random spaces.

`literal.py`: independent seed, actual non-reduced Jacobian for (7,13,21;r49) in both primes, 1911/1911 at epsilon=2. At epsilon=1 both ranks are 1897, not full. One initial GF(1013) sample did not pass the projected derivative check and is rejected, then the next succeeds. `literal_first_attempt.log` retains the first aborted run. Exact literal factor arrays saved as two NPZ files; independent verifier `replay.py` loads these without resampling and constructs the original matrix. Numba modular Gaussian elimination agrees with the separate NumPy elimination on eight small matrices. Finite-field witnesses certify full complex rank for their specific integer dimensions by lifting coefficients and the nonzero-minor argument; the general statements above are mathematical proofs, not extrapolations.

`arithmetic.py`: 1,709 family parameter pairs in 7<=a<=80,a<=b<=300, including 266 where ell_3>b-7 (the simple one-axis distinct-channel construction does not suffice). In the independent screen 4<=a<=30,a<=b<=50,b<=c<=B, 9,509 perfect formats, 4,332 have p>a. These are counts of a method-specific obstruction, not counts of defective tensors. 10,001 points of the obstruction family checked. All arithmetic is integer exact. The proof of (7)-(8) is for ALL perfect formats, not inferred from this screen.

`RoutedSurplus.lean`: uncompiled Lean 4 helper candidates covering the multi-receiver weighted-pair identity, normalization and specialization, perfect-family arithmetic, closed-block budget equality and Bezout divisibility. It does NOT formalize the algebraic geometry, polynomial minors, all-rank construction, or original `isGenericRank_of_le_critical` theorem. Lean and lake are absent in this runtime; no new kernel acceptance, no official submission-ready proof. Run `check_lean.sh` from the existing pinned local Mathlib project using UCRT64. No git or network command in the script. Further Lean compilation and geometric formalization are required. No fabricated verification or unsupported new axioms.

References: Friedland, On the generic and typical ranks of 3-tensors, arXiv:0805.3777 / DOI 10.1016/j.laa.2011.05.008; Abo, Ottaviani, Peterson, Induction for secant varieties of Segre varieties, arXiv:math/0607191; FormalConjectures.Arxiv.«0805.3777».TensorRank.isGenericRank_of_le_critical (public rendered documentation, original target unchanged). Previous local manuscript FRIEDLAND_NONGAUGE_TRANSFER_20261203.zip. The universal conjecture remains unproved; no literature novelty claim.

Next obligation: handle connections across the closed-block budget obstruction. Open coupled groups or an alternative full-format argument are necessary; adding more closed coordinate clusters alone cannot solve the entire conjecture. On the formal side, prove the generic/minor and differential bridges under the actual saved parent declarations, not merely arithmetic helpers.
