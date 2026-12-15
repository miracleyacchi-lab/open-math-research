# RECT-H3: column completion with free helper lines, arbitrary owner counts and remainders

2026-12-15 JST. Continuation of `friedland_h3_row_gale_boundary_20261215.zip`, especially its Sections 7–8. This is a symbolic sufficient theorem for mixed tangent rank, not a conclusion of unrestricted H3. We have checked the adjacent local flow, quiver, grid and pencil papers and the official H3 statement; no claim of an exhaustive historical or priority audit. The argument below is independent of the earlier pure three-dimensional core and of the positive-owner deformation gate.

## 1. Notation and theorem

Use complex vector spaces A,B,C of dimensions d,y,z. There are p full owners, beta-p B-only arms, gamma-p C-only arms, and q exterior A-only arms; each full owner contributes all three tangent arms at its genuine rank-one factors. beta and gamma count their respective owner arms as well. Let d>=3, 1<=p<=gamma<y, p<=z, h=y-gamma. Choose nonnegative integers u,v,L with 0<=v<=d-2, I=1 if v>0 and I=0 otherwise, and

    z=p+u+I+L,
    K=z+p(d-2)+u(d-1)+v,
    beta=dz-K,
    R=p*(h+2*(gamma-1))+u*gamma+I*(h*(d-v-1)+gamma*(d-v)),
    M=p*(h+gamma-1)+(u+I)*(h+gamma),
    H=y*K-z*gamma-d*p+2*p = y*K-z*gamma-p*(d-2).

Here K is the annihilator dimension of the B arms, M counts nonline completion probes, R counts missing scalar outputs in these M probes, and H is the residual dimension after B and C arms and all owner arms, before exterior A probes. The last expression agrees with the full expected codimension dyz-y*beta-z*gamma-d*p+2*p. In particular beta>=p, since each of the first p columns costs one B arm, and every other column costs a nonnegative number of B arms.

**Theorem 1.** If L>=d and hL>=R, then for every integer q>=0 the generic codimension is exactly

    max(0,H-d*q).                                             (1)

This covers arbitrary width y, arbitrary owner counts p and C-only counts gamma-p within the stated ranges, arbitrary remainder v, and both rounded and exact budgets. No deformation, generic-unrelated-row assumption or finite parameter table is needed.

**Theorem 2 (weaker gate, fullness only).** Let T=hL-R, assume T>=0, and set J=ceil(T/d). Suppose each of the individual deficits listed in Section 3 is <=L and T<=J*L. If T=0 set J=0. Then every q>=M+J has generic codimension zero. Since H=d*M+T, this is precisely q>=ceil(H/d), i.e. the dimension-count threshold. This removes L>=d when an incomplete helper-only tail suffices. Deficits from absent column types are omitted. If L=0, interpret the cyclic assignment as empty when its total demand is zero.

## 2. Genuine column specialization attaining the expected preliminary rank

Take standard vectors c_1,...,c_z on C. Specialize the p full owners to (a_i,b_i,c_i), i<=p, where b_1,...,b_gamma is a coordinate set of B vectors. Place the gamma-p exterior C arms at (a_i,b_i), p<i<=gamma. Choose the a_i generic, and write H_i=ann(a_i) in A*. Pairwise nonproportional is sufficient for their pairwise intersections. Take the beta actual B-arm pairs supported on the C coordinate vectors so that their scalar annihilator in A* tensor C* is exactly

    W=direct_sum_j U_j tensor c_j^*,

where the first p columns have U_i=H_i (their sole right B-arm condition is the appropriate OWNER), u columns have U_j=A*, I intermediate column has dimension v+1, and L helper columns have generic distinct one-dimensional U_j. The intermediate and helper spaces are independently generic of all H_i and one another. This is a true decomposable right-condition witness: for each j choose a basis of ann(U_j) in A and pair those vectors with c_j. There are dz-sum dim U_j=beta such pairs, exactly p are the owner pairs. In particular no independent fictitious W is substituted for the actual correlated annihilator.

Dual maps F:B->W now separate into C columns f_j:B->U_j. The C arms impose f_j(b_i) in U_j intersect H_i for every marked row i<=gamma. The owner A arm also imposes f_i(b_i)=0 for i<=p. The remaining h unmarked row values are arbitrary in U_j. On each owner column j<=p, dimensions are d-1 on unmarked rows, d-2 at marked rows i!=j, and 0 at row j. On a full column they are d on unmarked rows and d-1 on marked rows. On the intermediate column they are v+1 and v, respectively. On helper columns they are 1 on unmarked rows and 0 on all marked rows. These statements hold for generic hyperplanes/lines; they are the actual independent per-row equations of the specialized tensor system.

Thus the owner marked rows have dimension K-d-z+2 and the other marked rows have dimension K-z, giving residual H=hK+p(K-d-z+2)+(gamma-p)(K-z)=yK-z*gamma-p*(d-2). This is exactly the counting lower bound, so the specialization has lost no preliminary rank.

## 3. Completion probes and exact rank

Each exterior A-only arm with factors b,c is, in the dual, the vector equality sum_j c[j] f_j(b)=0 in A*. We first prescribe the following M probes, each distinguished by one nonline column.

* Each owner column j gets h probes for its unmarked rows, with B vectors in the unmarked h-dimensional coordinate span, chosen to be a basis there. Each such probe has a primary value in U_j of dimension d-1 and deficit 1. It also gets one probe for each marked row i!=j, with B vector b_i+w where w is freely generic in the unmarked span. Once the earlier probes on this column vanish, its primary value lies in H_i intersect H_j of dimension d-2 and the deficit is 2.
* Each full column gets h unmarked probes of primary dimension d and deficit 0 and gamma marked probes of primary dimension d-1 and deficit 1.
* The intermediate column, if present, gets h unmarked probes of primary dimension v+1 and deficit d-v-1 and gamma marked probes of primary dimension v and deficit d-v.

Always order the unmarked probes of a column before its marked probes. In every probe add, in its actual C vector, exactly as many distinct helper columns as the deficit, with C coordinates 1 on these columns and on the primary column. The B vector is shared between all these actual terms, as required for an A arm. Denote the total of individual deficits by R; it equals the stated expression. Every helper column contains h scalar values in unmarked rows, so the total helper capacity is hL.

Add J=ceil(T/d) helper-only probes using T=hL-R additional helper incidences. Under Theorem 1, give each but possibly the last of them d incidences, with the last receiving the positive remainder (omit it if T=0). Under Theorem 2 distribute T among J groups each of size at most min(d,L) (possible by the two upper bounds on T). For all the M+J probes, assign helper labels cyclically in the ordered list of the L helper columns: take the next consecutive group of the required cardinality for each probe. No label repeats within a probe because its demand is <=L, and since total incidence count is hL, every label occurs exactly h times.

Choose all nonline column spaces and H_i first, in generic position. Then choose the independent generic helper lines so that, for each probe, its primary subspace (one of the spaces listed above, absent for a helper-only probe) and the incident helper lines are in direct sum. This is possible: each required direct sum has total dimension <=d, and generic independently chosen lines avoid any fixed subspace of the appropriate dimension. The finite intersection of these nonempty open conditions is nonempty. Also require each helper line not to lie in any H_i.

The B-factor projections to the unmarked span can all be chosen independently generically. Require any h of them to be independent (e.g. Vandermonde coordinates with distinct parameters). For marked probes the marked component is fixed to its prescribed row b_i, and for every unmarked or helper-only probe it is zero. In particular every group of h unmarked probes for its primary column is a basis of that unmarked span, and the h incidences on a fixed helper column read its h independent scalar row evaluations.

Sequentially read the vector equations. At an unmarked primary probe the primary value lies in its full prescribed U_j and every helper value lies in its line. Direct sum makes ALL these individual values vanish. After the h unmarked probes for that primary column, all its unmarked values are zero. At a marked probe on that column, its primary value therefore belongs to the smaller specified intersection with H_i and the same direct-sum argument applies. The helper-only probes simply kill their incident scalar evaluations. Finally every primary column has all its entries killed (the own-owner entry was already zero), and every helper column has h independent scalar equations. No residual dual tensor remains. Crucially, each equation was a single genuine A-arm evaluation, not a freely chosen list of output vectors.

Counting capacities gives H=d*M+T because the M primary residual dimensions sum to d*M-R, with hL more helper dimensions. In Theorem 1, every one of the first floor(H/d) probes has exactly d outputs, except that any last partial output is outside this prefix. Since the complete system reaches rank H, the first floor(H/d) probes have rank d per probe: in the presence of a remainder r, the last probe on helper columns has rank at most r (its output belongs to the span of its r helper lines on the initial dual space); if any previous output were dependent, full rank would be impossible. Thus every prefix of full probes has exactly its full expected rank by independence. Padding after fullness or dropping a suffix gives (1) at every q. The counting bound and the nonzero-minor open of the actual factor space justify the generic equality. This also proves Theorem 2 without its prefix equality claim.

## 4. Free arithmetic parameters, not just v=0

For p=gamma=1 the theorem specializes to O=K-d-z+2=(d-1)u+v, and

    R=h+u+I*(h*(d-v-1)+(d-v)),
    L=z-1-u-I.

The previous owner-row deformation gate required v=0 and divisibility in the owner residual. In this theorem v ranges over every residue 0,...,d-2; for v=0 the sufficient line gate becomes L>=d and h*(z-2-u)>=u, without the previous lower gate h*(K mod d)<=u. Width and all counts are unbounded. This is not a claim that all previously uncovered profiles are now solved.

A useful full-budget sector is d>=3, 1<=v<=d-2, any u>=0, h>=1, z sufficiently large for the two explicit inequalities L>=d, hL>=R. No perfect-budget assumption is needed for the local rank formula. More generally p,gamma are arbitrary as stated in Theorem 1.

## 5. Original H3 assembly, including a nonzero-remainder infinite family

If local dims (d,y,z) have p owners and alpha=p+q, beta, gamma all multiples of p, set s_A=alpha/p,s_B=beta/p,s_C=gamma/p. Split original axes into s_A,s_B,s_C blocks of these local dimensions and place p owners per Cartesian cell. At each cell, the three fibers contribute respectively p*(s_A-1),p*(s_B-1),p*(s_C-1) exterior arms in addition to its p true owners. The local factors can be realized freely on that cell by actual supported factors of disjoint label sets. Thus each local full-rank open pulls back to a nonempty open of the common global supported factor space; this space is irreducible, and finitely many such opens coexist. Each cell span is actually contained in the full tangent span (varying vectors of the partial arms can be supported in the target cell). Consequently the global original tensor Jacobian is onto using n=p*s_A*s_B*s_C points in dims (d*s_A,y*s_B,z*s_C). If that n is the dimension-count ceiling and the sorted dimensions meet strict H3, it proves the official assertion. Perfect budget follows automatically if the local budget is exact: (d*alpha+y*beta+z*gamma-2*p)=dyz implies global S=dyz/p and global product/S=n.

For an explicit nonzero-remainder perfect family take any d>=3, 1<=v<=d-2, u>=0, define O=(d-1)*u+v and I=1. Choose h>=1 with h congruent to -O modulo d and z sufficiently large with z congruent to 3-O modulo d; choose additionally z>=4, (d-2)*(z-2)>=2*O, L=z-2-u>=d, hL>=R=h+u+h*(d-v-1)+d-v. These choices exist for all d,u,v, with infinitely many h and z and no bound on d. Put

    y=h+1, K=d+z-2+O, beta=dz-K, q=(h*K+O)/d.

Indeed K congruent to 1 modulo d, so q is an integer. The mixed theorem applies with p=gamma=1. It gives the full local exact-budget witness. The original sorted dimensions are

    a=z, b=d*(q+1)=(h+1)*K-z+2, c=y*beta.

We have b>=z, and c-b=(h+1)*((d-2)*(z-2)-2*O)+z-2>0. Also (a-1)*(b-1)-c=z*(h+1)*(K-d)-(z-1)^2>0 because K-d>=z-2 and h>=1,z>=4. Hence 4<=a<=b<c<(a-1)*(b-1). Their sum minus 2 is dyz and n=(q+1)*beta is exactly abc/(a+b+c-2). The block construction proves H3 on this family, with v strictly between 0 and d-1, which cannot use the earlier v=0 gate in the same orientation. No assertion that all other existing methods fail on these formats is made.

E.g. d=4,u=0,v=1,h=3,z=18 (z congruent 2 modulo 4): K=21,beta=51,q=16, original (18,68,204), n=867; L=16,R=12. (Check K=4+18-2+1=21; q=(63+1)/4=16.) The proof applies simultaneously to these free integer parameters rather than a finite list.

As usual, an actual onto Jacobian has an abc-by-abc minor of degree <=2abc in actual factors. A nonzero polynomial of individual degrees <=2abc cannot vanish on the Cartesian product {0,...,2abc} by repeated univariate root bounds. This yields the fixed integer factor vectors, BEFORE the universal tensor T, exactly as official H3 requires.

## 6. Status and sources

Theorem 1 and Theorem 2 are new derivations in this continuation, not asserted to be historically novel. They do not prove all H3 formats: the availability of helper capacity and an admissible allocation remain genuine restrictions. Nor does failure of these restrictions imply defective tensors. The official child H2 is still listed as open on the checked site. There is no unrestricted proof, Lean verification or submission in this packet.

Sources:
- Official H3 exact proposition: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3
- Friedland, On the generic and typical ranks of 3-tensors: https://arxiv.org/abs/0805.3777
- Abo–Ottaviani–Peterson, Induction for secant varieties of Segre varieties: https://arxiv.org/abs/math/0607191
- Local prior manuscripts: h3_row_gale/PROOF.md Sections 1,7,8; h3_pencil/PROOF.md; h3_grid/PROOF.md; h3_reflect/PROOF.md; h3_flow/PROOF.md. The new construction does not assume any unproved rank assertion from them.
- `check.py` constructs the literal actual factor specialization over finite fields, including owner arms and supported helper probes, and checks generic dimension-count rank and prefixes. Its finite checks are complementary to the symbolic proof.

## 7. Exact projection-tight theorem by independent owner axes

A second argument addresses the boundary where the earlier necessary projection bound q<=(y-1)(z-1)-(p-1) becomes equality. Unlike the column-completion theorem, it needs NO helper capacity, and no restriction p<=y or p<=z.

Let d>=p>=1, y,z>=2, gamma=p, beta>=p, p<=(y-1)(z-1)+1. Set D=d-p and

    q0=(y-1)*(z-1)+1-p,
    H0=D*(y+z-2)-y*(beta-p).

**Theorem 3.** At q=q0 the exact generic codimension is max(0,H0). In particular all these mixed profiles at or above their dimension-count budget are full. If H0<=0, adding any q>=q0 preserves fullness. This theorem includes d=p, overownership in B and C, all remainders O modulo d-1, and any beta. It is not conditioned on Theorem 1 or 2. It uses the previously proved pure two-arm formula (row-Gale manuscript Section 3; general-width manuscript Appendix gives its 3D core).

Proof. Split A as p independent scalar axes and a D-dimensional complement A'. Put owner i's actual A factor on its i-th scalar axis. Put the beta-p ordinary B-only arms in A'. All C arms are owned. Keep every owner (b_i,c_i) and every exterior A-probe pair freely generic. In the i-th scalar slice of a dual tensor, the owner's B and C arms annihilate the row and column along b_i,c_i. Every other owner contributes its A-arm scalar test on the remaining (y-1)*(z-1) rectangle, and each exterior A-only arm contributes one scalar test there. The p-1+q0=(y-1)*(z-1) projected decomposable tests are generic independently after fixing b_i,c_i. Coordinate products give an actual independent-set witness. This works separately for every i, even if p>y or p>z, since it uses no independence of the full owner B/C lists. Each rank witness lifts to a nonzero polynomial on the same common actual B,C factor space, so the finitely many scalar slices vanish simultaneously.

The A' block is exactly a pure two-arm problem: beta'=beta-p B arms, plus Q=q0+p=(y-1)*(z-1)+1 A-probes. Its pairs are free actual factors, including the p owner pairs which are merely A-only probes on A'. They never enter the B arms on A'. The relevant pure formula in dimensions (D,y,z) gives residual [D*y*z-y*beta'-D*Q]_+=[H0]_+ if beta'<=(z-1)D, since Q<=y(z-1). For beta'>(z-1)D the pure rank theorem gives zero since Q>=y; H0<=0 there as y(z-1)>=(y+z-2). For D=0 simply omit the block and any superfluous B-only arms (padding is allowed). The pure rank open and all scalar-slice opens coexist. The block splitting uses genuine partial-arm contributions since any A-probe may vary its A coordinate within each separate A summand.

The original mixed expected residual at q=q0 is precisely max(0,d*y*z-y*beta-z*p-d*(p+q0)+2*p)=max(0,H0). Thus the construction attains the universal counting bound for all beta. This proves the exact generic equality. This is a different sufficient theorem from the helper-line construction, with no constraint on the number of owners relative to y or z. For q>q0 and H0>0, we do not assert generic equality by padding: that would not follow.

### Consequence at arbitrary multiplicity and original perfect budget

Choose arbitrary d>p>=1, y,z>=2, p<=Q=(y-1)*(z-1)+1. Require p|Q and y*p divides (d-p)*(y+z-2). Set alpha=Q, gamma=p, beta=p+(d-p)*(y+z-2)/y. Then these counts are multiples of p, H0=0, and Theorem 3 is full. Apply the p-owner grid assembly in Section 5. Every choice whose sorted dimensions satisfy the official range is a proved original H3 format at the exact n, with no line-capacity requirement. This is an arithmetic sufficient condition, not all perfect budgets.

In particular take p=1, any d>=2,y>=2,z>=4 with y dividing (d-1)*(z-2). Original sorted dimensions are

    a=z, b=y+(d-1)*(y+z-2), c=d*((y-1)*(z-1)+1).

Indeed b-z=(d-2)*z+d*y-2*(d-1)>0, c-b is positive at y=2 (equals z-2) and increases by d*(z-2) for each unit increase of y. Also (a-1)*(b-1)-c=(d-1)*(z-1)^2-d>0. S=a+b+c-2=d*y*z, n=alpha*beta. This is an unbounded exact-budget family that does not depend on the column-theorem gates. For example d=5,y=3,z=5 gives (5,27,45), n=81. More generally z=2+y*t (z>=4) ensures the divisibility for all d,y. No claim of novelty relative to other previously solved original formats.

The retained pure theorem dependency is explicit. The 3D core proof in Appendix of `friedland_h3_general_width_PROOF.md` was reread this turn; it obtains a genuine compatibility matrix and proves rank by recursive simple poles. The general pure theorem in the immediate row-Gale predecessor extends it to the full range. It is not independently Lean-validated here. `tight_check.py` tests Theorem 3 on literal factor specializations with separate owner axes, including p>min(y,z).

## 8. General column-bin allocation: multiple intermediate columns and shared probes

The single-intermediate construction is only a convenient closed gate. Here is a stronger symbolic allocation theorem using the same actual column specialization, not a numerical approximation.

Keep d>=3, 1<=p<=gamma<y, h=y-gamma, p<=z. Choose L>=0 and arbitrary primary column dimensions k_j in [2,d] for the z-p-L non-owner primary columns. Owner columns j<=p have k_j=d-1; helper columns have dimension 1. Require K=sum_j k_j+L=dz-beta, where the sum is over all primary columns. Let H=yK-z*gamma-p*(d-2). (The dimension of W and the preliminary residual count are as before.)

Choose any of the following partitions into bins:

- For each of h unmarked layers, partition all primary columns into bins such that sum k_j<=d within each bin.
- For each marked row i<=gamma, partition all primary columns except its own owner column (if i<=p) into bins such that sum (k_j-1)<=d-1 in each bin.

Let M be the number of all bins. Put S=H-hL (primary residual dimension) and R=dM-S. For every bin, its deficit is d minus its occupied size. Thus R is the sum of all deficits. If L>=d and R<=hL, then the exact generic codimension is [H-dq]_+ for arbitrary q. The weaker fullness gate of Theorem 2 also applies with these new deficits. In particular any bin partition with M<=floor(H/d) automatically meets the total deficit inequality; if L>=d all individual deficits fit.

Proof. The same true B-arm pencil is realized by assigning each primary column's annihilator basis at its corresponding C coordinate, and each independently generic primary U_j may have any specified k_j; owner columns are H_j. Each bin is ONE actual A probe. For unmarked bins its C vector has support on all the primary columns of the bin and the assigned helper columns. Their subspaces U_j are in direct sum in A* by genericity if the total primary dimension is <=d. For marked bins in row i, after all unmarked layers are read, the primary values lie in the U_j intersect H_i, each of dimension k_j-1. They are in direct sum in H_i if their total dimension is <=d-1: conditional on H_i the generic non-owner U_j intersections are independent generic subspaces of the specified dimensions, and the owner columns H_j intersect H_i in independently generic hyperplanes of H_i for j!=i. This follows by choosing arbitrary such intersection subspaces and lifting them to the ambient factor (for H_j lift its defining functional from H_i; for U_j extend by one direction outside H_i). Each required independence is a nonempty open on the common actual parameter space, so all bins meet simultaneously. The independently generic helper lines then complete each bin to a direct sum. Assign helper incidences by the same cyclic schedule. Choose the B vectors as before, all unmarked projections full-spark, and marked bin B vectors equal to b_i plus their independent unmarked projections. Each primary column occurs once per unmarked layer, hence sees h independent unmarked evaluations, and once per relevant marked row. Sequential decoding kills all primary values and all hL helper values. As in Section 3, the prefix argument is valid since only the last helper-only probe can have fewer than d outputs under L>=d. This proves the arbitrary-bin theorem.

A simple explicit improvement: write O=(d-1)u+v+(p-1)(d-2) with 1<=v<=min(floor(d/2),p-1,d-2). Instead of the one intermediate column of dimension v+1, use v intermediate columns of dimension 2 and L'=z-p-u-v helper columns. Pack the v dimension-2 columns together in one unmarked bin (2v<=d). In each marked row distribute these v dimension-one intersections among distinct owner-column bins (each previous size d-2), possible since at least p-1 such bins remain. No separate marked intermediate bin is needed. All other bins are unchanged. Thus M falls by exactly gamma compared with the one-intermediate scheme, at fixed H; the stronger gate is simply L'>=d and dM<=H. This supplies profiles for which the original single-intermediate gate fails. No assertion all H3 allocations meet any such bin condition.

Theorem 3 also has a subabundant extension: for 0<=q<=q0, beta-p<=(z-1)(d-p), and E'=D*y*z-y*(beta-p)-D*(q+p)>=0, the same independent-owner-axis specialization gives exact generic residual p*(q0-q)+E'. Each scalar rectangle has q0-q remaining dimensions and the pure complement is in its balanced sector because q+p<=Q<=y(z-1). The sum is the original dimension-count bound. Again there is no claim that this establishes full rank beyond the stated saturation boundary; it identifies where any next deformation must transfer spare constraints from the pure complement to the scalar rectangles.

## 9. Rounded original H3 intervals by rank-preserving projection

The preceding tight family also gives an unbounded family with genuinely NON-perfect rounded budgets. Take d>=2,t>=1,y>=t+2, set z=2+y*t, beta=d+(d-1)*t, alpha=(y-1)*(z-1)+1. Section 7 proves the original perfect format (a,b,c)=(z,y*beta,d*alpha) at n=alpha*beta. Here a+b+c-2=S=d*y*z and a+b-2=d*y*(t+1).

For any integer m>=1 with c-m>b and

    m*(y*beta*(t+1)+1) < d*y*z,                              (10)

the projected format (a,b,c-m) is also strict H3 and its dimension-count ceiling is STILL n. Indeed, subtract the new unrounded dimension-count value from n:

    n - ab(c-m)/(S-m) = m*ab*(a+b-2)/(S*(S-m))
                         = m*y*beta*(t+1)/(d*y*z-m).

This is strictly between 0 and 1 exactly under (10). The fixed full original Jacobian projects onto the smaller tensor product, and the images of its genuine tangent arms are the genuine tangent arms at the projected factors (allow zero factors). Thus n remains a valid upper bound, and the bounded-integer specialization lemma in Section 5 applies anew. These are rounded instances, not repeats of perfect local counts. At least m=1 is available for all stated d,t,y: beta<d(t+1) and z>= (t+1)^2+1, so (10) holds; c-b>=z-2>1. In particular t=1 and arbitrarily large y yield intervals of m growing without bound, since the right hand side is quadratic in y while the coefficient of m on the left is linear in y. No claim of previously unsolved status for every such projected format.

## 10. Exact limitation of uniform cell architectures

For any strict H3 format with PRIME dimension-count n, one has n>c>=a,b, because abc/(a+b+c-2)>c follows from c<(a-1)(b-1). A uniform grid with p owners per cell and n=p*s_A*s_B*s_C then has either p=n and one cell, or p=1 and s_A*s_B*s_C=n. In the latter case some split count is n, impossible because every axis dimension is smaller than n. In the former case the present owner-axis and helper-line theorems cannot apply (p>d and p>=y in any orientation). Thus no general proof can use these particular uniform cell criteria alone. E.g. (4,5,8) has n=11. This is an obstruction to an architecture, not to the H3 statement or to the previously developed pure Gale/routing arguments. A complete proof must establish further all-format constructions, including uneven owner distributions or direct correlated Gale maximality.

## 11. Executed controls and provenance update

The provided paired-completion archive and multi-slot archive were additionally materialized; their principal theorems were reviewed for overlap. They cover different mixed regimes (notably alpha,gamma>=y for the paired theorem, and high-defect pure Gale specializations for multi-slot); the present helper constructions allow gamma<y and the projection-tight theorem can allow overownership as well. No claim of priority over the much larger prior GitHub archive. Targeted repo code searches for the phrases `projection-tight` and `column completion` produced no results; this is not evidence of absence of related mathematics. The official H3 page and child status were actually retrieved. The files `verification.log`, `tight.log`, `bin.log`, `rounded.log` document exact executed modular/arithmetical controls. They are checks, not general proofs. The symbolic results are not yet formalized in Lean.
