# General j mixed Gram differential rank stratification

Status: standalone exact rank-strata lemma. It generalizes the two-velocity estimates used in the audited/proposed low-syzygy proof. No Buchsbaum–Rim extension over the nonfree skew quotient is asserted for j≥3.

Let V=⊕ V_i, dim V=L, largest original block h. Let j≥1 and assume
L≥2 j(j+1) h+j.
For a velocity matrix X∈Mat_{L×j}=V^j and direction matrix Y, define the mixed Gram differential
Φ_X(Y)=mixed off-diagonal original-block coordinates of XY^T+YX^T.
Write e(X)=rank Φ_X. We prove a finite constructible stratification, refined by exact e, for which
codim(S in Mat_{L×j})+e(X)≥jL−binom(j,2),
and more precisely on rank(X)=a,
codim(S)+e(X)≥jL−binom(j,2)+binom(j−a,2).       (1)
Known kernel on generic full-rank X consists of all skew rotations Y=X A, A^T=−A, dim binom(j,2); the generic differential rank is exactly jL−binom(j,2).

## 1. Remove zero columns and stratify support rank reductions

On rank(X)=a, an invertible scalar change of its j columns (contragredient on Y so XY^T+YX^T unchanged) reduces X to [U,0] with U L×a full column rank. The a active Y columns bear the mixed Gram differential for U; the j−a other Y columns are free kernel dimensions. In particular e(X)=e_active(U). Rank-a matrices parameterized by U full column rank and C a×j full row rank via X=U C have constant GL_a fiber dimension a². Their rank stratum codim in all matrices is (L−a)(j−a). Conditions on aggregate row-block ranks of X are exactly those on U, so relative codim counts may be performed in the open L×a full-column-rank U space.

For any subset of original blocks, call its aggregate rank-full if the restricted active U rows have the current full column rank. An aggregate rank-b group can always be witnessed by at most b original blocks (choose b independent coordinate rows and include their blocks). Starting with all blocks of U of rank a, perform the following finite procedure. If remaining blocks of rank b contain three disjoint rank-b aggregate groups, stop. If not, remove a maximal collection of one or two disjoint rank-b groups, each chosen with at most b blocks. Their complement has rank strictly less than b (otherwise another disjoint rank-b group could be selected; if a single maximal group, the complement already has smaller rank). Iterate with this complement, decreasing b each step. Stop also when remaining rank is zero. Thus the removed union of blocks G has total coordinate dimension
s≤2(1+2+...+a)h=a(a+1)h.
Its outside block aggregate has rank b≤a, and either b=0 or it has three disjoint aggregate groups of rank b. There are finitely many possible choices of removed blocks and rank strata; choose any such sequence for each X.

The condition that the (L−s)×a outside matrix has rank b has codimension (L−s−b)(a−b) in full L×a matrix space (and hence the same bound upon intersecting the open rank-a locus). These statements remain valid for rank-a X via constant-fiber parameterization above.

## 2. Kernel bound with three good groups outside

We first verify the elementary full-rank-group lemma for any b. If B is a matrix with b active columns and its rows split into three disjoint groups each of restriction rank b, the mixed off-diagonal derivative equations for an unknown direction Z across groups are B_G Z_H^T+Z_G B_H^T=0. For any G≠H, quotient by col B_G and rank b of B_H show col Z_G⊂col B_G. Thus Z_G=B_G S_G. Cross equations give S_G=−S_H^T, and the three groups force all S_G one common skew matrix. Any leftover blocks may be included in one group without reducing its rank. Therefore the full mixed kernel has exactly binom(b,2) dimensions on such a three-group configuration; all skew rotations indeed vanish even in within-group mixed entries.

Return to U rank a with removed block union G and outside rank b. Choose a scalar GL_a change to write U=[A,B] with B_out=0 and A_out full column rank b. By global full rank a, B_G has full column rank a−b (since the B columns are independent and supported in G). Split active direction matrix Z=[Z_A,Z_B]. Outside mixed equations involve only A_out,Z_A,out. If b>0, the three-group lemma gives Z_A,out=A_out S for a skew b×b matrix S. The G/outside cross equations are
(Z_A,G + A_G S^T) A_out^T + B_G Z_B,out^T=0.
Projecting to quotient by col B_G and using rank b of A_out forces
Z_A,G=−A_G S^T+B_G T
for a unique (a−b)×b matrix T. Substitution and full column rank of B_G give Z_B,out=−A_out T^T. The remaining Z_B,G is arbitrary in an s×(a−b) space before imposing any further within-G equations. Thus
dim ker Φ_active ≤ binom(b,2)+b(a−b)+s(a−b) ≤ binom(a,2)+s(a−b).
If b=0, all U supported in G. Cross equations U_G Z_out^T=0 give Z_out=0; Z_G arbitrary sa variables. The same bound holds (the sharper displayed first expression is sa). If b=a initially, G empty, the three-group lemma gives exactly the usual skew kernel.

Therefore e(X)≥aL−binom(a,2)−s(a−b). Under L≥2j(j+1)h+j, we have L−s−b≥s, so the relative rank-stratum codimension (L−s−b)(a−b) compensates at least the excess s(a−b) kernel dimensions. Including rank-a codim:
codim(S)+e ≥(L−a)(j−a)+aL−binom(a,2)
=jL−binom(j,2)+binom(j−a,2).
This proves (1) for each stratum refined by exact e. Generic X has three disjoint full-rank j aggregate groups because our size assumptions allow choosing three disjoint sets of blocks each coordinate sum≥j; generic matrix restricts full rank to each. Hence actual generic e=jL−binom(j,2).

## 3. Expected degeneracy codimension for generic projected Jacobian

Let Q be a generally chosen r-tuple of mixed quadrics, r≤L and r≤jL−binom(j,2). The polynomial matrix [H_Q(v_1),...,H_Q(v_j)] is Q composed with Φ_X. At a fixed X of mixed rank e, generic Q rows are arbitrary on the image. For e≥r, its rank≤r−1 parameter codim is e−r+1. By (1), total incidence codim is at least
jL−binom(j,2)−r+1 + binom(j−a,2).
For e<r, rankdrop automatic but the stratum codim itself is at least the same expression by e≤r−1. Finite stratification and fiber dimension therefore show that for a general Q, rankdrop restricted to rank(X)=a has ambient codimension at least
jL−binom(j,2)−r+1+binom(j−a,2).
In particular generic rank is r, and its overall maximal-minor rankdrop has codim≥n0−r+1 with n0=jL−binom(j,2), the expected codimension **after** quotient by generic skew directions. This is stronger than a bound for just generic full-rank X.

## 4. Why general low-degree syzygy conclusion does not yet follow

The global linear skew map is S(-1)^{binom(j,2)}→S^{jL}, A↦XA (A skew). It is injective over the polynomial fraction field. At a fixed X with kernel dim d=j−rank(X), its kernel has dimension binom(d,2): a skew matrix with image in ker X belongs to wedge² ker X (identify skew matrices with skew tensors); conversely every such skew tensor maps zero. Thus for j≥3 the quotient by skew is locally free on rank(X)≥j−1 open, but not globally a vector bundle; the singular/drop locus rank≤j−2 has determinantal codim 2(L−j+2). Across that locus, the generic quadratic projected Jacobian rankdrop estimate in §3 is even stronger by at least one, but the skew quotient itself loses freeness. The j=2 case is special: the skew inclusion is just a nowhere-zero tautological line on projective space, so the earlier BR/Omega cohomology proof legitimately applies. For j≥3 the expected grade on the locally free open is not by itself a global BR resolution, and extending low-degree syzygy vanishing requires further module/depth/cohomology arguments across the singular skew-image locus. No such extension is claimed in this note. This preserves the exact general rank-strata result independently of any unproved syzygy generalization.
