# Partial-excluded gauge scalar cross codimension with nonzero low-rank source diagonal

Status: proposed exact standalone incidence lemma for fixed actual operators, independent audit requested. It addresses the genuine all-but-one sparse gauge capacity failure at fixed L=Kc² when c near complementary slope; does NOT yet close own-nonzero diagonal relation types or prove the full quadratic gate. It gives a small linear loss proportional to source diagonal correction rank, not a threshold shift by that rank.

Let V_i,V_l each dim L, mixed symmetric coefficient systems independently variable conditional true joint actual known data, max original block h. Let fixed offdiag A=A_il:V_l→V_i rank>=r; B=A_li:V_i→V_l arbitrary; own source correction A_ll rank m0 (possibly 0), write A_ll=U P0 with U:C^{m0}→V_l injective, P0:V_l→C^{m0} surjective, P=row P0⊂V_l*. Own target A_ii arbitrary (not needed). Scalar symmetric principal block
M_lambda = [[D_i,C],[C^T,D_l]]
with D_l=H_l A_ll+A_ll^T H_l, C=H_i A + B^T H_l (orientation rows i, cols l), D_i=H_i A_ii+A_ii^T H_i.
Assume 2m0<=r and L-r-2m0-h>=0. For s<2r, put a=r-floor(s/2)>0. Then the locus rank M_lambda<=s in the product of mixed Hessian coefficient spaces (H_i,H_l) has codim at least
a(L-r-h-2m0)+a(a+1)/2.
Uniform every fixed A,B,A_ll,A_ii. All impossibility cases only stronger.

## 1. Source diagonal row-space geometry

Choose a fixed r-plane R⊂row A (e.g. span r independent coordinate rows), so no extra R parameters beyond finite chart choice of A. Set G=H_l U (m0 columns), D_l=G P0+P0^T G^T. For H_l stratify
w=dim ker(G mod(P+R)), z=dim ker(G mod P), so 0<=z<=w<=m0.
Let u=rank D_l. Then u>=2(m0-z): in bases with P first m0 coordinate covectors, diagonal block on their annihilator zero, cross rank rank(G mod P)=m0-z, giving paired principal rank≥twice cross. Also row D_l⊂P+im G. Mod P, intersection (P+im G)∩R projects into intersection im(G mod P) with (P+R)/P, of dimension w-z (kernel of further quotient on its image). Add dim(P∩R)<=m0. Thus dim(row D_l cap R)<=m0+w-z.

Restrict A to ker D_l. Its rank is at least r-dim(R cap row D_l)>=r-m0-w+z = R0, nonnegative by 2m0<=r. Proof via restriction of the r independent row vectors spanning R to kerD_l, kernel exactly rowD_l∩R. Choose R0 independent input directions in kerD_l giving injective restriction of A (finite canonical linear algebra charts; depending H_l allowed conditional count).

For fixed H_l, choose basis in V_l separating D_l into invertible rank-u block plus zero kernel block (symmetric congruence over C). Schur-eliminate invertible pivot in full M. Cross to kerD_l unchanged because D_l cross between pivot/kernel zero. Remaining matrix has zero kernel-side diagonal, so rank M≥u+2 rank(C|kerD_l). Hence if rank M<=s, rank of cross restriction <=floor((s-u)/2)<=floor(s/2)-m0+z = r-a-m0+z. If this bound negative, impossible. On chosen R0 directions deficiency at least R0-(r-a-m0+z)=a-w. For w<a, gives actual mixed shifted-cross incidence on injective A image of dimension R0 with H_l fixed.

## 2. Cost in H_l and conditional H_i, exact compensation

H_l condition w: there exists w-plane W0 in im U such that H_l(W0)⊂P+R. Equivalently mixed H_l bilinear vanishes on W0×ann(P+R), dimension of second space >=L-r-m0 (since dim(P+R)<=m0+r). Uniform MixedSpan cost >=w(L-r-m0-h)-binomial(w,2) for fixed W0, vary W0 in m0-plane dimension w(m0-w). Thus H_l codim at least
w(L-r-2m0-h)+w(w+1)/2.
This is a true mixed condition, no arbitrary symmetric shift or row-map genericity. Intersect exact w,z stratum can only increase codim. If w=0 no cost.

If w<a, fix H_l in stratum, choose R0 injective cross columns after D_l elimination as above. Rank deficiency d=a-w, mixed evaluation cost via kernel plane >=d(L-R0-h)+d(d+1)/2, as in earlier cross lemma. Shift from fixed H_l unrestricted; inconsistency only stronger. Add H_l cost and H_i fibre codim:
= a(L-r-h)+a(a+1)/2 + m0 a - 3m0 w - z(a-w)
>= a(L-r-h-2m0)+a(a+1)/2,
since z<=m0,w<=a imply extra >=m0 a-3m0 w-m0(a-w)=-2m0 w>=-2m0 a. (Exact algebra: L-R0=L-r+m0+w-z; quadratic pieces lose w(a-w), canceled by (a-w)w term.) If w>=a, use H_l cost alone, monotonically increasing in w because L-r-2m0-h>=0, gives same lower bound at a. Finite w,z rank strata and actual constructible fibre dimension complete proof. m0=0 recovers usual zero-diagonal cross estimate.

## 3. Independent row tests and genuine partial gauge scope

For independently generic Q_i,Q_l row tuples conditional true known jets, each independent scalar coefficient combination lambda yields independent mixed Hessian pair; multiple independent lambda tests cost sums of above. Allow operator maps arbitrary within actual necessary parameter dimensions, count full A and B if needed (not selected column reductions, because kerD_l varies with H_l), rank-m0 A_ll etc. Generic projective test-subspace lemma gives uniform spectrum strata once exact budgets verified. This lemma establishes fixed-operator cost only.

In sparse c=bj+d+1 near complementary d, actual B dedicated onto and shared sum rank min(pk,dr) from *genuine* smaller-state induction when available. If shared image from all sites excluding l has cokernel m=max(0,dr-(j-1)k), choose shared right inverse filling quotient through an m-plane in K_l and remaining through other sites. Then correction at source l lies in this m-plane (rank<=m), independent of dedicated section choices. If all own dedicated coefficients zero, A_ll=that low-rank K-valued correction, so lemma applicable without impossible full exclusion. Actual A_il rank>=r via nonzero dedicated projection still. At fixed L=Kc² and near q shift epsilon<=j+1, m<=c(j+1) and r>=jL/c, so m/r<= (j+1)/(K j)≈1/K; linear cross codim loss small relative L. When original exclusion fails, j large relative K and complementary e small, cross spectra often have ample ideal margins. Need explicitly prove full smaller-state B subset ranks (can't use same-d unresolved theorem) and aux budgets; exact own-nonzero correction fibre/spectra still separate. No O(c²) all-residue closure claimed from this lemma alone.
