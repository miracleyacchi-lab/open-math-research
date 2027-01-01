# Genuine vector Gale/product-grid perfect coefficient extension by h free labels (conditional base)

2027-01-01 JST. Symbolic exact extension lemma for mixed first-vector relations j, arbitrary h>=1,j>=1. If a genuine perfect coefficient isomorphism for t=h+j owners is established, it persists after adding h free core coordinates in any row/column distribution, with d increased by j. No conjectural generic subspace substitution, no rank claim for a missing base, no finite tensor seeds. Independent mathematical review requested.

## 1. General polynomial extension and true jet criterion

Let t=h+j. Fix nonzero columns a_i∈C^j of a full-row-rank j×t matrix. Let F_i monic of degree L, all F_i(0)!=0. Assume integer d>=1 with h*d=j*L and the actual coefficient map
   T0: ⊕_{i=1}^t C[X]_<d -> C^j⊗C[X]_<L+d,
        (L_i) -> sum_i a_i⊗F_i L_i
is an isomorphism. Source and target equal dimension td=j(L+d). Take monic G_i(Y) degree h, and suppose the genuine jet map
   J: ⊕_i C[Y]_<j -> C^j⊗C[Y]_<h+j,
       (W_i) -> sum_i a_i⊗G_i(Y) W_i(Y)
is an isomorphism. Put G_i^s(X)=s^h G_i(X/s), a monic homogeneous-in-(X,s) polynomial with G_i^0=X^h. Then over C(s) the map
   T_s: ⊕_i C[X]_<d+j -> C^j⊗C[X]_<L+h+d+j,
        (L_i) -> sum_i a_i⊗F_i G_i^s L_i
is an isomorphism, also dimensions equal: h(d+j)=j(L+h).

Proof by valuation, which avoids unjustified simultaneous independent jet corrections. If a nonzero rational kernel vector L_i(s,X) exists, multiply by a common s power (after using Laurent expansions) to make every coefficient formal power series at0, with some coefficient nonzero at0. Denote V_i(s,X)=F_i(X)L_i(s,X). At s=0, the identity divides by X^h to give sum a_i⊗F_i L_i(0,X)=0. At least one L_i(0,X) nonzero. If every V_i(0,X) divisible by X^j, then every L_i(0,X) divisible by X^j (since F_i(0)!=0). Divide the identity by X^j; now all coefficients L_i(0,X)/X^j have degree<d, so T0 injectivity gives all zero, contradiction. Therefore some V_i(0,X) has a nonzero coefficient of X^k for k<j.

Let w=min_(i,k) (ord_s coeff_X^k(V_i)+k), for nonzero coefficients. All valuations nonnegative, and preceding fact gives w<=j-1. Substitute X=sY into the original kernel identity and divide by s^(h+w). Each polynomial V_i(s,sY)/s^w has coefficients formal power series; taking their constant s terms gives W_i(Y) of degree<=w<j (terms k>=j have order> w), not all zero by min definition. Kernel identity limit is sum a_i⊗G_i(Y) W_i=0, contradicting actual J injectivity. Thus T_s injective over C(s); square dimensions give iso. Its original coefficient determinant polynomial is nonzero => complex nonzero generic s actual iso. If G_i(0)!=0, new F_i G_i^s nonzero constants persist.

## 2. Exact jet isomorphism at Vandermonde Gale specialization

For arbitrary h,j>=1, t=h+j, choose t distinct nonzero complex lambda_i and columns
   a_i=(1,lambda_i,...,lambda_i^(j-1))^T,
   G_i(Y)=(Y-lambda_i)^h.
These columns have full row rank. We prove J is an isomorphism. Expand W_i(Y)=sum_{l=0}^{j-1} w_{i,l}Y^l. For each fixed l transform the t coefficients w_{i,l} by the invertible ordinary Vandermonde moment map
   m_{l,p}=sum_i lambda_i^p w_{i,l},   p=0,...,t-1.
Output coordinate r∈[0,j-1], Y-degree k∈[0,t-1], is
   sum_{l=0}^{j-1} (-1)^(h-k+l) binom(h,k-l) m_{l,h-k+l+r}.
A binomial outside 0<=k-l<=h is zero, so all nonzero moments indices are between0 and h+j-1=t-1. Group rows and columns by integer s0=h-k+r, moment p=s0+l. Each row block s0 uses exactly columns l with 0<=l<=j-1 and 0<=s0+l<=t-1. Its row indices r satisfy 0<=r<=j-1 and 0<=h+r-s0<=t-1, namely
   r_min=max(0,s0-h), r_max=min(j-1,s0+j-1).
Its column indices
   l_min=max(0,-s0), l_max=min(j-1,t-1-s0).
The correspondence l=j-1-r matches the sets bijectively; hence each block square. Both lists consecutive. Ignore nonzero row/column signs (-1)^(h-k),(-1)^l. With r=r_min+a, l=l_min+b (a,b indexing from0), matrix is
   binom(h, Delta+a-b),    Delta=h+r_min-s0-l_min.
For s0<0, Delta=h; for 0<=s0<=h, Delta=h-s0; for s0>h, Delta=0. So 0<=Delta<=h in every nonempty block.

Elementary strict determinant fact: for any size n0>=1 and 0<=Delta<=h, the consecutive-binomial matrix B_ab=binom(h,Delta+a-b), a,b=0,...,n0-1, has positive determinant. Proof with finite directed acyclic lattice graph vertices (time,height), steps stay or increase height by1 each time. B_ab counts paths from (0,b) to (h,Delta+a). In determinant path expansion, intersecting path families cancel in sign-reversing involution: choose earliest common vertex and canonically first two paths meeting there (fix source labels for tie), exchange their tails. Earlier segment and chosen vertex unchanged, operation involutive, endpoint permutation changes by transposition. Nonintersecting families have identity endpoint matching because path heights initially strictly ordered and each step changes by0 or1; order reversal would imply collision vertex. At least one identity nonintersecting family exists: every path increases at exactly the same Delta chosen time steps and stays otherwise, so height differences remain constant. Thus determinant counts positive number of these families. This verifies strict determinant without external sign assumptions. Therefore each moment block invertible, J iso.

More generally if G_i(Y)=(Y-beta_i)^g_r(Y-alpha_i)^g_c with g_r+g_c=h, the jet determinant polynomial in alpha,beta,a is nonzero, since specialization alpha_i=beta_i=lambda_i and above a yields iso. Hence genuine jet iso is a nonempty open condition in unrestricted nonzero alpha/beta parameter space and full-row-rank a columns. No requirement that base parameters use the same Vandermonde specialization: independent nonempty opens intersect in irreducible common space.

## 3. Actual product-grid extension and rank consumer

Take t=h+j ordinary owners with independent core coordinate labels (M,N>=t), matched centers (i,i). For arbitrary physical owner first vectors of rank h, choose any full-row-rank Gale relation matrix A with columns a_i, whose row space is the h×t owner matrix's kernel. Conversely any such A is realized by selecting h basis vectors of its kernel as rows of an owner first matrix; on generic open each owner column nonzero. This restriction is nonempty (kernel possible with all nonzero column projections), intersecting polynomial rank opens. For a given actual matched owner chart, t contractions of h first-component conormals into owner vectors are precisely tuples satisfying A-relations, and this injection into tuples is bijective onto the relation kernel. Ordinary row/col vanishing per owner and common radial moments below translate exactly into the individual K_i.

Choose nonzero independent row parameters alpha and col beta; products xi_ij=alpha_i beta_j over Omega=all core cells minus t diagonal centers. For u literal pure radial marks at successive powers as in previous projective-frame proof, P=|Omega|=MN-t, H=P-u, actual scalar kernel K ≅ C[X]_<H by weighted Lagrange whenever products distinct. Owner kernel K_i corresponds to F_i C[X]_<H-L where L=M+N-2 and
   F_i=prod_{j all cols,j!=i}(X-alpha_i beta_j)
       prod_{k all rows,k!=i}(X-alpha_k beta_i).
As before physical conormal dimension is exact kernel dimension of
   sum_i a_i⊗F_i Q_i -> C^j⊗C[X]_<H,
   Q_i∈C[X]_<d, d=H-L.
This is actual same physical labels, not independently chosen K_i or Gale eigenspaces.

ASSUME for some base h,j,M,N (M,N>=t) with h*d=j*L integer, the coefficient map T0 above is isomorphic on a nonempty parameter open for ACTUAL incident product F_i, Gale A, not an unrestricted polynomial model. This is the exact additional base hypothesis; ordinary generic rank from unrelated auxiliary witnesses alone does NOT imply it. For any g_r,g_c>=0 with g_r+g_c=h, add these many free row/col coordinates, each new actual parameter specialized to scalar s. Then each new owner incident F_i multiplies by (X-s beta_i)^g_r (X-s alpha_i)^g_c. Choose old alpha/beta,a in intersection of base iso nonempty open and jet iso open (§2, actual alpha/beta,a variable), also nonzero owner/parameters. They are nonempty opens in one irreducible domain (all old product parameters and rank-j A), hence intersection nonempty. Apply §1 to this actual factor with variable s. New coefficient determinant is nonzero at some nonzero s; gives a nonempty open in fully unrestricted new product parameters. Distinct products, nonzero first vectors and full row rank Gale can then be imposed simultaneously on same actual parameter space. Thus new L'=L+h,d'=d+j coefficient iso, REPEATABLY with no restriction on distributing h added labels between axes. Base and subsequent choices need not have matched alpha_i=beta_i; matched equality was ONLY used to establish jet determinant open nonempty.

For actual physical rank, at exact critical u=P-(L+d)>=0 (when this is nonnegative), the coefficient iso gives true marked full conormal zero, and raw tangent/aux count equals ambient because h(H-L)=j L, i.e. hP-tL-hu=0. Removing/appending aux proves all-u marked expected rank, as in previous theorem. For M,N>=t,h>=2, raw D0 nonnegative by same elementary bound, and at perfect h|jL, u integer. If h=1 or other parameters, require this explicit nonnegative u instead of assuming. New dimensions preserve M,N>=t, h,j fixed.

This result is a true physical extension from any verified base coefficient iso, not a proof that all h,j have such a base. For j=1 bases are supplied by the prior exact projective-frame theorem and scalar extension; for j>1 mixed coprime missing bases remain proof obligations. It does not directly cover nonperfect base/fractional degree cases. No universal AOP inferred and no tensor finite computation. Independent review requested of valuation, moment block invertibility/LGV, actual Gale and product parameter common opens.
