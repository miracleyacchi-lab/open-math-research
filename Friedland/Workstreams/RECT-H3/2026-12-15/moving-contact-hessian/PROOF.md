# Moving-contact Hessian constraint for strict rectangular H3

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Date 2026-12-15. Previous fixed research commit 7fe6a581168a37a7a54b99521214dc6bac3c16d7 (dual-contact-collective-span). This proof is independent of earlier normal-rank and dual-span inequalities, and uses no H2 result. The comparison with main returned 41 ahead commits. The current parallel PROOF_TRACE blob is 274b920a2b6aa94d6e326d1bdf9ce9b6d77b013e. Full H3 remains open.

## Definitions and exact reduction

Work over C. Let 4<=a<=b<c<(a-1)(b-1), L=a+b-2, r=ceil(abc/(L+c)), E=ab-r, h=r-c>0, S=r(L+c)-abc>=0, d=E-L>=0. The target is surjectivity of the tangent map for r points followed by the integer-grid lifting. Assume generic rank deficiency nu>0. Write mu=S+nu for the dimension of the relation space after removing the two trivial scaling directions per point.

Choose affine charts x_i+u_i, y_i+v_i with u_i in X_i' complementary to C x_i and v_i in Y_i' complementary to C y_i; allow z_i+w_i with w_i arbitrary in Z. The polynomial map f=sum_i (x_i+u_i) tensor (y_i+v_i) tensor (z_i+w_i) has derivative Df of source dimension r(L+c). Its image is exactly the sum of the original tangent spaces. Let N be its annihilator, R=ker Df. For generic configurations both are bundles of constant rank; their total spaces are irreducible over the irreducible open base. Label symmetry is intrinsic (chart changes act by isomorphisms). In particular, the generic local projection dimensions of R are equal for every label; generic nonzero T in N has common slice rank k at all labels. If a generic slice were identically zero for one label, by symmetry it would be zero at all labels, and the spanning z_i would imply T=0. Thus 1<=k<=a-1.

For T in N let F_i=T(-,-,z_i), P={T(-,-,z):z in Z}, p=dim P. Let K_i denote forms in P with left x_i and right y_i in the kernels (in this paragraph only P cap K_i is meant). Then ell=rank J_i=p-dim(P cap K_i), where J_i:Z -> (X_i' direct sum Y_i')* is J_i(w)=(T(-,y_i,w), T(x_i,-,w)). Hence ell<=p-1, since F_i is nonzero in this kernel. Set A=a-k, B=b-k; t is the dimension of the restriction of P to ker F_i^T x ker F_i. All P vanish at (x_i,y_i).

## The moving-contact Hessian identity

At a point of the open constant-rank locus, extend any relation R0 in ker Df locally as a holomorphic section of the kernel. Differentiate Df R0=0 in an arbitrary parameter direction delta and pair with fixed T in N. The term Df dR0 vanishes under T. Thus T(D^2 f(delta,R0))=0. Since delta is independently variable at each label, every local component (u_i,v_i,w_i) of every relation lies in the radical of the Hessian
    H_i = [[H0,J_i],[J_i^T,0]],
where H0 on V=X_i' direct sum Y_i' is the symmetric off-diagonal form with blocks F_i and F_i^T, of rank 2k. There is no assumption of independence of the normal spaces. This step uses variation of x_i and y_i as well as z_i, not merely variation of Gale coefficients.

Let W=ker J_i^T in V, ell=rank J_i, rho=rank(J_i^T|rad H0). For any u in V, there exists w with (u,w) in rad H_i iff u in W and H0(u,W)=0, because im J_i=ann(W). Therefore the projection of rad H_i to V is exactly rad(H0|W). In particular if e denotes the dimension of the projection of the full global relation space R to the local pair (u_i,v_i), then
    e <= L-ell-rank(H0|W).
The identity rank H_i=2ell+rank(H0|W) follows by the same projection and the vertical kernel of J_i. For the restriction, the image of W in V/rad H0 has dimension 2k-ell+rho, since dim(W cap rad H0)=L-2k-rho. On this quotient H0 is nondegenerate. Its restriction to a subspace of dimension m has rank at least max(0,2m-2k), since the radical lies in the orthogonal complement of dimension 2k-m. Thus
    e <= L-max(ell,2k-ell+2rho).
In particular e+k+rho<=L, e+ell<=L, e+2k+2rho<=L+ell. All of these hold for every annihilator at a generic configuration, with its own ranks.

## Normal restriction strengthens the Hessian inequality

The radical of H0 is the direct sum of the left/right slice kernels modulo the radial x_i,y_i. The dual map of J_i^T on this radical is the restriction of P to the row x_i x ker F_i and column ker F_i^T x y_i. Its rank is rho. The subspace of bilinear forms on the A by B kernel pair vanishing on both these marked row/column subspaces has dimension (A-1)(B-1). Consequently
    rho >= rho0=max(0,t-(A-1)(B-1)).
This uses the actual marked factors and is valid even when P is not contained in any fixed-rank variety.

## Global relation dimension gives lower bound on e

Let M=span{x_j tensor y_j} in X tensor Y. For general pairs these r vectors are independent (a coordinate specialization proves the nonzero minor). At each i the pair tangent space intersects M in just C(x_i tensor y_i): modulo the pair tangent, the other r-1 vectors are independent because their projections are general rank-one tensors in (X/Cx_i) tensor (Y/Cy_i), and r-1<=(a-1)(b-1). Here r<=ab-L follows directly from c<ab-L-1. Thus the map from (u_i,v_i) to q_i=[u_i tensor y_i+x_i tensor v_i] in (X tensor Y)/M is injective.

A global relation satisfies sum_i q_i tensor z_i=0. If q_i=0 at a specified h=r-c labels, the remaining c z_i are independent, so all q_i=0, then all u_i,v_i=0. Finally independence of the x_i tensor y_i gives w_i=0 for every i. Hence any h local pair projections jointly determine the relation. Since their ranks are all e generically, mu<=h e. Put e0=ceil((S+1)/h). Defect implies e>=e0.

Combining the inequalities yields the following necessary conditions, valid for arbitrary strict H3 parameters and all generic obstruction types:
    e0+k+rho0<=L,
    max(0,rho0,e0+2k+2rho0-L)<=ell<=min(p-1,L-e0),
    nu<=h*(L-max(ell,2k-ell+2rho))-S.
In particular p>=1+e0+2k+2rho0-L, and t<=AB+k-1-e0. The same argument applies with axes permuted, since r-1 is below each pair quotient dimension. No finite computation is used for these inequalities.

For comparison, the elementary contact lower bound is ell>=max_j ceil((p-d_j)/j), d_j=max(0,(a-j)(b-j)-(r-j)). Indeed the common kernel at j labels has that dimension by independent generic rank-one evaluations after quotienting the first and second axes by those labels; intersection of j subspaces of P of codimension ell has dimension >=p-j*ell. Also rank k slice existence requires r<=k(L-k): after fixing x_i,y_i, the rank-k variety has affine dimension k(L-k); each of r-1 independent general rank-one evaluations cuts dimension by at least one outside zero, so a nonzero solution requires dimension >=1. This argument follows by successive general hyperplanes from the basepoint-free (off zero) rank-one evaluation family, not by treating them as arbitrary linear forms.

## Independent complete proof on an already covered infinite family

For every integer a>=4 set b=a+1,c=(a-1)^2. These satisfy the strict H3 domain. The denominator L+c=a^2 and the unrounded rank is a^2-a-1+1/a, so r=a(a-1). Then E=2a, d=1, h=a-1, S=a(a-1), and e0=a+1. The inequality r<=k(L-k) forces k=a-1 because at k=a-2 the product is (a-2)(a+1)=r-2 and it increases for 1<=k<=a-1. But e0+k>L=2a-1. Contradiction. Thus the actual tangent map is onto throughout this infinite family, independent of the previous d=1 proof.

Grid lift: the original unrestricted tangent map has entries of total degree 2 in point coordinates. A nonzero abc by abc minor has degree <=2abc and cannot vanish on every point of {0,...,2abc} in each coordinate (induction using univariate roots). This gives exactly the Fin D witness with D=2abc+1, without changing r. This family is not counted as new coverage because the archived d=1 results already cover it.

## Regressions and limitations

Executed local exact rank regression over F_1009 (1,572 Hessian blocks): rank H=2ell+rank(H0|W), projection radical equality, and both lower/upper rank estimates all passed. Arithmetic family checks a=4..10000 (9,997) passed. Sample candidate counts, comparing only the elementary contact/rank bounds with the added Hessian constraints (NOT the union of all prior screens):
(4,5,9): 4 -> 0; (5,6,7): 65 -> 60; (8,8,9): 169 -> 167; (10,10,11): 369 -> 369; (10,10,40): 734 -> 734; (10,10,75): 12 -> 7; (10,20,21): 1325 -> 1324; (10,20,60): 3365 -> 3364; (10,50,75): 10801 -> 10800; (20,20,300): 487 -> 462; (20,30,31): 6692 -> 6691; (30,30,200): 99958 -> 99958.
These are candidate triples (p,k,t), not solved formats or independent confirmations of actual defects. No new globally uncovered H3 format established. No Lean/checker/official submission or independent review. Next: use simultaneous radical conditions for all annihilators T at each label, and seek a lower bound for the rank of the stacked Hessian restricted to the actual contact image, rather than assume the annihilator family is generic. Need a proof exploiting the dependence between labels to handle large p,t and all negative-budget layers.

Sources: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 ; https://arxiv.org/abs/1403.4157 (Terracini/contact-locus context). The moving-contact rank estimates above are derived here, not attributed to those papers. Novelty beyond the archived work/literature is not certified.
