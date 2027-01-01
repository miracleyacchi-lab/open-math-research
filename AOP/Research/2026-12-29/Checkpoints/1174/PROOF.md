# Arbitrary Gale dimension j, odd total owner count: genuine mixed perfect coefficient family

2027-01-01 JST. Fully symbolic all-j proof via total nonnegative Taylor minors, superseding (not deleting) prior j2/j3/j4 individual odd-total Chebyshev arguments. No finite tensor seeds, no sequential j solving. Exact physical mixed coefficient map and all-u marked/ordinary perfect consequences. Independent audit requested. No universal AOP or Lean claim.

## 1. Exact reduction and scope

Let integers j>=1,h>=2 satisfy h>j,h>=2j-2, and t=h+j ODD. Put M=t,N=2h-j+2>=t,L=M+N-2=3h,d=3j,H=L+d=3t,E=L-t=2t-3j. The true product/Gale coefficient goal is an isomorphism
   T0: ⊕_(i=1..t) C[X]_<d -> C^j⊗C[X]_<H,
      (L_i) -> sum_i a_i⊗F_i L_i
for ACTUAL incident product polynomials F_i of degree L and actual Gale A columns, with equal dimensions td=jH.

Consume the independently checkable general-j reduction in §1 of source /tmp/aop-three-gale-even-width-perfect-mixed-base-20270101.BbG3NJ/PROOF.md SHA256 7aafaf6a34a66676ce331998b4f619ab9b015f20e60c11243ee3c64fe427714b (same reduction detailed for j2 original e204112... and j4 source 70c50fd...). Recall exactly: specialize alpha_i=lambda_i all tth roots, a_i=(lambda_i^r)_{r=0..j-1}, owner beta_i=1+s lambda_i^j and extra col beta=1. At s=0 F_i=Q(X)(X-lambda_i)^E, Q=X^t-1. Hypothetical rational kernel normalize coefficients at s=0 with nonzero L_i^0. Zero order gives P_r=sum lambda_i^r(X-lambda_i)^E L_i^0=0 for r0..j-1. First derivative at X=lambda_k gives Q|P_r for r=j..2j-1 (own row factors vanish order>=2, other col factor derivative exact -lambda_k lambda_i^j Q'(lambda_k)(lambda_k-lambda_i)^E; all F_i(0,lambda_k)=0 so no L_i' terms). Degree <=2t-1. Group t Fourier moment residue blocks b=E−outputdegree+r modt: unknown z_l=(-1)^l sum_i lambda_i^{b+l} coeff_l L_i^0, l<d. For p_k=coeff_X^k (1+X)^E Z(X), Z=sum z_l X^l, exact zero conditions p_k=p_(k+t)=0 for I = j residues E−b..E+j−1−b; folded conditions p_k+(-1)^t p_(k+t)=0 for B = next j residues E+j−b..E+2j−1−b; all indices residues modt, disjoint since 2j<t. Put C=complement, c=t-2j=h-j positive ODD. q_k=(-1)^k p_k are coefficients of (1-X)^E Z(-X), so E moment equations indexed falling factorials at X1. Free variables after I zero and B paired opposite have size 2c+j=E. Thus square moment rank is full iff its dual polynomial f of degree<E, vanishing at k,k+t for k∈C and satisfying f(k)=f(k+t) for k∈B, is zero. Factor
   W(x)=prod_{a∈C}(x-a)(x-a-t), f=W g, deg g<j.
At every k∈B,
   g(k)= W(k+t)/W(k) g(k+t) = -r(k) g(k+t),
   r(x)=prod_{a∈C}(t+x-a)/(t-x+a),
positive smooth x∈[0,t-1], sign minus uses c odd. This last dual identity is the actual remaining mathematical rank problem. No need residue B consecutive without wrap.

We now solve it for ALL j simultaneously.

## 2. Total nonnegative elementary matrices

A real matrix is called totally nonnegative (TN) when every square minor (rows and cols in increasing original order) is nonnegative. Products of compatible finite TN matrices are TN by Cauchy-Binet (including rectangular factors); diagonal matrices with nonnegative diagonal TN. A lower or upper triangular bidiagonal with nonnegative diagonal and adjacent off-diagonal entries is TN: in any selected row/column minor a nonzero permutation term must preserve ordering (two reversed column assignments would require crossing support with distance at most1, which is impossible for distinct rows/cols). Hence determinant is either zero or its nonnegative ordered product. In particular elementary I+c E_{i,i-1} and transposes TN for c>=0.

For lower-triangular Toeplitz matrices (truncated coefficient multiplication on polynomials mod u^(m+1)), multiply matrices corresponds to product of scalar formal Taylor series. The multiplication Toeplitz for (1+b u) is TN lower bidiagonal for b>=0. The multiplication Toeplitz for (1-a u)^(-1) is TN: for a=0 identity; for a>0 its entries a^(i-j) for i>=j, zero otherwise. Write as positive diagonal scaling of all-ones lower triangle (entries1 when i>=j). This lower triangle equals product (I+E_{m,m-1})...(I+E_{1,0}) in that order. Applying successive elementary row additions from lower index upward to identity fills each row with ones from0 to its own index. All factors TN; scaling preserves. Thus for any positive base scalar r0 and nonnegative b_i,a_i, truncation R_m of r0 prod(1+b_i u)/(1-a_i u) is TN exactly, using finite Toeplitz products (formal series no convergence issue).

Upper Pascal matrix T_m with entries T_{k,l}=binom(l,k), 0<=k,l<=m, is TN. Explicit lattice proof: vertices (x,y) integer, edges (x,y)->(x+1,y) or (x+1,y-1) in finite wedge 0<=x<=m, 0<=y<=m (downward step only if y>=1). Source S_k=(0,k), sink U_l=(l,0). Number paths S_k→U_l is binom(l,k) (choose k down steps). Any selected increasing sources k and sinks l, a family with reversed endpoint assignment has an intersecting vertex: for sources k1<k2 but sinks l_large>l_small, initially first path lower, at time l_small second path height0 and first height>=0, so their order must meet by integer step increments at most1. Determinant path expansion cancels intersecting families by first intersection tail-swap involution, preserving deterministic earliest pair with source labels; nonintersecting families only identity assignment, so minors nonnegative. This proves TN without needing strictness. (Paths along y=0 necessarily stay and allowed; length zero at l=0 fits.)

## 3. All initial Wronskians for positive mixed averages

Consider ANY integer m>=0 and functions on [0,t-1]
   f_l(x) = x^l + r(x)(x+t)^l,  l=0,...,m.
We prove all initial Wronskians strictly positive at every point x0 in interval. Normalize variable u=(x-x0)/t, so x=x0+t u. Change polynomial basis x^l to ((x-x0)/t)^l; transformation triangular with positive diagonal t^-l and determinant positive. Under this change the two terms become u^l and (u+1)^l, multiplied by same actual r(x0+t u). Derivatives wrt u vs x multiply derivative row k by positive t^k, also preserve determinant sign. Therefore compute at u=0 Wronskian of
   F_l(u)=u^l + R(u)(u+1)^l,  R(u)=r(x0+t u).
Since all t±(x0-a)>0,
   R(u)=r(x0) prod_{a∈C} (1+b_a u)/(1-d_a u),
   b_a=t/(t+x0-a)>0, d_a=t/(t-x0+a)>0.
The exact truncated coefficient matrix (rows degree k0..m, columns l0..m) of F_l is
   I_(m+1) + R_m T_m,
with R_m lower Taylor Toeplitz and T_m upper Pascal (coefficient vector of (u+1)^l). By §2, both matrices TN, so R_m T_m TN, and every principal minor nonnegative. Expanding determinant of I+M (multilinearity or characteristic polynomial coefficients), equals sum over all principal minors of M, including empty minor1. Thus det(I+R_m T_m)>=1>0. Multiply row k by k! to turn coefficient matrix into actual derivative Wronskian at0; positive row factors. Consequently W(f0,...,fm)>0 at every point and for every finite m. This proves ALL m at once, not a check of finite small cases. It also implies weighted moments φ_l=(1/(1+r)) f_l have positive Wronskians because division by common positive smooth function scales Wronskian by positive (1+r)^-(m+1), from product rule lower triangular row operation. The unnormalized basis f already suffices.

Elementary extended Chebyshev zero bound: real smooth functions f0,...,fm with strictly positive initial Wronskians on interval admit no nonzero real coefficient combination with m+1 distinct zeros. Proof by induction m=0 f0>0. Divide by f0 and differentiate g_i=(f_i/f0)' for i>=1. Initial Wronskians W(g1,...,gk)=W(f0,...,fk)/f0^(k+1)>0 using product-rule triangular factorization and deleting first constant column. If original combination has m+1 distinct zeros, its divided function derivative has ≥m distinct zeros by Rolle; unless derivative identically zero (then divided function constant, vanished at a zero, contradict Wronskian independence). Nonzero derivative combination contradicts induction. Complex coefficients reduce to nonzero real or imaginary coefficient combination since evaluations real. This proof uses only smoothness on real interval (here analytic in a neighborhood since all denominators positive).

Apply m=j-1: any deg<j polynomial g gives a linear combination of f_l not identically zero unless g=0; cannot vanish at j distinct B nodes. The exact required dual g(k)+r(k)g(k+t)=0 for all k∈B is impossible. This is independent of c magnitude, other than positivity and odd-sign in §1. In particular arbitrary j proven with t odd, not limited to prior j2/3/4 Wronskian expansions.

## 4. Actual coefficient base and marked all-u

By §3 all residue-block moment maps of §1 nonsingular, all z_l zero, all moments vanish, all L_i^0=0 contradict normalization. Thus true original coefficient determinant nonzero over C(s), at some complex nonzero s. This is a specialization of actual product factors, not actual Vandermonde evaluation at repeated beta. In fully unrestricted nonzero row/col parameters and rank-j Gale A, the nonempty coefficient determinant open intersects distinct offdiag-product open and generic nonzero first-owner marks. Distinct products nonempty as independent formal monomials; full-rank Gale with literal h×t owner kernel basis realized, at Vandermonde A no coordinate vector in row span since polynomial degree<j<t−1 cannot vanish on t−1 distinct labels, so all actual owner vectors can be nonzero. These conditions compatible by irreducibility.

At actual u=P-H where P=MN-t=t(2h-j+1), H=3t,
   u=t(2h-j-2)>=0
by h>j,h>=2. Physical labels independent core centers matched (i,i); true common radial powers produce scalar Lagrange kernel only on distinct products. Owner contractions lie in F_i C[X]_<d and j actual Gale relations, exactly kernel of coefficient iso. Ambient full with raw count exact because h d=jL. Removing/appending actual aux yields min(raw,ambient) for all u. This is genuine mixed actual rank, not same-sign decomposition.

Consume vector perfect extension source /tmp/aop-vector-gale-product-polynomial-perfect-extension-20270101.t5b58B/PROOF.md SHA de5ea4e668c0c46de80d1196cfbd4151f0f808764e734d8156e8ebd85a7894cc: adds h free coords arbitrary row/col split, L→L+h,d→d+j preserving actual coefficient iso. Therefore for every h>j>=1,h>=2,h>=2j-2,h+j odd, and A>=h+j,B>=2h-j+2 (or swap), A+B-2=k h,k>=3, actual marked (h,A,B;t=h+j;u,0,0) expected rank for every u.

Perfect ordinary consumer: if C=h A B/(h+j)-A-B+2 integer >=max(A,B), h|C, split C into C/h width-h slabs each t true ordinary owners, exterior u=R-t with R=t C/h; local raw exactly hAB. Common parameter product rank opens as previous proofs give parent full at perfect R and all ordinary ranks by remove/append. Explicit family A=h+j, B=(k-1)h-j+2, C=h[(k-1)h-j+2-k] for k>=3 and h,j as above, requiring C>=B (holds for h>=3 and h>=2j-2, check elementary or retain explicitly; h=2,j=1,k3 gives C4<B5 hence not claimed for that tuple). Density (h+j)/h reduced denominator h/gcd(h,j), unbounded (e.g. any coprime h>j with opposite parity under bound h>=2j-2). No external novelty claim. At gcd=1,j>1 perfect L multiple h cannot be solved merely by unequal same-sign frame populations; this is actual mixed coefficient construction.

The proof replaces finite j2/3/4 odd-total checks with universal j for this region; those proofs retained unchanged. Even total t is NOT covered because c even => R(k)>0 and dual subtraction, not addition, would instead involve I-R_m T_m; no generic nonsingularity inference. Other aspects outside A/B threshold, nonperfect, t=h+j beyond bounds, arbitrary aux axes, full AOP all remain separate. No finite computations.
Independent audit requested for actual general-j reduction scope, TN elementary factors/Pascal proof, det(I+RT) positivity and physical final consumer.
