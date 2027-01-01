# Near-minimal core threshold for arbitrary-density dual cluster perfect base

2027-01-01 JST. Additive tightening of /tmp/aop-arbitrary-all-density-dual-cluster-perfect-base-20270101.y4lQlr/PROOF.md SHA520df9b55f5212dadae7f98dd654aecbc4cdc650135fb71078fc3e2fccb2b09c. Same exact actual geometry, improved independent first-jet count on weight blocks. All h>=2,j>=1,t=h+j and all density t/h>1; at most ONE additional width-h block above minimal M,N>=t. Previous larger-threshold proof preserved. No finite tensor seed. Independent review requested, no universal AOP / Lean claim.

## 1. Improved gate

Retain exact dimensions M=t,N=k0 h-t+2,L=k0 h,d=k0 j,H=k0 t, q_free=N-t=h k0-2(t-1). Let
   t-1=(h-1)m0+r0, 0<=r0<h-1.
For h=2 use k0>=t-1 exactly as prior proof, already minimal k0>=ceil(2(t-1)/h).
For h>=3 take positive integer k0 with
   k0>=m0+1,
   h(k0-m0-1)>=t-2-m0.                         (new gate)
Here dS=t-1-m0>=1. This implies q_free>=0 (indeed equivalent second inequality q_free+r0>=h-1), so N>=t. Show the same arbitrary-density actual product coefficient iso under this gate, and therefore all ensuing actual marked all-u, perfect consumers, and arbitrary nonperfect additional strip extension.

This gate lies at most one above minimal k_min=ceil(2(t-1)/h). Explicit sufficient integer
   k_suf=m0+1+ceil((t-2-m0)/h)
        =2m0+1+ceil((r0-1-2m0)/h)
   <= 1+ceil(2(t-1)/h),
since k_min=2m0+ceil(2(r0-m0)/h) and r0-1<=2r0. Also k_suf>=m0+1 (dS>=1) and >=k_min by gate. Thus base free extra columns q_free<2h (at most one h block beyond minimal); not merely huge asymptotic unknown threshold. For h>=3 can use k_min itself whenever q_free+r0>=h-1. All h,j arbitrary, no density<2 restriction.

## 2. Exact refinement of partial cross jets

Use unchanged actual kernel equivalence, alpha_i=lambda_i t-roots, first vectors x_i=(lambda_i^a)_(a=0..h-1), owner beta_i(s)=1+s lambda_i^(h-1), free b_f, exact cyclic projection to nonzero weight block, from prior §§1–2. At normalized leading P_a^0(X)=X^{p_a}Q_a(X^t), p_a distinct in [0,t-1], deg Q_a<k0. At cluster X1, prior §3 gives S=Σ_a P_a^0 divisible (X-1)^(t-1); cross quotient R_c=Σ_(a>c) P_a has jets orders m<m0 all zero and r0 partial independent constraints at order m0. Here we identify partial constraints explicitly for completeness and then establish rank without requiring k0>=t-1.

In actual scaled Vandermonde solve, columns (m,c) with exponent (h-1)m+c, first t-1 exponents0..t-2 selected. At order m0, selected c=0,...,r0-1 exponents t-1-r0,...,t-2. First unselected c=r0 exponent t-1; on lambda_i!=1 roots, lambda_i^(t-1)=-Σ_(v=0..t-2) lambda_i^v. Higher unselected c>r0 exponents t-1+(c-r0) reduce modulo t to c-r0-1; these smaller than any selected partial exponent t-1-r0, since c<=h-2<t-1. Thus after divide by s^m0 and take s0 in actual constant inverse Vandermonde solve, partial equations exactly
   coeff_(X-1)^m0 R_c^0 = coeff_(X-1)^m0 R_r0^0, c<r0.
All higher-order unselected terms vanish by prior Laurent normalization. Since R_c-R_r0=Σ_(a=c+1..r0) P_a, by successive differences these partial equations exactly
   coeff_(X-1)^m0 P_a^0=0, a=1,...,r0.
If r0=0 none. The lower jets m<m0 of all R_c vanish, implying lower jets of P_1,...,P_(h-1) vanish; row S lower jets vanish too (t-1>=m0), hence P_0 same. Thus ALL components P_a^0 vanish at X1 order>=m0.

In a Fourier weight block, P_a^0=X^{p_a}Q_a(X^t), factor X^{p_a} unit at1 and X^t-1 simple root at1; therefore Q_a(Y) divisible (Y-1)^m0 exactly. Write
   P_a^0=(X^t-1)^m0 R_a(X),
   R_a=X^{p_a} U_a(X^t), deg U_a<k1=k0-m0.
This factoring accounts for h m0 independent low-jet constraints since k0>=m0. For a=1,...,r0, partial order m0 coefficient equals t^m0 R_a(1); hence requires R_a(1)=0. Row S residual condition is Σ_a R_a divisible (X-1)^dS with dS=t-1-m0. (Here R_a new residual notation distinct from earlier cross transform R_c; partial expression already eliminated.)

## 3. Exact rank of remaining jet conditions, tighter bound

Need independence of r0 value constraints and dS row-sum jets at X1 in h k1 residual variables. By k1>=1, each individual value R_a(1)=U_a(1) freely assignable. Assign r0 specified values and the row-sum constant independently using R_0(1) (a=0 not among partial). Thus these r0+1 rows independent.

Now restrict increments to those with EVERY R_a(1)=0. Then each residual U_a(Y) divisible Y-1; write R_a=(X^t-1) X^{p_a} V_a(X^t), deg V_a<k1-1. Their sum lies in (X^t-1) times span of h(k1-1) distinct monomials X^{p_a+t l}, a=0..h-1,l=0..k1-2, since p_a residues pairwise distinct. For any s distinct integer exponents, their Taylor jet matrix at X1 for orders0..s-1 is invertible: entries binom(exponent,m) are degree-m polynomials in exponent with nonzero leading coeff, ordinary Vandermonde. Hence this monomial span surjects onto first dS-1 jets if h(k1-1)>=dS-1 (the gate; if dS=1 no higher jets needed). Multiply by X^t-1, has simple zero with leading t nonzero, inducing invertible triangular shift of truncated coefficients. Thus row-sum jets orders1..dS-1 can be set arbitrarily while preserving all residual individual constants already assigned. All r0+dS rows independent.

Total independent actual cluster constraints on each Fourier block
   h m0 + r0 + dS = (h-1)m0+r0+t-1 = 2(t-1),
exactly required. This is why k0>=t-1 excessive; no need to freely prescribe all component high jets individually. Remaining block dim h k0-2(t-1)=q_free. All earlier cyclic symmetry and true scaled jet derivation unchanged, no guess of rank. For h=2 direct unchanged basic proof at minimal k0. 
Apply prior §4 exact common free beta evaluations: each block member gives injective scalar evaluation polynomial Σ X^{p_a}Q_a(X^t), progressively choose q_free common actual free labels b to kill dimension one per block. Then normalized hypothetical rational kernel impossible. The actual determinant iso on common physical product/Gale domain, distinct-product Lagrange consumer, actual all-u rank, and arbitrary added free strips via nonperfect vector extension apply literally as prior §5.

This is a near-minimal explicit core threshold for arbitrary density t/h>1 with independent core own labels t<=A,B. It does not claim formats M,N both below threshold, nor t>min(core dims), arbitrary other-axis auxiliaries, or all ordinary nonperfect roots (separate Farey/transfer). Gate may omit k_min exactly when q_free+r0<h-1; no defect inferred there.
Independent audit requested especially partial λ^(t-1) reduction, Fourier factoring and residual row-sum independence, and minimal-bound arithmetic. No computation required.
