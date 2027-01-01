# Arbitrary density t/h>1: actual product/Gale perfect coefficient base by dual cluster jets

2027-01-01 JST. Fully symbolic arbitrary h>=2,j>=1 (t=h+j), no low-density restriction. Exact explicit larger core threshold, all parity. Uses actual product incident polynomial divisibility, colliding owner-column jet elimination, cyclic symmetry and common free column labels. No finite tensor seeds, no h/j scan. Genuine perfect base then prior exact nonperfect strip extension; all prescribed aspects below threshold and ordinary nonperfect roots remain separate. Independent mathematical audit requested, no full AOP or Lean claim.

## 1. Dimensions and exact equivalent first-owner polynomial kernel

Let h>=2,j>=1,t=h+j, k0>=t-1 integer. Set
   M=t, N=k0 h-t+2 >= t,
   L=M+N-2=k0 h, d=k0 j, H=L+d=k0 t.
Number of additional column coordinates beyond t owner cols is
   q=N-t=k0 h-2(t-1)>=0.
Indeed h>=2,k0>=t-1 gives q>=0. Work with t ordinary owners, matched independent core row/col coordinate centers (i,i). For nonzero product parameters alpha_i (M rows), beta_l (N cols), define literal monic incident polynomial
   F_i(X)=prod_{l all cols,l!=i}(X-alpha_i beta_l)
          prod_{k all rows,k!=i}(X-alpha_k beta_i), deg L.
First-owner matrix X0 (h×t) actual columns x_i, rank h; choose any A (j×t) full rank with ker A=im X0^T (the actual Gale relation space). Desired actual coefficient map
   ⊕_i C[X]_<d -> C^j⊗C[X]_<H,
      (L_i)-> sum_i A_i⊗F_i L_i
square since t d=j H. Here A_i is column i of A; first vectors x_i separate. Its kernel is equivalent to vector polynomial P(X)=(P_a(X))_(a=0..h-1), each deg<H, such that
   x_i^T P(X) divisible by F_i(X) for all i.             (1)
Indeed tuple Q_i=F_i L_i of degree<H satisfies A Q=0 iff each coefficient vector lies in im X0^T, so Q_i=x_i^T P with unique P because X0 rank h. Conversely divisibility gives unique L_i deg<d. Thus if no nonzero P satisfying (1), coefficient map iso. This is exact linear dual viewpoint (actual kernel relation), not independently guessed generic subspaces.

## 2. Physical specialization and exact cyclic symmetry

Choose a primitive tth root ω, owners i∈Z/tZ, lambda_i=ω^i. Set
   alpha_i=lambda_i,
   x_i=(lambda_i^a)_(a=0..h-1) (rank h, nonzero literal owner columns),
   mu_i=lambda_i^(h-1),
   beta_i(s)=1+s mu_i for owner cols i,
and extra q actual free column parameters beta_f=b_f (constants to choose below).
All products actual alpha beta. Some mu_i may coincide; no need distinct in determinant specialization. We use true polynomial divisibility (multiplicity included), not only simple-root tests or distinct-product Lagrange evaluation at this stage.

Suppose coefficient map singular over C(s) for a chosen free tuple b_f. By (1), nonzero rational vector polynomial P(s,X) deg<H. Normalize common s power so coefficients formal series at0, at least one coefficient nonzero at0; P^0(X)=P(0,X) nonzero. For all i, divisibility (1) remains over C(s). We will derive necessary linear conditions on P^0 and kill them using same actual free columns.

Cyclic operator on such P:
   (R P)_a(s,X)=ω^a P_a(ω^(-(h-1))s, ω X).
It preserves actual conditions (1): rotate owners i→i+1 and owner cols l→l+1, then with s'=ω^(-(h-1))s,
   alpha_(i+1) beta_(l+1)(s') = ω alpha_i beta_l(s),
and the same identity for col incident factors alpha_(k+1) beta_(i+1)(s'); free col params b_f unchanged, alpha multiplies ω. Thus F_(i+1)(s',ω X)=ω^L F_i(s,X) (multiset factors exactly, own diagonal still excluded). Also x_i^T R P = x_(i+1)^T P(s',ωX). Divisibility follows. R^t identity. Finite Fourier projector (1/t) Σ_{m=0}^{t-1} ω^{-b m} R^m preserves the kernel and coefficient power series. At s=0 it projects into weight b modt, monomial component a, degree z has multiplier ω^(a+z). Choose one b with nonzero projected P^0 (at least one because original nonzero). Replace rational kernel P by this projected one. Then its nonzero leading polynomial is wholly in ONE weight block:
   P_a^0(X)=X^{p_a} Q_a(X^t),
   p_a in [0,t-1] congruent b-a modt, deg Q_a<k0.
Distinct a=0..h-1 give distinct p_a since h<t; H=k0 t makes each Q_a dimension k0. Thus weight block dimension h k0. Exact symmetry included s change, no assumption P(s) coefficients individually fixed by mere X rotation.

## 3. Actual cluster constraints at X=1, exact order and independent jet count

Since alpha_0=lambda_0=1, t-1 owner row factors of F_0 give polynomial divisibility
   x_0^T P(s,X) divisible by ∏_{i!=0}(X-1-s mu_i).
The latter monic, so division remains analytic in s, At s=0 (even if repeated mu) yields
   S(X):=x_0^T P^0(X)=Σ_a P_a^0(X)
   divisible by (X-1)^(t-1).
This imposes t-1 independent potential jets at1 (derivative orders0..t-2) on the row contraction.

Cross at same literal cell (row0,col i) for i!=0: both row owner0 factor in F0 and col owner i factor in F_i, so actual equations x_0^T P(s,1+s mu_i)=x_i^T P(s,1+s mu_i)=0. Subtract. Since x_i-x_0 entries lambda_i^a-1 and lambda_i!=1 (i!=0), divide by lambda_i-1, use polynomial identities (lambda_i^a-1)/(lambda_i-1)=Σ_{c=0}^{a-1}lambda_i^c. Thus exact cross conditions
   Σ_{c=0}^{h-2} lambda_i^c R_c(s,1+s mu_i)=0,   i!=0,
where R_c(s,X)=Σ_{a=c+1}^{h-1}P_a(s,X). The R_c are an invertible triangular change of the h-1 components P_1,...,P_(h-1), and together with S=P_0+...+P_(h-1) form invertible constant component coordinates. Consequently row S jets and quotient R_c jets independent types.

Expand R_c(s,X)=Σ_{m=0}^{H-1} R_(c,m)(s)(X-1)^m. Exact cross equations are
   Σ_{c=0}^{h-2} Σ_m lambda_i^(c+(h-1)m) s^m R_(c,m)(s)=0, i!=0,
using mu_i=lambda_i^(h-1). Order column indices by m first and c second. Exponents are consecutive integers starting0. The first t-1 columns have exponent 0,...,t-2, and form invertible ordinary Vandermonde on t-1 distinct lambda_i (excluding1). Let
   t-1 = (h-1)m0 + r0, 0<=r0<h-1.
The selected columns are all c for m=0,...,m0-1 and first r0 c at m=m0. Write cross system with selected square matrix M0 times selected s^m R plus unselected columns. Solve selected variables exactly with constant inverse M0. For selected m<m0, all unselected m'≥m0>m, so after divide s^m, RHS formal multiples of s^{m'-m} with power≥1 (unselected R coefficients formal analytic). Thus R_(c,m)(0)=0 for every such selected column. For selected final m0 partial columns, divide by s^m0; terms m'>m0 vanish at0, remaining unselected m'=m0 produce r0 equations with identity coefficients on r0 selected R_(c,m0)(0). They are independent constraints on same-order R jets. If r0=0 no such partial equations. Altogether exactly t-1 proved independent LINEAR conditions on quotient jets of R_c^0. All involved orders ≤t-2 (h=2 gives m0=t-1,r0=0, otherwise m0≤t-2). Not a raw count: the actual scaled pivot establishes each condition.

Together S's t-1 row constraints and quotient's t-1 independent constraints constitute 2(t-1) independent linear conditions on unrestricted h component jets orders0..t-2 at X=1. They need only be necessary, no claim of complete cluster character.

Within any fixed weight block from §2 these jets can be prescribed independently: P_a^0 = X^{p_a}Q_a(X^t) and deg Q_a<k0>=t-1; choose Q_a(Y) in span of (Y-1)^m,0<=m<=t-2. The resulting X^{p_a}(X^t-1)^m have vanishing order exactly m at1, leading coefficient t^m !=0, so triangular jet map onto all t-1 coefficients, independently each a. Thus actual cluster necessary constraints have EXACT independent rank 2(t-1) restricted to each h*k0-dimensional weight block. Remaining linear space V_b dimension
   h k0 - 2(t-1) = q.
Crucial: only constraints at the one cluster X=1 sufficient on a weight block, and projection to that block was valid by exact s-dependent physical symmetry.

## 4. Common actual free beta evaluations kill each remaining block

For each free actual col f with beta_f=b_f, owner i row arm in (1) gives
   x_i^T P(s,lambda_i b_f)=0,
hence same for P^0. On weight block b this equals
   lambda_i^b * G_b(b_f),    G_b(X)=Σ_{a=0}^{h-1} X^{p_a} Q_a(X^t).
The mapping from block variables Q_a to this scalar polynomial G_b is injective because exponents p_a+tm are disjoint across a (and distinct within each). Thus each nonzero P^0 in V_b gives a nonzero G_b.
Choose q actual free col parameters b_f successively as follows. At each stage each of finitely many t block spaces of previous admissible P^0 has dimension q-f+1>0. Pick any representative nonzero in each current space, choose one common b_f outside the finite union of roots of their G_b, also nonzero, not1, distinct from previously chosen if any. Its evaluation is a nonzero functional on EVERY current block, each dimension drops exactly1. After q choices all spaces zero (q=0 immediate). Cluster necessary constraints were derived using owner col factors only, INDEPENDENT of these extra free parameters; hence this choice valid in one common physical tuple, not circular. The cyclic symmetry includes these b_f unchanged, so normalized kernel weight projection still valid for chosen tuple. Any kernel would have nonzero leading P^0 in a block satisfying all constraints, contradiction. Therefore actual coefficient determinant iso over C(s) for chosen common beta values, nonzero at some actual finite complex s. No numerical sampling, no finite tensor seeds or independent arbitrary normal spaces.

## 5. Actual pure radial Lagrange evaluation and all-u rank

Now coefficient determinant nonzero is a genuine actual polynomial parameter rank-open (can use kernel (1) and coefficient division map; equivalently fix Gale A rank open locally polynomial/rational charts, both descriptions exact). First matrix X0 Fourier specialization actual nonzero rank h, choose Gale complement. In unrestricted row/col product and first/Gale parameters the nonempty coefficient open intersects nonempty open of nonzero literal parameters/owners and distinct products alpha_i beta_l for all offdiagonal-plus-strip cells: distinct ordered monomials differ as formal independent variables. Irreducible domain, common actual intersection. Do NOT use Lagrange at repeated values from determinant witness.

Let P_count=MN-t, common true scalar marks choose u=P_count-H actual pure-core labels with independent power coordinates alpha_i^s,beta_l^s for s=0,...,u-1; u>=0 since raw hP_count-tL=h(P_count-H)>=0 at M,N>=t,h>=2 (at M=N=t raw=t(h-2)(t-1)>=0, increasing one core width adds h*(other width)-t>=0). Also H<=P_count, H>0. Ordinary first-axis arms at t matched coordinate centers kill these t diagonal cells. All h first components' remaining scalar conormals satisfy common true Vandermonde equations on distinct products over remaining P_count cells. Weighted Lagrange isomorphism identifies this scalar kernel with polynomial degree<H:
 weights w_e=1/prod_{e'!=e}(xi_e-xi_e'), Q maps to (w_e Q(xi_e)); moments vanish by degree<=P_count-2 and top coefficient Lagrange identity, injective by degree<H<=P_count and distinct xi, same dimension H. For u0=0 no moments, still iso. All weights nonzero. Ordinary other arms of owner i contract h component polys with x_i, and kill its row/col offdiagonal incident cells; exactly divisibility by F_i because all incident roots distinct. Thus actual common conormal is precisely the polynomial kernel (1), zero by genuine coefficient-open iso. Raw hP_count-tL-hu=0; actual full ambient at that exact count. Removing/adding actual pure radial aux from this same witness yields all-u exact min(raw,ambient).

Consume arbitrary nonperfect vector extension source /tmp/aop-vector-gale-product-polynomial-nonperfect-strip-extension-20270101.Ap7rO3/PROOF.md SHA 5e7b45df65c3aae54f757f43e45905f74e42547c3b4f7d1da2f9dacdf0649845 (perfect full-block source de5ea4... also). It applies because actual product coefficient iso proven, even though alpha/beta determinant degeneration repeated; adds any actual further row/col coordinates. Hence every h>=2,j>=1,t=h+j, k0>=t-1, A>=t,B>=k0 h-t+2 (or swap), actual single-direction marked (h,A,B;t;u,0,0) expected rank all u without further divisibility. This covers arbitrary density t/h>1, not all aspects (explicit large threshold).

Perfect ordinary consumer if C=hAB/t-A-B+2 integer >=max(A,B) and h|C: C/h literal width-h slabs each own t actual ordinary marks, exterior u=R-t with R=t C/h, local raw full hAB. Common physical labelled mark space finite intersection of slab full rank opens; parent full at perfect R, all ordinary via remove/append. Explicit arithmetic family A=t,B=k h-t+2,C=h(B-k) for k>=k0 and requiring C>=B (for h>=3,k>=t-1 automatic except trivial check; retain inequality explicit), density t/h unbounded denominators/numerators, proof true at those forms. Ordinary nonperfect roots require separate exact Farey/transfer consumers, no inference just because marked all u.

Prior low-density sharper threshold remains valid and often much smaller. Further tightening k0 via fewer initial jets is a separate improvement, not used here. No unrestricted dimensions, arbitrary aux axes, complete AOP, or Lean claim. No finite tensor computation. Independent audit requested of exact kernel equivalence, s-dependent cyclic symmetry, normalization/projection, actual selected jet order solve, weight-block independence, common free-root elimination, and real physical Lagrange rank consumer.
