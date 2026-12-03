# All-order pencil chains for the generic-rank problem

Research checkpoint, 2026-12-03 JST. This note continues MIXED-GRAPH and ARBITRARY-R-FOURIER. The former's actual local THEOREM.md and the latter's code and proof were inspected. GitHub communication is suspended. The full Friedland conjecture remains open in this work. The generic pencil and local Smith tools below are classical; the contribution here is their exact application to the previous construction, a finite stopping/budget test, and an explicit all-dimension tensor path exhibiting arbitrarily long lifting. No literature priority claim. All results below are mathematical statements with the indicated hypotheses; the finite runs are regression/certificate checks, not an extrapolation to every format.

## 1. Setup and an exact all-order criterion (no divisibility assumptions)

Let F be a field, V,Y finite-dimensional F-vector spaces, dim V=n, and A,B:V -> Y linear. Work over F(t), or at t=0 over the discrete valuation ring of rational functions regular at zero. Define

    W_0 = V,
    W_{j+1} = B^{-1}(A(W_j)),
    E_j = A(W_j),
    K_j = ker A ∩ W_j,    ell_j = dim K_j.

The sign in B is immaterial for subspaces; for the pencil A+tB use A x_{i+1}=-B x_i. The W_j are the classical first Wong sequence (with an appropriate sign convention). This section establishes the exact leading-coefficient interpretation and a finite algorithm in the original ambient dimensions.

**Theorem 1.** For every j>=0, K_j is precisely the set of possible constant coefficients x_0 of truncated kernel vectors x_0+t x_1+...+t^j x_j for which (A+tB)(x_0+...+t^j x_j) is zero modulo t^(j+1). The chains W_j,E_j,K_j descend. If E_j=E_{j+1}, then W_{j+1}=W_{j+2}, so W_{j+1} is stable. Put R0=rank A. E_0 has dimension R0; among the steps E_0->E_1,...,E_R0->E_(R0+1) there is an equality. Consequently W_(R0+1) is already stable. If ell_j=0 at an earlier stage, there is no need to compute further. In every case,

    dim_F(t) ker(A+tB) = dim_F K_(R0+1).                (1)

In particular full column rank over F(t) is equivalent to K_(R0+1)=0. No bound on the number of groups, axes, or parity is needed. The statement applies to rectangular matrices, and does not assume that the initial point has generic rank.

Proof. Expand the coefficients: A x_0=0 and A x_{i+1}=-B x_i for i<j. The definition of W_j is exactly the existence of this continuation of length j; use induction, noting that each A(W_k) is a subspace. Monotonicity follows from W_1⊆W_0 and the monotonicity of image and inverse image. The stated equality of images implies equality of the next inverse images; thereafter equality persists by recursion. Strict decreases of E_j can occur at most R0 times, giving the bound. If all R0 initial decreases were strict then E_R0=0 and E_(R0+1)=0. This also proves the bound in the degenerate R0=0 case.

Let W be the stable space. Then B(W)⊆A(W). Choose a linear lift T:W->W of -B through A|_W; choose a basis and a preimage of each basis image. Thus A T=-B on W. For x∈ker A∩W the rational vector (I-tT)^(-1)x is defined over F(t), since its determinant has constant term 1, and lies in the pencil kernel. Indeed (A+tB)|_W=A(I-tT). This lift is regular at zero and specializes to x. The lifts of a basis of K_stable are independent over F(t), since their specializations are independent.

Conversely let the rational kernel have dimension d. Take a basis as the columns of an n×d rational matrix L(t). Choose a nonzero d×d minor using row set I whose t-adic valuation is minimal among all such minors. Replace L by L L_I^(-1). Its I rows are the identity. Every other entry is a signed minor divided by the chosen minor by Cramer's rule, and hence is regular at zero. The columns therefore have d independent specializations. The Taylor expansions of these columns satisfy all finite chain equations, so their specializations lie in every K_j, including K_stable. This gives the reverse dimension inequality. The d=0 case is immediate. QED.

**Independent finite-matrix formula.** For k>=1 form the lower triangular block Toeplitz matrix T_k with A on the diagonal and B on the first subdiagonal. Set nu_k=dim ker T_k and nu_0=0. Projection of its kernel to the first coefficient has image K_(k-1); the kernel of that projection is isomorphic to ker T_(k-1) by dropping the initial zero coefficient. Therefore

    ell_j = nu_(j+1)-nu_j.                               (2)

For a polynomial matrix use all of its coefficient matrices on the corresponding subdiagonals. Formula (2) remains valid for the leading-coefficient spaces of the polynomial pencil. This is an independent way to compute and cross-check the whole profile, although its block matrices grow with j.

**Critical warning.** An equality ell_j=ell_(j+1)>0 does NOT prove stabilization. The image spaces E_j must be compared, or the finite bound used. For example, let A be the n×n matrix with ones on the superdiagonal and B=I. Then ell_0=...=ell_(n-1)=1 and ell_n=0. The profile can be constant for an arbitrarily long interval although the pencil is invertible over F(t).

## 2. A total-order budget and certified lower/upper bounds along a fixed line

Write R=rank_F(t)(A+tB), d=n-R. Over the local DVR, invertible row and column operations reduce the pencil to a diagonal rectangular matrix with R nonzero entries t^(e_i), e_i>=0 (units have been absorbed), and zeros elsewhere. For completeness, choose an entry of minimal valuation, exchange it to the top-left and clear its row and column using the quotients in the DVR. Repeat on the remaining submatrix. This yields the local diagonal form. The transformation matrices and their inverses are regular at zero with invertible constant terms. Hence leading-coefficient dimensions and the valuation of the ideal of maximal nonzero minors are unchanged. For the diagonal form we read off

    ell_j = d + #{ i : e_i >= j+1 },
    sum_(j>=0) (ell_j-d) = sum_i e_i.

By Cauchy-Binet, the minimum valuation of the nonzero R-minors is the same before and after the invertible row and column operations; in the diagonal form it is sum_i e_i. Every R-minor of A+tB has degree at most min(R,rank B): expand the determinant in columns; a term using more than rank B columns from B is zero. Thus

    sum_(j>=0) (ell_j-d) <= min(R,rank B).               (3)

This is a bound on the sum of the extra surviving dimensions, NOT a statement that the matrix gains rank at every order. In particular, if full column rank is attainable along this line, d=0 and

    sum_(j>=0) ell_j <= min(n,rank B),
    ell_k <= floor((min(n,rank B)-ell_0)/k)  (k>=1).     (4)

More generally an explicitly calculated prefix gives

    max(0, ceil((sum_(j=0)^k ell_j - rank B)/(k+1)))
           <= d <= ell_k.                              (5)

The lower bound in (5) is valid for that pencil, not for the entire parameter family unless that pencil has the generic family rank. If the lower bound is positive, the line cannot reach full column rank. If ell_k=0, it is a sufficient certificate of full rank. When varying only third factors of a set of h labels in the reduced tensor differential, rank B<=h*s, where s=a+b-2, since only h block rows of height s are changed. Thus full repair requires h*s>=ell_0, and a full-repair line with h*s=ell_0 has ell_1=0; with h*s=ell_0+1 it has ell_2=0. No use of degree counting alone as an injectivity proof.

## 3. General computational reduction for Friedland, including all three factor axes

For 3<=a<=b<=c<=(a-1)(b-1), r=ceil(abc/(a+b+c-2)), let J(P) be the transpose of the differential of the map summing r decomposable tensors (rows indexed by tangent directions, abc columns). The target is full column rank; in characteristic zero this implies dominance and gives the expected generic rank by the parameter-count lower bound. Choose any base P0, and choose independent direction coordinates Delta in all three factors. In the rational function field F(Delta,t), t≠0, the change of variables P=P0+t Delta is invertible. Thus J(P0+t Delta) has exactly the generic rank of J(P); this statement holds with any fixed P0 (including a grouped or Fourier specialization) and does not assert any particular numerical direction is sufficient. The entries are quadratic in t:

    J(t)=J0+t J1+t^2 J2.

Write N=abc. Use the rectangular companion pencil

    L(t) = [[J0+t J1, t J2],[-t I_N, I_N]].

The lower block enforces y=t x; the upper block becomes J(t)x=0. Equivalently invertible polynomial block operations give diag(J(t),I_N). This is an exact equivalence of rank and local leading-coefficient profile, apart from N added unit invariants: on kernel chains modulo t^(k+1), y=t x holds coefficient by coefficient. Apply Theorem 1 to L0,L1. Its initial rank is N+rank J0=2N-d0, where d0=corank J0. The general proof problem is therefore equivalent to

    K_(2N-d0+1) = 0                                    (6)

in the pencil over the field of independent direction variables, for each admissible format, excluding the known defective forms. The equality of generic ranks above makes (6) an exact reformulation with no extra divisibility or geometric packing hypothesis. It is a reformulation, NOT a proof that (6) holds. We do not have an all-dimension argument for this stabilization space to vanish. From the polynomial determinant bound one also gets sum_j(ell_j-d)<=2R for J(t), where R is its rank over F(t). The companion need not be constructed when the block Toeplitz calculation is more convenient.

For fixed pair factors (x_i,y_i) whose r rank-one evaluations are independent and whose single-point normal maps have rank s, the earlier reduced system is even simpler: V is the common annihilator of the r pair evaluations, D=ab-r, U_i:V->V/N_i of rank s; Q(Z) maps (M_1,...,M_c) to (U_i sum_j Z_ij M_j)_i. With fixed X,Y, J has rank rc+rank Q, for every Z. On the linear pencil Z0+t DeltaZ the domain dimension of Q is cD and the initial rank is cD-d0. The stopping order is at most cD-d0+1. Taking generic pair factors and independent third directions gives the same generic rank problem, with no need to construct J2. Proof of the rank formula: scalar pair evaluations in every coefficient impose exactly rc independent constraints; the remaining contractions, restricted to their joint kernel, are the rows of Q. For any fixed numerical X,Y, failure along a line does not imply generic failure. Exact modular full rank, on the other hand, proves the corresponding complex full rank because a nonzero polynomial minor modulo a prime has a nonzero integer polynomial lift. This also applies when the prime field is too small to guarantee a nonzero evaluation of t in that field: the polynomial minor over the field is the certificate. For Q, the rank of the pair constraints and normal ranks must be verified as part of a witness, or use the unreduced integer J.

## 4. A genuine tensor family of arbitrarily high-order paths

This result illustrates why the arbitrary-r Fourier construction's successes at orders one and two cannot be generalized to EVERY perturbation path. It is stronger than a counterexample involving only arbitrary abstract matrices, but it is not an obstruction to choosing a better direction.

Fix any 4<=a<=b. Set

    c=(a-1)(b-1), r=c+1, s=a+b-2, D=ab-r=s.

These are ordered critical formats (c>=b) at the expected rank. Indeed a+b+c-2=ab-1 and c<ab-1, so ceil(abc/(ab-1))=c+1. For generic r pair factors V has dimension D; each N_i is zero. To see N_i=0, quotient both axes by the own marked factors: dimension (a-1)(b-1)=c, while the r-1 other pairs impose c independent scalar evaluations, since coordinate rank-one pairs give a witness and full rank is open. The finite intersection for all i is nonempty. Thus each U_i:V->V/N_i is an isomorphism; choosing coordinate bases reduces Q(Z) by block row isomorphisms to Z⊗I_D.

Choose any full-column-rank r×c Z* for which every row of Z* N is nonzero, N the nilpotent c×c matrix with ones on its superdiagonal. For example a Vandermonde Z* on distinct nodes with first coordinate 1 has this property. Now set Z(t)=Z*(N+t I_c). All factor triples at zero can be nonzero, although Z(0) has column rank c-1. This is an actual linear perturbation of the third factors; the pair factors are fixed. The reduced pencil is row-equivalent to (N+t I_c)⊗I_D with extra zero rows, by applying a constant left inverse of Z* and extending to a full row operation. The (c-1)-minor of N on rows 1,...,c-1 and columns 2,...,c is 1. The determinant of N+tI is t^c. It follows from the local diagonal form that its invariants are c-1 units and one t^c. Repeating for D independent coordinates yields

    ell_0=ell_1=...=ell_(c-1)=D, ell_c=0.                (7)

This also follows directly from the chain equations. The original corank at t=0 is D and for t≠0 it is 0. The total order sum is cD, attaining the bound (3) for Q. As b grows, c is unbounded, so there is no fixed universal order bound (e.g. two) for repair along every chosen valid line, even for this nondefective tensor family at the expected rank.

There is no assertion that generic directions need large order. In fact on the same base one can choose a direction whose columns give a full-rank first variation: since Z(0) has rank c-1, a direction mapping its one-dimensional kernel outside im Z(0) gives full rank after one lifting step; tensor with I_D. Such directions form a nonempty open set. The high-order path above is deliberately nongeneric. Also the boundary generic rank is known; this is an order example, not a previously open family solved here. These distinctions are essential.

## 5. Implementation without large symbolic rational expressions

Constant invertible row/column operations put A into block form [[I_R0,0],[0,0]], and B=[[P,Q],[R,S]]. Identify E_j as a subspace of the first R0 output coordinates and write E_j=ker H_j, H0 with zero rows. Then

    E_(j+1) = {u : exists v, R u+S v=0,
                             H_j(P u+Q v)=0}.

Consequently, with L a basis matrix for the left nullspace of the stacked right-hand blocks,

    H_(j+1) = rowbasis(L^T [R;H_j P]),
    L^T [S;H_j Q]=0 with L spanning the full left nullspace,
    ell_(j+1) = (n-R0)-rank [S;H_j Q].

These are constant-size finite-dimensional linear operations with at most the original domain and row dimensions (apart from stacking two row blocks). The implementation checks inclusion of rowspaces at every step, stops when ell=0 or the H rowspace stabilizes, checks (3) with rank B, and compares to the independent Toeplitz formula. This avoids explicitly expanding inverse polynomial pivots to an unspecified high order. It does not provide a polynomial-time algorithm in the bit complexity of the *symbolic* generic direction field; symbolic coefficient complexity can be high.

## 6. Actually executed regressions (current run)

Python verify.py uses exact modular integer elimination (NumPy + Numba). Matrices are reconstructed from deterministic seeds, not read as claimed ranks from old logs. The code uses int64 and these sizes/primes keep the integer products within range. It compares ranks with independent block-Toeplitz construction and literal factor evaluation. `small.log`: 68 linear pencils over GF(101),GF(103), including rectangular matrices and nilpotent shifts; all match exact polynomial rank from enough distinct evaluations (minor degree bound), 170 Toeplitz checks. `boundary.log`: 6 actual Segre normal pencils (three shapes, two primes GF1009/1013); order 9,18,27 respectively and identical leading profiles from both primes, plus 6 alternative random directions repairing at order 1. Actual scalar and normal ranks checked. `grouped.log`: 14 actual reduced pencils (7 shapes, both primes), 32 Toeplitz checks; all 10 nonexception samples reach full rank, 4 known-exception samples remain corank1 along their lines. For the exception samples also exact polynomial rank was checked via enough distinct t; no claim of characteristic-zero defect deduced solely from finite-field deficiencies. `quadratic.log`: six actual original Jacobian quadratic pencils (three shapes, two primes), 16 Toeplitz checks. For 5×8×9 the profile is [18,18,0]; for 6×7×10 it is [48,4,0]; for 4×4×4 it is [2,0]. In each case the literal original Jacobian was rebuilt at t=1 and 2 and compared entrywise to the coefficient expression; both literal ranks equal abc. These formats overlap earlier work. No new unresolved format count is claimed. No finite computation proves all of (6). See the exact logs, not a claimed conjecture completion percentage.

## 7. Lean and submission

PencilChain.lean contains uncompiled helpers for the descending sequence, truncated-chain equivalence, stability, elementary finite descent of dimensions, the block companion identity, and arithmetic of the boundary rank. The paper proof of the rational-kernel lift and local Smith degree budget is not fully formalized in this file. The environment has no Lean/lake executable; check_lean.sh is an offline check for an existing compatible Mathlib project in UCRT64. It records an explicit nonzero exit when the environment is missing. No sorry, admit, or new axiom is written in the candidate. This is NOT a submission file for the original Left to Solve theorem, and no kernel acceptance is claimed. GitHub communication was not attempted.

References: Shmuel Friedland, On the generic and typical ranks of 3-tensors, Linear Algebra and its Applications 436 (2012), 478–497, https://arxiv.org/abs/0805.3777. G. Ivanyos, M. Karpinski, Y. Qiao, M. Santha, Generalized Wong Sequences and Their Applications to Edmonds' Problems, STACS 2014 (https://doi.org/10.4230/LIPIcs.STACS.2014.397). Computing a compact local Smith–McMillan form, 2024 (https://doi.org/10.1080/03081087.2024.2340746), related Toeplitz rank search. Previous research: ARBITRARY-R-FOURIER, GROUP-TRANSFER, RANK-PLATEAU, MIXED-GRAPH. Neither prior work nor the present reformulation has been verified here as a solution to the general conjecture.
