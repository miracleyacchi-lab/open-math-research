# F-043-global — Differential rigidity, higher-order rank lifting, and simultaneous flattening-rank exclusion

Date: 2026-12-02 JST. M = mathematical proofs; C = exact finite regressions. No new Lean kernel acceptance. The original Friedland conjecture remains unresolved. This note is a global approach valid for arbitrary formats, rather than a list of local seed conditions. No claim of priority relative to the literature. Sections 1–5 are independent of the unformalized marked-tangent constructions; the optional screen in §6 uses F031/F034.

## 1. Definitions and genuine tangent map

Work over C, with a,b,c >= 2, N=abc, D=a+b+c-2, and 1 <= r <= N. Let F be the polynomial map summing r rank-one products of nonzero factors x_t,y_t,z_t. J=dF is its original abc by r(a+b+c) Jacobian. Define f(r) as the maximum rank of J, attained on a nonempty Zariski-open set; f(0)=0. The r-term tangent span is a sum of r affine rank-one tangent spaces, each of dimension D. For the ordered critical Friedland formats, r=ceil(N/D) lies between c and ab. The target is f(r)=N, apart from the specified (3,odd,odd) exceptions.

A dual annihilator H is a trilinear form annihilating all tangent columns. Equivalently, for every t, H(-,y_t,z_t)=H(x_t,-,z_t)=H(x_t,y_t,-)=0. Let K=ker J, L=ker J^T at a configuration of factors. Superscript T denotes ordinary transpose, not Hermitian adjoint.

## 2. Exact coupling between primal flexes and dual annihilators

At a generic maximal-rank configuration, for every H in L, v in K, and parameter direction xi,

    H^T (dJ[xi]) v = 0.

Indeed a nonzero maximal minor remains nonzero on an open neighborhood where the rank is constant. Gaussian elimination on its pivot block extends each kernel vector v as a local rational/analytic kernel section. Differentiate Jv=0, then left multiply by H^T; the derivative of the section disappears because H^T J=0. The argument also works over a field using the local algebraic rank-constant identity and formal differentiation. It does NOT assert the identity at an arbitrary rank-deficient specialization.

For each t, the actual pointwise Hessian of H(x_t,y_t,z_t) is the symmetric block matrix

    B_t(H) = [[0, H(-,-,z_t), H(-,y_t,-)],
              [H(-,-,z_t)^T, 0, H(x_t,-,-)],
              [H(-,y_t,-)^T, H(x_t,-,-)^T, 0]].

The previous identity with xi supported at t proves B_t(H) v_t=0 for every H in L and v in K. Its radical contains the three independent radial vectors (x_t,0,0),(0,y_t,0),(0,0,z_t), by the three tangent-annihilation equations. It therefore descends to a bilinear form on the projective tangent quotient of dimension D-1.

Assume f(r-1)<N, and work with a tuple generic for J_r and all its (r-1)-subtuples. A generic p_t=x_t tensor y_t tensor z_t is not in the proper tangent span of the other r-1 points: the rank-one products span the full ambient space, and p_t is an independent generic choice after fixing the others. This holds for all t simultaneously. Projection of K to the t-th full parameter block has dimension (D+2)+f(r-1)-f(r), by subtracting the dimension of the subkernel with v_t=0. Its intersection with the radial three-space has exactly dimension 2: radial variation at t has derivative a scalar times p_t, and no nonzero multiple of p_t can be cancelled by the other points. The two usual scaling relations give the entire radial intersection. Hence the dimension of the projected flex modulo radial directions is exactly

    eta = D+f(r-1)-f(r).

It lies in the common kernel of all B_t(H) on the projective tangent quotient. Thus the stacked Hessian has nullity >=eta at EVERY marked point, not only at some point. If f(r)<rD, then eta>0: generic f(k) is submodular in cardinality, because on a generic r-tuple all subtuple ranks are f(k), and dimensions of subspace sums are submodular. Its successive increments are nonincreasing, so f(r)-f(r-1)<=f(r)/r<D. This holds in particular at a hypothetical defect at expected rank.

## 3. General rank-increment bound and a conditional last-term completion criterion

Use an arbitrary orientation of the dimensions (u,v,w), with w>=2, r>=w, r<=uv. At generic first/second pairs, the nonzero matrices of the common evaluation annihilator V have minimum rank

    lambda = min {j>=1: j(u+v-j)>r}

when uv>r. In the marked contraction space N_t={M in V: M(x_t,-)=M(-,y_t)=0}, the minimum nonzero rank is

    rho = min {j>=1: j(u+v-2-j)>r-1}

when (u-1)(v-1)>r-1. To see both formulas, quotient by zero or one specified first/second vector, respectively. The rank<=j projective determinantal variety has dimension j(U+V-j)-1 in U-by-V matrices. For every fixed nonzero matrix each independent rank-one evaluation imposes a hypersurface on the product of projective factors. The incidence dimension excludes such a rank generically if j(U+V-j)<=number of evaluations. Conversely, the projective dimension theorem guarantees a nonzero matrix in the intersection if j(U+V-j)>number of evaluations. All finitely many marked and orientation conditions can hold together. This re-proves exactly the F042 k=0,1 cases needed here.

Suppose f(r)<N and r>=max(a,b,c) with r<=min(ab,ac,bc). Then every N_t in each orientation is nonzero: otherwise the generic annihilator is zero because the third factors span their axis. Every nonzero H has an active contraction H(z_t) at some t in each orientation. Such a contraction has rank>=rho, and the corresponding principal off-diagonal block of B_t has rank 2 rank(H(z_t)). The whole Hessian rank is at least this; quotienting by its radial radical does not change rank. Hence eta <= D-1-2 rho for each orientation, yielding the rigorous necessary bound

    f(r)-f(r-1) >= 1+2 max_i rho_i     whenever f(r)<N.

Consequently if f(r-1)>=N-(1+2 max_i rho_i) then f(r)=N. At r=ceil(N/D), if f(r-1)=(r-1)D is known, it suffices that the slack sigma=rD-N >= D-1-2 max rho_i. Indeed a hypothetical positive corank would give eta=sigma+corank and violate the Hessian bound. This is a conditional bridge from independent subgeneric tangents to full expected-rank span, not a proof of the subgeneric premise. In particular, a nonzero Hessian at one arbitrary specialized configuration is NOT a certificate of generic defect or its absence.

## 4. General Schur-complement rank lifting, including second order

Let J(t) be the original Jacobian along any affine-linear perturbation of the factors. Its entries are quadratic in the factors, so J(t)=J0+t J1+t^2 J2. At any starting configuration let R=rank J0, choose R pivot rows P and columns C with invertible A0=J0[P,C], and bases L,K of its left and right kernels. Transform rows to the selected rows followed by L^T and columns to the selected columns followed by K. Both transformations invertible: linear independence follows from the invertible pivot and the kernel conditions. The transformed matrix has blocks A(t),B(t),C(t),D(t); at zero A(0)=A0, other blocks zero. Work over C((t)) (or a rational function field). Its rank is exactly R+rank S(t), where S(t)=D(t)-C(t) A(t)^(-1) B(t). In particular

    S(t)=t S1+t^2 S2+O(t^3),
    S1=L^T J1 K,
    S2=L^T J2 K-(L^T J1[:,C]) A0^(-1) (J1[P,:]K).

Thus rank J(t)>=R+rank S1, by specializing S(t)/t at zero. Put s1=rank S1, and let L1,K1 be bases of the left/right kernels of S1. Apply the same first-order argument to S(t)/t (power-series entries, pivot invertible at zero). It gives

    rank J(t)>=R+s1+rank(L1^T S2 K1).

This is an actual two-step rank certificate, not counting arbitrary independent equations. Repeating elimination/division at a nonzero leading coefficient determines the rank over C((t)), since entries are rational functions and a nonzero rational function cannot vanish to infinite order. More explicitly, if generic-line rank is k, a nonzero k-minor has degree<=2k and its order of vanishing<=2k; the sum of the k finite invariant-factor valuations over C[[t]] is the minimum order of a nonzero k-minor (Smith normal form over this discrete valuation ring), hence <=2k. This bounds the necessary order of the invariant factors, but does NOT assert that order 2 always suffices or prove any missing determinant nonzero.

### Exact connection to F035 and the limitation of first order

Start with r distinct occupied cells t=(i,j) of an a-by-b grid, x_t=e_i,y_t=f_j,z_t generic. Assume at each missing cell the incident third vectors (all occupied points in its row or column) are independent, i.e. its degree sum <=c and genericity. J0 splits by output matrix cells: occupied cells have their entire c-space spanned by the third variations at that cell; missing cells have precisely independent incident z_t vectors from the first/second variations. All right-kernel relations are therefore generated by a derivative into an occupied cell minus the matching third-coordinate derivative at that cell. Two of these per occupied point are the usual scaling relations. Those scaling relations lift for every parameter and pair to zero in L^T J1 K.

For distinct t=(i,j'),s=(i,j), the derivative relation compares variation of y_t in f_j with variation of z_s in z_t. Pairing its derivative with H0 in L gives exactly sum_l (p_t[l]-p_s[l]) H0(e_l,f_j,z_t), where p_t are first-axis perturbations. Terms from the z_t perturbation vanish because H0=0 at occupied cells, and the y_s perturbation term vanishes because H0(e_i,-,z_t)=0. The column version gives the transposed F035 equation. Conversely these generate every nontrivial right-kernel relation by the cellwise description. Thus the F035 system is the transpose of the first projected derivative on the non-scaling relations, up to invertible basis changes. Its rank deficiency is intrinsic to this first projected order, under the explicit independent-incident condition. In particular the F037 all-support lower bounds for the *specified F035 system* imply a first-order lifting obstruction on all supports satisfying this condition in those orientations. Supports with overcovered missing cells can have extra initial kernel relations, and are NOT excluded by this claim. Higher-order lifting can escape this obstruction; the actual original rank can still be full.

## 5. Simultaneous high-rank incidence constraint (all critical formats)

Write a_1=a,a_2=b,a_3=c and k_i for the three flattening ranks of a hypothetical nonzero H. For orientation i let rho_i and lambda_i be the marked and unmarked matrix minimum ranks from §3 on the other two axes. If the marked space is zero then there is no H, so assume each rho_i exists. All nonzero contractions along axis i (not only at the marked inputs) have rank>=lambda_i, because they belong to the common evaluation annihilator V. Marked nonzero contractions have rank>=rho_i. This is a characteristic-zero generic condition.

**Auxiliary lemma.** If W is a k-dimensional space of bilinear forms on U x V, with every nonzero member having matrix rank >=lambda, its common zero locus in P(U) x P(V) has codimension >=min(k,lambda). Proof: fix [x] in P(U) and let e be the rank of the evaluation W->V*, M->M(x,-). If e=k, the y fiber has codimension k, or is empty. For e<k, consider incidence (x,[M]) with M(x,-)=0. Its dimension is at most (k-1)+(dim U-lambda-1). On the rank-e stratum the fiber over x has projective dimension k-e-1. Therefore the x-stratum has dimension <=dim U+e-lambda-1, hence codimension >=max(0,lambda-e). The y fiber has codimension e. Sum the two, obtaining at least lambda in this stratum. This proves the lemma including empty strata.

**Theorem.** Every possible nonzero generic annihilator at the expected critical rank satisfies

    Kdim = k_1*k_2*k_3 + sum_i k_i*(a_i-k_i) - 1
         >= max_i { 2*r*rho_i - (a_i-k_i)*max(0, 2*rho_i-k_i-min(k_i,lambda_i)) }.

Proof: fix the flattening rank triple. The projective variety of trilinear forms with ranks bounded by k_i has dimension at most Kdim: choose supporting k_i-dimensional dual subspaces on each axis, then a projective tensor in their product. Restrict to forms having the min-rank properties above; the dimension can only decrease. For fixed H and orientation i, call a label active if its contraction on that axis is nonzero. At generic marked inputs any subset of a_i vectors is independent, so at most a_i-k_i labels can lie in the contraction kernel (dimension a_i-k_i). At a fixed active label in the contact locus, fix the axis-i vector; the two other vectors must lie in the left and right matrix kernels of a matrix of rank>=rho_i, giving codimension >=2 rho_i in the product of the three projective spaces. At an inactive label the axis-i vector lies in its contraction kernel, codimension k_i. The remaining pair must be a common zero of the k_i-dimensional slice space, whose nonzero matrices have rank>=lambda_i. The auxiliary lemma gives additional codimension >=min(k_i,lambda_i). Thus if t labels are inactive, the fiber of the incidence of H and all r marked triples has codimension at least (r-t)2rho_i+t(k_i+min(k_i,lambda_i)). There are finitely many possible inactive subsets, and 0<=t<=a_i-k_i on the generic locus. Minimize this lower bound over that integer interval, giving the expression in braces. If Kdim is less than it for ANY orientation, the incidence dimension is smaller than the dimension of the full parameter space of r triples, so its projection misses a nonempty open set. Finite many rank triples and orientations allow simultaneous exclusion. This proves the necessary inequality.

This is stronger than merely imposing lower bounds on the three ranks individually. For example, take (a,b,c)=(100,110,120), expected r=4025 and hypothetical ranks (33,36,40). The rho values for the three oriented pairs are (20,21,22); the previous F042 individual and equality-bound restrictions hold. But Kdim=55594 and the new incidence lower bound is 177100, so such a simultaneous rank triple is impossible. This does not claim the format itself is defective or solved. The full rank triple has Kdim=1319999 and satisfies the inequality, illustrating the remaining gap.

For comparable growing dimensions a_i/N0 -> ell_i>0, r/N0^2 -> R=ell1 ell2 ell3/(ell1+ell2+ell3), rho_i/N0 -> (ell_j+ell_k - sqrt((ell_j+ell_k)^2-4R))/2 = tau_i. For a sequence of hypothetical nonzero annihilators, the theorem implies

    liminf (k1*k2*k3)/N0^3 >= 2R max_i tau_i,

because inactive corrections and Grassmann dimensions are O(N0^2). In the cubic ratio (ell_i=1) this gives liminf normalized product >= (2/3)(1-sqrt(2/3)) ~ 0.1223356, and at least one normalized flattening rank is asymptotically >= its cube root ~0.4966. Cubic generic rank is already known; this is an illustration of the all-ratio necessary condition, not a new solution of cubes. The bound does not rule out fully high-rank annihilators.

## 6. Exact finite regression evidence and unsuccessful bridge screen

Executed with Python and NumPy 2.3.5, exact integer modular Gaussian elimination, no floating-point rank. `python verify_F043.py`: six formats (3,3,3), (3,5,5), (4,5,6), (5,6,8), (5,7,16), (7,8,9) over each of GF101 and GF103. In all 12 checks the projected derivative computed by exact polynomial differencing matches its independent contraction-Hessian construction. All actual perturbed ranks reach the certified lower bound; the four nondefective formats achieve full row rank in both fields. In the two known exceptional formats, all pointwise Hessian-block constraints on every kernel basis vector were independently checked, as were the projection dimension identity (minus two scaling directions) and common-nullity lower bound. These finite checks are not a characteristic-zero upper bound on a generic rank. The sample common-nullities for 3x3x3 differ across finite samples, so do not infer an exact universal Hessian nullity from them.

`python verify_second_order.py`: same original tangent map, two fields, four formats, explicit independent pivot inverse and exact S2 correction. Results identical in the two fields: (3,5,5) initial R=63, s1=10, s2=1, certified rank 74, actual 74/75; (5,8,20) R=636,s1=158,s2=6, full 800/800; (5,9,21) R=751,s1=188,s2=6, full 945/945; (5,10,25) R=990,s1=239,s2=21, full 1250/1250. First order alone was insufficient at these actual starting configurations. Full actual ranks modulo p give valid finite-format characteristic-zero witnesses by lifting the integer minor. The projected ranks alone do not imply characteristic-zero rank-lift lower bounds if ranks of J0 change with characteristic; the recorded projected computations are in the stated fields. These are verification examples, not new claims about all formats or literature priority.

`python refinement.py`: small-range arithmetic screen 3<=a<=8,a<=b<=10,b<=c<=min(15,(a-1)(b-1)), all feasible integer flattening triples k_i>=2 with k_i<=k_j k_l and all rho defined. The new necessary inequality excludes 19,868 of 57,292 candidate triples; after filtering by the previous basic F042 rank lower bounds and equality-saturation conditions, 2,148 of the remaining 25,774 are additionally excluded. These counts are excluded hypothetical rank strata, NOT distinct Friedland formats solved. The proof is independent of this arithmetic screen. Cube-ratio integer calculations in verification.log illustrate the asymptotic product lower bound.

`python screen_bridge.py`: using the prior F031/F034 local max-rank paper theorem, check the conditional last-term completion criterion using a disjoint subgeneric partition at r-1. For each orientation split the third width into n_i>=2, choose n_i<=m_i<=min(a,b,r-1), sum m_i=r-1, with n_i(r-1)+m_i(a+b-2)<=ab n_i. The previous local theorem plus common-factor open intersections makes f(r-1)=(r-1)D. The dynamic program checks maximum subgeneric mark capacity and compares to the analogous minimum superabundant mark budget at r. Screen 5<=a<=14,a<=b<=25,b<=c<=min(70,(a-1)(b-1)): 8,131 formats; 89 meet the bridge condition using this subgeneric partition, and ZERO of these escape the F034 superabundant disjoint-block sufficient criterion. This attempted use of the bridge did NOT add new rank-sharp formats beyond that prior method in the tested range. No assertion outside that finite screen. Only this optional screen uses the prior marked local theorem.

## 7. Status and literature

Friedland, arXiv:0805.3777 (LAA 436, 2012), Conjecture 5.1, remains listed as open by the exact FormalConjectures statement and Left to Solve. Related Hessian/contact-locus methods are known in the literature, in particular Chiantini–Ottaviani–Vannieuwenhoven, An algorithm for generic and low-rank specific identifiability of complex tensors, arXiv:1403.4157. Our statements are independent derivations for the genuine rank Jacobian, not claims of first discovery, and not a substitution of identifiability for nondefectivity. See also Abo–Ottaviani–Peterson, Induction for secant varieties of Segre varieties, Trans. AMS 361 (2009). No lean/lake executable was found in the working container; no new Lean verification, standard-axiom audit, or official submission is claimed. The outstanding problem is a uniform proof of full rank of the actual Gale map or, equivalently, enough nonzero higher-order Schur coefficients to remove every possible defect; the simultaneous high-rank strata remain open. No universal proof that the second-order certificate suffices.
