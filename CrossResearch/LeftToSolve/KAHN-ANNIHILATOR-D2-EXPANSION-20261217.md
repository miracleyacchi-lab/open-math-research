# Kahn: annihilator expansion in arbitrary dimension and exclusion of the quadratic boundary for deficit at least three

> **Subsequent audit (2026-12-17):** For a minimum-order Kahn counterexample every proper independent row product is nonzero by restriction to an invertible smaller minor. Hence the doubled permanent-rank deficit is exactly one. Any minimum-order branches with deficit ≥2 discussed below are vacuous; their exclusion is not additional progress on the minimum-order problem. See [the correction and new dual-direction lemmas](KAHN-MINIMAL-DEFICIT-AUDIT-DUAL-LOCAL-20261217.md). The original text is retained for provenance.

2026-12-17 JST. Partial paper results, not a proof of the unrestricted conjecture. No Lean kernel verification, no upstream submission, no claim of historical priority. The new results below do not rely on the claimed fixed-order proofs through order seven.

## 1. Setup and exact scope

Write E for the space of linear forms, R_m=F[x_1,...,x_m]/(x_i^3), and supp for the coordinate support. In char !=2 the permanent rank of [A A] is the maximum number of selected rows whose product of linear forms is nonzero in R_n: a bounded coefficient multiplied by the corresponding exponent factorials equals the repeated-column permanent. In char2 the determinant already proves Kahn; in char3 the cube ideal is invariant under invertible linear coordinate changes.

For the remaining characteristics work over an algebraically closed field F of char0 or p>=5, and assume n is the smallest order of a counterexample over F. It suffices to look for such a counterexample: scalar extension to the algebraic closure preserves independence and vanishing, and one can then take the smallest order over that closure. Minimality over the original smaller field alone is not assumed to persist under extension.

Put r=perrank([A A]), k=n-r>=1, choose r independent rows with nonzero product f in R_n, let B be their linear span and U the span of the k remaining rows. Thus E=B direct sum U, U annihilates f, and for every product of r<n independent forms in an ambient space of dimension >=r, nonvanishing follows from minimality by choosing an invertible r-column minor. This consequence of minimality will be used for cube-compatible specializations of f.

Dependencies:
- Previous KAHN-ANNIHILATOR-COMPOUNDS-MIXED-20261217.md, exact blob 96c9a4c7bd196e6ac9367993b52c85e2efb92088: annihilator formula and lower bounds. Reprove the needed formula below. No dependence on the unverified order-seven proof chain.
- Previous KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md, blob b044f3e72b28e796707161b39a0579711e793de0: power-kernel formula, used for the large-support quadratic case and the general high-characteristic weight constraint. This is a consequence of Wilson's theorem, as recalled below.
- Original Kahn conjecture: https://www.openproblemgarden.org/op/the_permanent_conjecture ; M. DeVos, Matrix Choosability, JCTA 90 (2000), 197–209, Conj. 3.3, https://www.sfu.ca/~mdevos/papers/pliant.pdf .
- Official arbitrary-order target freshly checked: https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2 ; it quantifies arbitrary finite row and column types over an algebraically closed field, with column supports zero or >=4. It is still an open proof step. The present partial result does not close it.
- R. M. Wilson, A Diagonal Form for the Incidence Matrices of t-Subsets vs. k-Subsets, European J. Combin. 11 (1990), 609–615, Theorems 1–2, https://www.sciencedirect.com/science/article/pii/S0195669813800467/pdf#page=1 . This is a proved external input. Also rechecked B. Kisley and B. Shader, Matrices whose permanent rank equals half their rank, DOI 10.23952/cot.2025.49, and the claimed characteristic-zero Saxton–Yu proof https://itsdavis.com/solved-conjectures/results/saxton-yu/ (14 December 2026; no external referee or Lean verification indicated). Neither is needed for the new theorems here. A limited literature search did not establish historical novelty.

## 2. Annihilator formula and the entire linear annihilator

For any subspace U' of dimension a in E, choose a coordinate-image basis of E/U', with root coordinates y_1,...,y_(n-a), and take the remaining coordinates as pivots x_1,...,x_a. The basis of U' is x_i-l_i(y). By coefficient comparison in x_i of (x_i-l_i)f=0, if f is annihilated by U' then uniquely

    f = H(y) prod_(i=1)^a (x_i^2+x_i l_i+l_i^2),
    l_i^3 H=0 for all i.                                      (1)

Indeed the coefficients of x_i^0,x_i^1,x_i^2 satisfy f_0=l_i^2 f_2, f_1=l_i f_2, l_i^3 f_2=0, and one iterates since each l_i only uses root coordinates. The coefficient of prod x_i^2 recovers H, so this parametrization is injective and no cancellation of zero divisors is used. The converse follows from (x_i-l_i)(x_i^2+x_i l_i+l_i^2)=-l_i^3 in the cube ring. If f has degree r, deg H=r-2a and H!=0.

For the original U of dimension k, write d=r-2k=3r-2n. Let W=Ann_1(f) be the entire linear annihilator. Every linear form decomposes uniquely as an element of U plus a root-coordinate form. Comparing the coefficient of prod x_i^2 in the product with f gives the exact equality

    W = U direct sum Ann_1(H),                                (2)

where Ann_1(H) is computed in the root cube algebra. Indeed L(y) annihilates f iff L(y)H=0 by the injective parametrization. This also makes the dimension of Ann_1(H) independent of the choice of coordinate-image basis of E/U.

## 3. Short annihilators lie in the selected row space; stronger dimension bound

Lemma 1. Every nonzero annihilator w in W of support <=2 has its entire coordinate support span contained in B.

For support one scale w to x. Formula (1) for a single pivot gives f=x^2 H. Setting x=0 kills f. The specialization on E has kernel F x, and if the r selected rows remained independent, smaller-order minimality would give nonvanishing of their restricted product. Thus x belongs to B.

For support two scale w to x-a y, a!=0. Formula (1) gives f=(x^2+a xy+a^2 y^2)H with H independent of x. Substituting x=c y is a well-defined cube-algebra homomorphism for every c, and kills f for both distinct roots of c^2+ac+a^2 (discriminant -3a^2!=0). At either root the r selected rows must become dependent, by minimality. The one-dimensional kernel of the linear specialization is span(x-cy), hence lies in B. The two distinct kernel directions span x,y. QED.

Consequently no nonzero element of U has support <=2, since U intersects B trivially. In any pivot basis of U every l_i has support at least two. In particular l_i^3!=0, as witnessed by a nonzero coefficient 3 a^2 b for two nonzero coefficients a,b.

Theorem A. If k>=2, then

    r >= 2 dim W + 2,
    dim Ann_1(H) <= floor((d-2)/2).                            (3)

Proof: use formula (1) for W itself, a=dim W and residual H' of degree d'=r-2a>=0. If d'=0, H' is nonzero scalar, so each pivot right side l_i satisfies l_i^3=0 and has support <=1. Hence W is spanned by short forms, which by Lemma 1 lie in B, contradicting U subset W and U intersect B=0.

If d'=1, H' is a nonzero linear form. A linear form L with support at least three acts injectively by L^3 on linear forms in the cube algebra in char!=2,3. To see this, the outside degree-one components are nonzero unless their coefficients are zero, and on its support normalize L to sum of the active variables. Restrict to any three active variables. Coefficients at y_i^2 y_j^2 of L^3 N are 3(N_i+N_j); all pair sums zero force all coefficients zero. For L with support exactly two, a u+b v, the kernel on linear forms is exactly the line F(a u-b v): outside components vanish and the local degree-four coefficient is 3ab(b N_u+a N_v). Thus every pivot l_i has support <=2, and all the l_i with support two are proportional on the same coordinate pair, since their one-dimensional annihilator contains the same H'!=0. All pivot equations with support <=1 on the right are short. For any two remaining pivot equations a scalar combination cancels their proportional right sides and produces a short form. Therefore W modulo the span of its short elements has dimension at most one. By Lemma 1 the short elements lie in B, whereas U injects into W/(W intersect B) and has dimension k>=2. Contradiction.

So d'>=2. By (2) this gives (3). In particular, whenever d=2 or 3 and k>=2, H has no nonzero linear annihilator. This part is independent of Wilson.

## 4. General simultaneous capacity obstruction (any d)

Return to a pivot basis of U, with r root coordinates, and denote S_i=supp(l_i). In addition to the absence of short U elements, the following holds.

Theorem B. For every such coordinate-image basis there exists a single bounded exponent vector e with a nonzero coefficient in H, of degree d, such that simultaneously

    e(S_i)>=1 for every i,
    2|J| + e(S_J) <= 2|S_J| for every nonempty J subseteq [k],
    S_J = union_(i in J) S_i,  e(S)=sum_(j in S) e_j.           (4)

Moreover, if char0 or p>d+3, *every* nonzero coefficient exponent e of H satisfies e(S_i)>=|S_i|-1.

Proof of the simultaneous capacity bound: write the selected r row forms as a coefficient matrix [B_x B_y]. Let D(t_1,...,t_k) be the determinant of their restricted r-by-r coefficient matrix after x_i -> t_i(y) in the ordinary space of linear forms. At t_i=l_i, D!=0 because the selected row space B complements U. D is affine separately in the coefficient vector of each t_i, since the substitution changes the matrix by a rank-one update. (The determinant terms using two columns from the same update vanish.) The finite choices t_i=0 or y_j with j in S_i affinely span the space of t_i supported on S_i. Repeated affine interpolation shows that at least one tuple of these choices has D!=0. These choices are legitimate cube-algebra specializations. The restricted product f must be nonzero by smaller-order minimality. By (1), it is exactly

    H prod_i (t_i^2+t_i l_i+l_i^2).

In its ordinary expansion, a surviving bounded monomial with nonzero coefficient must have at least one nonzero term in the coefficient sum, obtained from an exponent e of H and degree-two monomials of the factors. For i in J those latter monomials use only S_J, contributing degree 2|J| there. The bounded exponent capacity in S_J is 2|S_J|. This gives one and the same e satisfying all subset inequalities. Independently, from l_i^3 H=0 and l_i^3!=0, comparing the degree-zero component of H on the coordinates S_i forces that component zero; thus every monomial of H meets S_i, giving the first inequality.

For the stronger weight condition in the stated characteristics, compare the coefficient of each fixed outside monomial in l_i^3 H=0. The inside degree b of that coefficient satisfies b<=d. If b<=s-2 where s=|S_i|, then multiplication by l_i^3 is injective on inside degree b: 2b+3<=2s and p>b+3 (or char0). This is the Wilson power-kernel result. Thus no coefficient with inside degree <=s-2 can occur, proving e(S_i)>=s-1.

For clarity the Wilson result follows by embedding the cube algebra on s variables into the square-zero algebra on 2s variables by y_j -> a_j+b_j. The image is the fixed subalgebra for the pair swaps because 2 is invertible. Multiplication by the sum of the Boolean variables to power k0<p is k0! times the inclusion matrix from b- to (b+k0)-subsets. Wilson gives rank contributions binom(2s,i)-binom(2s,i-1) for i<=b with binom(b+k0-i,k0) nonzero mod p. Lucas's theorem shows that the missing indices (b-i mod p >=p-k0) are exactly the nonzero rank indices for the multiplication by the complementary power p-k0 from degree b-p+k0 to b, under 2b+k0<=2s. The composition is zero by Frobenius, so kernel=image. Averaging a preimage over the pair swaps descends the identity to the cube ring. In char0 Wilson gives injectivity. Extra variables outside the support are handled by comparing their monomial components. QED.

Corollary B1 (subspace support expansion). For every nonzero j-dimensional subspace U_0 of U,
    |supp(U_0)| >= 2j+1.                                      (5)
Here supp(U_0) is the union of the supports of its elements. Indeed (4) implies |S_J|>=|J|+1 for nonempty J. For any coordinate set T with q=dim(U intersect F^T)>=1, choose a coordinate-image basis of E/U extending a basis of the images of T chosen from T. Among T there are q pivots, and their right sides are supported on the |T|-q retained root coordinates from T. Applying (4) to these q pivots gives |T|-q>=q+1, i.e. |T|>=2q+1. Apply with T=supp(U_0) and q>=j. This works for arbitrary j, not only short rows or small fixed dimensions.

Corollary B2. In every pivot basis the graph on root coordinates with an edge for each l_i of support two has no repeated edge and no cycle: for the edge subset of any multigraph cycle, including a parallel-edge pair, |S_J|=|J| contradicts (4). Thus it is a forest. Its matching number is at most d, since the support of any monomial of H meets every edge. If Ann_1(H)=0, every vertex has degree at most d, and hence the number of such edges is at most d^2. To prove the degree bound, fix a vertex u with m distinct neighbors v_j, write H=H_0+u H_1+u^2 H_2. For each edge l_i=a u+b v_j, its local degree-zero coefficient in H vanishes, so every monomial of H_0 has positive v_j exponent. If m>d, H_0=0. Then the local degree-one equation for l_i^3 H=0 forces the v_j-degree-zero part of H_1 to vanish, since its missing companion from H_0 is zero (the local linear kernel is F(a u-b v_j)). Hence H_1 contains every v_j in every monomial and is zero because its degree is d-1. This would make uH=0, contrary to Ann_1(H)=0. Thus m<=d. A monomial of H supplies a vertex cover of size <=d, so at most d^2 edges.

These support conditions apply to the particular U complementary to a maximal nonzero product, not to every arbitrary subspace of the rows of A.

## 5. Exact quadratic kernels needed at d=2

Assume d=2 and k>=2, so H is an ordinary quadratic (no cube relations in degree two), H!=0, Ann_1(H)=0 by Theorem A. Let l be any pivot right side.

(A) If support(l)=2, say l=a u+b v, then
    H=Q(u,v)+(a u-b v)N,
where Q is a quadratic in u,v and N is linear in the outside variables. Indeed the local degree-zero component vanishes, the local degree-one kernel of l^3 is exactly the stated line by Section 3, and degree two times l^3 exceeds local capacity four.

(B) If support(l)=3, H uses only those three variables. The local degree-zero and degree-one maps by l^3 are injective as proved in Section 3, so all positive outside-degree components are zero. If such an H uses only one or two of those variables, normalize l=u+v+w and let H=a u^2+b uv+c v^2 (allow zero coefficients). The degree-five coefficient equations at u^2 v w^2 and u v^2 w^2 give a+b=c+b=0 after division by 3, hence H=a(u^2-uv+v^2). This has nonzero linear annihilator u+v (the product is u^3+v^3). Thus Ann_1(H)=0 implies H uses all three variables.

(C) If support(l)>=4, Wilson's power-kernel formula in degree two for l^3, 2*2+3<=2s, shows injectivity in char0 or p>=7. In char5 the kernel is exactly F l^2, since the complementary power is l^2 and its input degree zero. This includes extra variables outside the support, by coefficient comparison. Consequently the large-support case is impossible unless char5 and H=c l^2, c!=0.

In fact (C) is impossible for k>=2 even in char5: any second l' with support>=4 yields H=c' (l')^2, so l' proportional to l by factorization in the ordinary polynomial domain. Subtracting suitably scaled pivot equations gives a support-two nonzero element of U, forbidden. If support(l')=3, (B) requires H to use only three variables, impossible because l^2 has a nonzero square coefficient at every active variable. If support(l')=2, choose an active variable of l outside that pair; its squared monomial has a nonzero coefficient in H outside the pair, contrary to (A).

Thus for d=2,k>=2, every pivot right side in every basis has support two or three.

## 6. Exclusion of d=2 for k>=3; classification of the residual k=2 case

Theorem C. In a minimal counterexample with k>=3, d>=3. Equivalently r>=2k+3.

Proof: d>=2 by Theorem A. Suppose d=2. We will classify any pivot basis using Section 5.

If a pivot right side l_i has support S of size three, (B) says H uses exactly S. Every other l_j of support three must have the same support, since H uses exactly the three active variables of each. A support-two l_j must use a subset of S: a disjoint pair contradicts the absence of outside-only terms in (A); if its support meets S in exactly one coordinate u, its other coordinate v is absent from H. In (A), the absence of v from H forces N=0 and Q a scalar multiple of u^2, contradicting (B). So every right side is supported on S. The capacity inequality (4) for all pivots then requires 2k+2<=6 because H has degree two in S. Hence k<=2.

If there is no support-three right side in the chosen basis, all supports are pairs. If two distinct pairs intersect, change the coordinate-image basis: writing their right sides as a y_u+b y_v and c y_v+d y_w with distinct u,v,w and all coefficients nonzero, exchange the root y_v for the first pivot coordinate x_i. Its image equals a y_u+b y_v, so this is still a basis of E/U. In the new basis the second pivot right side becomes (c/b) x_i-(ca/b)y_u+d y_w, of support three. Formula (1) applies in that new pivot basis with the same d, and Theorem A again guarantees no linear annihilator of the new multiplier. The preceding support-three case implies k<=2.

Otherwise the pairs are mutually disjoint, since repeated edges are excluded by Corollary B2. Every nonzero monomial of H meets every such pair by (4), while its total degree is two, hence there are at most two pairs. Again k<=2. Contradiction in every case if k>=3.

Combining with r>=2k from the elementary annihilator formula, and r>=2k+2 for k>=2 from Theorem A, gives
    perrank([A A]) >= ceil((2n+3)/3)
in every minimal counterexample of order n>=9: when k<=2 and n>=9 one has d=n-3k>=3 directly; when k>=3 use Theorem C. In particular the newly excluded boundary r=2k+2 occurs at n=3k+2>=11, an infinite sequence of orders (11,14,17,...). Char2,3 have no counterexamples, so this restriction includes all relevant characteristics.

Residual k=2,d=2 (n=8,r=6): either a coordinate-image basis can be chosen with a support-three right side, in which case both right sides and H are concentrated in three root coordinates and U and f in the five corresponding pivot/root coordinates; or the two pair supports are disjoint in a chosen basis. In the disjoint-pair case (A) and the degree-two condition force
    H=c(a u-b v)(a' w-b' z),
where the right sides are a u+b v and a' w+b' z, all four coefficients nonzero. To see this, each monomial has degree one on each pair, and for either pair its local degree-one kernel must be the specified line. Thus their coefficient tensor is the product of the two kernel vectors. In the latter case the full f in (1) is a scalar times a product of two alternating cubics on disjoint coordinate triples, after nonzero coordinate scaling and a sign change of the pivot in each triple: for one pair, with rescaled u,v, the identity in the cube ring is
    (x^2+x(u+v)+(u+v)^2)(u-v)
      = x^2(u-v)+x(u^2-v^2)+u^2 v-u v^2
      = (x+u)(x+v)(u-v)   in the cube ring,
since the discarded pure cubes vanish.
Neither of these residual order-eight types is proved impossible in this note. In particular order eight itself is not solved; the k=1 stratum is separate.

## 7. Verification actually run and limitations

The accompanying check_kahn_annihilator_d2.py was executed locally with Python 3 and exact modular arithmetic (no floating point). It checks the dimensions of quadratic kernels of l^3 over F5,F7,F11, their supported-on-two-coordinates restriction in the support-three case, and the relevant two-form intersection exclusions. Actual stdout:
    single-form kernel dimensions 210 PASS
    triple and external pair 140 PASS
    overlapping triple supports 152 PASS
    TOTAL 502 PASS

SHA256 of the locally executed code and stdout:
    136f8fcc60fd679494f6194fa37edf4d5291b6ca5c1ed56b67180a3183ef8d42  check_kahn_annihilator_d2.py
    8b02dedab24108bcc538d74959ae55b3fe1fe3e1f25671ef890bb433fe09143e  check_kahn_annihilator_d2.log

These checks are supplementary to the algebraic proof over arbitrary fields of the stated characteristics. They do not enumerate all hypothetical counterexamples, and they do not prove an extension-field result by sampling. No full arbitrary-order solution, no proof of the remaining n=8 cases, no new mixed order-five closure, no Lean execution or upstream submission. Previous low-order claims were not reaudited in full. Future useful directions are the degree-three annihilator, the capacity obstruction (4) across all coordinate-image bases, and the two residual quadratic order-eight structures. The new arbitrary-dimensional lower bound and support expansion do not depend on those unfinished branches.
