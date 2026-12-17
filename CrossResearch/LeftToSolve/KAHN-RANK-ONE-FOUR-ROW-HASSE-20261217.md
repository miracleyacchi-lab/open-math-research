# Kahn: four-row rank-one block exclusion (four of five support sizes) and Hasse/permanent-rank obstruction
2026-12-17 JST. General partial paper results. NOT a proof of arbitrary order, NOT Lean-checked, no priority claim. In the rank-one local theorem the two-coordinate common-form case at j=1,2 remains unresolved.

## 1. Dependencies and exact target

Let S_t=F[x_1,...,x_t], I_b=(x_1^b,...,x_t^b), R_t=S_t/I_3. The Kahn statement for char !=2 is nonvanishing of a product of n independent linear forms in R_n, since a bounded coefficient multiplied by prod e_i! gives the corresponding permanent from [A A]. Char2 follows from determinant, char3 from Frobenius invariance of I_3. Work in char0 or p>=5.

Previous repository files, inspected or already in the current research chain:
- KAHN-INVERSE-RANK-ONE-BLOCK-20261217.md, blob c8f5f72486cb928c2f154dd108009e22f434b5be, Theorems A/B/C: rank-one block reduction for arbitrary r, complete local exclusion for r<=3. We reuse its reduction and its multiplication kernel, not the low-order proof chain.
- KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md, blob b044f3e72b28e796707161b39a0579711e793de0: Wilson-based power-kernel identity.
- KAHN-GENERAL-DIAGONAL-PAIR-20261217.md, blob 6a040e0fa963401ad1a66fba0fd679220209ead8: inverse-square Hessian obstruction at permanent rank n-2.
- KAHN7-ALL-FIELDS-SPARSE-CLOSURE-20261217.md, blob 0a3fa4ef06e678d559c3ec567b2ccb871a2e8c7a: existing order-seven paper claim, not independently reaudited here. The new results do not depend on that claim.

Original Kahn conjecture https://www.openproblemgarden.org/op/the_permanent_conjecture ; official arbitrary-order reduced target https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2 . DeVos, Matrix Choosability, JCTA 90 (2000), 197-209, Conj. 3.3, https://www.sfu.ca/~mdevos/papers/pliant.pdf ; Yang Yu, The Permanent Rank of a Matrix, JCTA 85 (1999), 237-242, DOI 10.1006/jcta.1998.2904 (permanent rank >= half ordinary rank); Wilson, A Diagonal Form for the Incidence Matrices of t-Subsets vs. k-Subsets, European J. Combin. 11 (1990), 609-615, Theorems 1-2 (multiplication kernel). Also examined the claimed December 14, 2026 characteristic-zero Saxton-Yu proof https://itsdavis.com/solved-conjectures/results/saxton-yu/proof/ . Its use of division by positive integers in a logarithmic de Rham complex does not directly extend to arbitrary positive characteristic. No dependence on that unrefereed claim. Targeted literature searches did not establish historical novelty.

## 2. A quartic differential lemma in arbitrary ambient dimension

Lemma 1. Let G in (I_3)_4 be an ordinary homogeneous quartic in t>=2 variables. Let v_1,...,v_{t-1} be a basis of the hyperplane z=0, z a nonzero linear form, and suppose D_{v_i}^2 G=0 as ordinary polynomials for every i. Then G belongs to (z). More strongly, if |supp z|>=3 then G=0. If the directional vectors instead form a basis of the full t-dimensional space, G=0 without any z.

Proof. First assume the directional matrix V=(v_1,...,v_{t-1}) has no zero row; this holds for a hyperplane whose normal has at least two nonzero entries, or a full basis. Write uniquely
    G=sum_(a,b) h_ab x_a^3 x_b.
Let r_a be row a of V. In characteristic !=2,3, comparison of the mixed and pure coefficients of D_v^2 G, divided by 6, gives
    h_ab r_a^[2] + h_ba r_b^[2] = 0 (a!=b),
    r_a circ (2 h_aa r_a + sum_(b!=a) h_ab r_b)=0.
Here ^[2] means entrywise square and circ means entrywise multiplication. Partition the indices into classes of proportional nonzero squared rows. Cross-class h_ab=h_ba=0 by linear independence of the two squared rows. Within each class, rescale the coordinates to make the squared rows equal. This is possible over F itself: if r_a^[2]=c r_b^[2], choose any nonzero coordinate of r_b; c is the square of the ratio at that coordinate. Rescaling variables preserves the hypotheses. Then h_ab=-h_ba within each class. The second relation, on the common nonzero coordinates of the class, becomes
    (H_off+2 diag(h_aa)) V_class=0.
It also holds on the common zero coordinates. Write this square class matrix as M; its off-diagonal part is skew-symmetric. If the class rows of V are independent, M=0. For a full basis this is always true.

For the hyperplane, the unique dependency of the rows of V is z, so a dependent class must contain supp z. Its left kernel is span(z restricted to that class), and consequently M=u z^T on the class. Skew-symmetry off the diagonal implies u_a z_b=-u_b z_a whenever a!=b. If z has >=3 nonzero coordinates, dividing by those entries and comparing three pairs forces u_a=0 for every a in supp z (char!=2); comparing an outside coordinate with a nonzero z coordinate also forces the outside u entries zero. Thus M=0, and G=0.

If supp z={a,b}, the same comparisons force u=0 outside {a,b} and u_a/z_a=-u_b/z_b=c. With equal squared rows, their dependency also gives z_a^2=z_b^2. The possible remaining quartic is
    (c/2)(z_a^2 x_a^4-z_b^2 x_b^4)+c z_a z_b(x_a^3 x_b-x_b^3 x_a).
It is a scalar multiple of (z_a x_a-z_b x_b)(z_a x_a+z_b x_b)^3, hence in (z) (indeed (z^3)). This also covers c=0. If z has support one, restrict its coordinate to zero: the restrictions of the directions form a full basis on the other coordinates, so the full-basis case forces the restricted quartic to be zero. Thus G belongs to (z). QED.

## 3. The local r=4 span problem: statement and coefficient tool

Let z,U_1,...,U_4 be any basis of the linear forms in five variables. For j=0,1,2, the rank-one reduction would give a relation
    z^j F=0 in R_5,
    F=prod_i U_i + sum_(empty!=I subset [4]) c_I z^|I| prod_(i notin I) U_i.          (1)
Treat F as an ordinary homogeneous quartic. It is multiaffine in U_i when expressed in coordinates (z,U_1,...,U_4). Let v_i be the basis of z=0 dual to U_i on this hyperplane. Then D_(v_i)^2 F=0 as ordinary polynomials. Its restriction to z=0 is the product of four independent linear forms, so is nonzero.

Theorem 2. Relation (1) is impossible for q=|supp z|=1,3,4,5 for every j=0,1,2, and also for q=2 when j=0.

Proof tools: if j=0, F in I_3 and Lemma 1 contradicts its nonzero restriction; this holds for every q. If q=5, use the earlier power-kernel formula
    ker(z^j:(R_q)_d -> (R_q)_(d+j))=z^(p-j)(R_q)_(d-p+j)
for 1<=j<p, 2d+j<=2q, in odd char p; in char0 the map is injective in that range. With d=4, q=5, in char5 the possible kernel corrections are z^4 times a scalar for j=1, or z^3 times a linear form for j=2. Subtract such a representative from F; it is multiaffine in U_i and vanishes modulo z. In all other permitted characteristics no correction is needed. The resulting quartic is in I_3, contradicting Lemma 1.

For arbitrary q, split active coordinates X (on which z is supported) and inactive coordinates Y. Comparing the coefficient F_e of a bounded monomial Y^e in (1) gives z^j F_e=0 in R_q, with d=4-|e|. If d<=q-1, the kernel formula applies and F_e belongs to z R_q. For d<=2 this implies its ordinary restriction to z=0 is zero (there are no cubes of degree <=2). In q=4 and d=3 the kernel is zero except in char5, j=2 where it is z^3 times scalars. This observation is used below. All coefficient comparisons are in the indicated quotient, before lifting to ordinary polynomial identities.

For q=1, choose z as its sole active coordinate, and take coefficient of z^j in the vanishing relation. Then the product of the four independent restrictions U_i|_(z=0) is zero in R_4. This would be a quartic in I_3 on four variables with D_v^2 annihilation for a full basis (the basis dual to those restrictions), contrary to Lemma 1.

## 4. q=4 (one inactive variable), all j

Let w be the inactive variable, X=(x_1,...,x_4) the active ones, all coefficients of z(X) nonzero. Assume j=1 or 2. In degree w^1 the inside degree is 3, and w^2 the inside degree is 2. By section 3, the w^2 coefficient of F is zero as an ordinary polynomial; the w coefficient is a pure diagonal cubic except possibly a z^3 scalar term in char5, j=2. In the latter case subtract that scalar times w z^3 from F. This preserves multiaffinity in U_i (w is linear in z,U_i), and its restriction modulo z is unchanged. Consequently we have an ordinary identity
    F=G(X)+w sum_a c_a x_a^3 + w^3 sum_a h_a x_a + b w^4
with G an arbitrary quartic on X. Let r_a,r_w be rows of the 5x4 direction matrix. Comparing coefficients x_a w and w^2 in the vanishing second derivatives gives
    c_a r_a^[2]+h_a r_w^[2]=0,
    r_w circ (sum_a h_a r_a+2b r_w)=0.
All these rows are nonzero, and r_w is independent of the active row span (since the unique relation is z on the four active rows). The first equation implies c_a=h_a=0 unless r_a^[2] is proportional to r_w^[2]. Rescale those coordinates in the proportionality class of w to have equal squared rows, as in Lemma 1. Then c_a=-h_a, and the second equation gives sum_a h_a r_a+2b r_w=0 also at the zero coordinates of that class (all its rows are zero there). Hence b=0, and h_a is a scalar multiple of the coefficients z_a of z. If the scalar is zero, F is independent of w, so its restriction cannot be a product of four independent forms on the 4-dimensional hyperplane: degree in w is additive in a polynomial domain. Thus h_a=lambda z_a, lambda!=0; in particular all active rows belong to the squared-row class of w and c_a=-lambda z_a.

Modulo z, F=Gbar(X)-lambda w Hbar(X), where H=sum_a z_a x_a^3. The restriction is a product of four independent forms. It must have degree exactly one in w, so exactly one factor involves w, and Hbar is a nonzero scalar times the product of three independent forms on the 3-dimensional active hyperplane. Such a split cubic has singular locus precisely three distinct one-dimensional subspaces (in its factor coordinates at least two factors zero), over any field of char!=2,3.

Each of the four projected direction vectors v_i|_X is nonzero: every column of the direction matrix is nonzero, and the squared rows are equal across all five coordinates. Moreover each projected direction belongs to the singular locus of H restricted to z=0, because all four squared coordinates are equal and grad H(v_i|_X) is then a scalar multiple of grad z. Thus two of the four projections are proportional, by the three singular lines. Rescale one of the two direction vectors to make the projections identical, say u. The two w coordinates must now differ, since the original directions are linearly independent. The pure-X component of D_(u,t)^2 F=0 gives
    D_u^2 G = 6 lambda t sum_a z_a u_a x_a^2.
Subtract the two equations. Since their t values differ and every entry u_a is nonzero, lambda must be zero, contradiction. This closes q=4.

## 5. q=3 (two inactive variables), all j

Let X denote the two independent active coordinates after restricting z=0, and Y=(y,w) the inactive ones. For every bounded Y exponent of degree >=2, the coefficient inside degree is <=2, so section 3 implies its restriction is zero. In particular the bidegree (2,2) component of the split quartic Fbar=prod_(i=1)^4 (l_i(X)+m_i(Y)) is zero, and its component of Y-degree three is in span(y^3,w^3) with linear X coefficients. The four factors form a basis of the four-dimensional linear space; hence each of the X and Y restriction families has rank two. We may extend scalars to the algebraic closure for this proof.

Let r count nonzero m_i. If r=2, the Y-degree-two leading component is a product of nonzero forms, impossible. If r=3, say m_4=0, the leading Y-degree-three component implies prod_(i=1)^3 m_i is a pure diagonal binary cubic. Its two coefficients are both nonzero, since rank(m)=2 and factorization of a pure cube would give rank one. The cubic has no repeated factor in char!=3, since its gradient has no nonzero common zero. Thus the three m_i are pairwise nonproportional. The Y-degree-two equation, after canceling the nonzero l_4, is sum_(i=1)^3 l_i prod_(k!=i,k<=3) m_k=0. Evaluating at a nonzero point of ker m_i makes all other summands zero and forces l_i=0 for each i. Then three independent original factors lie in a two-dimensional space, impossible.

Now r=4. The Y-degree-two equation in the rational function field of Y is
    sum_(i<j) l_i l_j/(m_i m_j)=0.                           (2)
Classify proportionality of the four nonzero binary m_i, using rescaling of the original factors and changes of Y coordinates as needed (the original diagonal-cubic constraint is used below with its correct transformed form).

- Group sizes 3+1: normalize m_1=m_2=m_3=y, m_4=w. Equation (2) implies e_2(l_1,l_2,l_3)=0 and l_4(l_1+l_2+l_3)=0. If l_4=0, independence of the first three factors implies their l_i have rank >=2. But e_2 is a nondegenerate quadratic on three variables (matrix J-I up to scalar, determinant 2); its totally isotropic subspace has dimension <=1, contradiction. If l_4!=0, l_1+l_2+l_3=0 and the e_2 relation yield l_1^2+l_1l_2+l_2^2=0. Factor over the algebraic closure; in a polynomial domain this forces l_1,l_2 proportional, hence the first three factors have span dimension <=2. Contradiction.
- Group sizes 2+2: normalize the two groups to y and w. Multiplying (2) by y^2 w^2 gives l_1 l_2=l_3 l_4=(l_1+l_2)(l_3+l_4)=0. In each group at least one l is zero and the other is nonzero (independence), impossible.
- Group sizes 2+1+1: normalize m_1=m_2=y,m_3=w,m_4=a y+b w with a,b!=0. The double pole at y=0 implies l_1 l_2=0. Take l_1=0, l_2!=0. Multiply the remaining equation by y w m_4 and compare coefficients to obtain l_2(b l_3+l_4)=0 and l_3(a l_2+l_4)=0. Thus l_4=-b l_3. If l_3=0, three factors are entirely on Y, impossible; otherwise all l_i proportional, contrary to rank two.
- Group size 4 is impossible since rank(m)=2.

It remains to handle four distinct directions. Over the infinite algebraic closure choose a projective chart and rescale such that m_i=y-a_i w with a_i distinct. The previous coordinate axes for Y are now two independent binary linear forms b_1(y,w), b_2(y,w); the Y-degree-three constraint is that its coefficients lie in span(b_1^3,b_2^3), NOT necessarily span(y^3,w^3) after changing coordinates.

First all l_i are nonzero. Rank(l)=2 requires at least two nonzero; exactly two makes (2) a single nonzero term. If exactly three, taking residues of (2) at each of their distinct poles forces the other two l's proportional (the l_i is nonzero in the polynomial domain), hence rank <=1.

For all four nonzero l_i, the residue at each a_i of (2), setting w=1, implies
    sum_(k!=i) l_k/(a_i-a_k)=0.                             (3)
Put P(t)=prod_i(t-a_i). The coefficient of Y-degree three is, after w=1,
    g(t)=sum_i l_i prod_(k!=i)(t-a_k).
The map from the four coefficients l_i to polynomials of degree <=3 is an isomorphism by evaluation at a_i: l_i=g(a_i)/P'(a_i). As X varies, the l_i value vectors span a two-dimensional space (rank(l)=2), so their images g(t) span the full two-dimensional space generated by b_1(t,1)^3,b_2(t,1)^3. Equation (3) holds for every polynomial in that space.

The partial fraction identity
    g(t)/P(t)=sum_i g(a_i)/(P'(a_i)(t-a_i))
has constant regular coefficient at a_i equal to
    g'(a_i)/P'(a_i)-g(a_i) P''(a_i)/(2 P'(a_i)^2).
By (3) this coefficient is zero. Choose an a_i at which neither b_1(t,1) nor b_2(t,1) vanishes; at most two of the four distinct points are forbidden. Using g=b_1^3 and g=b_2^3 separately yields
    3 b_1'(a_i)/b_1(a_i)=P''(a_i)/(2 P'(a_i))
                         =3 b_2'(a_i)/b_2(a_i).
But for independent affine linear polynomials b_1,b_2, their logarithmic derivatives at a point where both are nonzero cannot agree: the numerator b_1' b_2-b_2' b_1 is their nonzero coefficient determinant. Char!=3. Contradiction. This closes q=3 and proves Theorem 2.

## 6. Arbitrary-order consequence; the exact remaining r=4 case

Recall the earlier general rank-one reduction, briefly: take a smallest-order counterexample over a fixed field, choose r rows J and r+1 columns T with rank A[J^c,T]=1. The local parts of outside rows are multiples of z, and the r inside row restrictions U_i together with z form a basis by full column rank. Write the outside product as sum_a Q_a z^a with coefficients in the outside cube algebra. By restricting local variables to one coordinate with nonzero z coefficient, the outside rows remain independent, so smaller-order minimality implies some Q_a!=0 for a<=2. Choose its smallest index j. Compare local degree r+j of the vanishing full product, and apply a linear functional on the outside algebra taking Q_j to 1. This gives relation (1) for r=4 (or its previous r version). This procedure does not cancel any element of a quotient with zero divisors.

Thus for every J of size four and T of size five in a smallest-order counterexample, either rank A[J^c,T]>=2, or rank is one with common local form supported on exactly two columns. Rank zero is impossible by full column rank. In the latter case three columns in T are supported entirely on J. In a core with column supports >=4 (e.g. after official sparse-column elimination over an algebraically closed field with minimality), those three columns all have exactly J as their support.

Equivalently, if four selected columns of A^(-1) have union of supports of size <=5, choose T containing that union. Their four independent restrictions belong to ker A[J^c,T], hence rank<=1, giving the above condition on three columns. If A has all column supports >=5, or no three columns with identical support of size four, such a union is impossible (for the latter conclusion assume column supports >=4). This strengthens the prior inverse-support expansion for r<=3. It does not show that all minimal counterexamples satisfy those extra support assumptions.

Unresolved local case: q=2 and j=1,2. In this case, writing x for the sole surviving active coordinate after z=0 and Y for the three inactive ones, the coefficient comparison only gives Fbar in the mixed-capacity ideal (x^2,Y_1^3,Y_2^3,Y_3^3). A proof that a product of four independent forms cannot lie in this ideal would finish this branch. No general proof of this auxiliary statement is claimed here. The tests below did not find an exception, but do not settle it.

## 7. Additional general reduction by squarefree coefficient extraction (all orders)

Let A be invertible of order n and P=prod_i L_i in the ordinary ring. Write r=prank(A), the largest size of a nonzero permanent minor, and delta=n-r. For every S subset [n] of size r, define the ordinary homogeneous polynomial in new variables z
    F_S(z)=[prod_(j in S) x_j] P(x+z)
          = sum_(I subset [n], |I|=r) per(A[I,S]) prod_(i notin I) L_i(z).
Here the coefficient operation sets the other x exponents to zero. The complement products are linearly independent as ordinary polynomials because the L_i form a coordinate basis; at least one F_S is nonzero. All F_S are multiaffine in L_i(z) and are annihilated by D_(v_i)^2, where v_i are columns of A^(-1).

If P in I_3, every F_S belongs to the mixed ideal
    (z_j^2:j in S) + (z_j^3:j outside S).
Indeed a monomial of P that contributes to F_S has exponent beta+1_S with some coordinate >=3. For each j outside S,
    partial_(z_j) F_S=F_(S union {j})=0,
where the larger squarefree coefficient is defined in the same manner and vanishes by maximality of permanent rank. In characteristic zero, or characteristic p with delta<p, the degree bound forces F_S to involve only the variables z_j for j in S. More generally in char p its outside exponents are multiples of p, a weaker but exact constraint. Thus when delta<p (or char0), at least one nonzero homogeneous degree-delta polynomial on the r variables of S lies in their square ideal and is killed by all n squared directional derivatives projected to S. This yields an explicit finite-dimensional linear obstruction for each S in arbitrary order, not an assertion that it is always injective.

For delta=1 this contradicts degree immediately. For delta=2 the polynomial is a diagonal quadratic and this recovers the prior squared-inverse row obstruction.

For delta=3 (char0 or p>=5), write F_S=sum_(a,b in S) c_ab z_a^2 z_b, uniquely. Let r_a denote the a-th row of A^(-1). The coefficient equations D_(v_i)^2 F_S=0, divided by 2, become for every b in S
    sum_(a in S) c_ab r_a^[2] + 2 r_b circ sum_(a in S) c_ba r_a=0.               (4)
This includes the correct factor 3 on c_bb. These are n*r scalar equations on r^2 unknowns. If perrank(A)=n-3 in a hypothetical counterexample, for at least one S of size n-3 the resulting explicit linear map has rank <r^2. In particular, if all these maps have full column rank and the entrywise square of A^(-1) is invertible, then any counterexample has perrank <=n-4. The proof for delta=2 is the previous result, and for delta=1 (or 0) the mixed ideal gives an immediate contradiction. This is a new exact test on the next permanent-rank stratum; it does not force a contradiction for all n. No assumption that ordinary derivatives detect p-th powers when delta>=p is used.

## 8. Actual finite regression and scope

The attached script check_kahn_rank_one_r4.py was actually executed locally using Python 3, integer modular arithmetic. For each p in {5,7,11} and q in {1,2,3,4,5}, it chose 100 seeded invertible bases (z,U_1,...,U_4), z normalized to sum of its first q variables; for each j=0,1,2 it explicitly verified that the coefficient vector of the distinguished term z^j prod U_i increases the rank of the span of the 15 remaining terms. All 4,500 tests passed (300 per p,q). This covers the unresolved q=2 only as a finite regression, not as proof. No extension-field exhaustive computation or Lean verification. No upstream submission. The full conjecture remains unresolved by this research; earlier fixed-order claims are not re-certified here. Next investigate the mixed-capacity local q=2 case and the linear obstruction (4) for the n-3 permanent rank stratum.
