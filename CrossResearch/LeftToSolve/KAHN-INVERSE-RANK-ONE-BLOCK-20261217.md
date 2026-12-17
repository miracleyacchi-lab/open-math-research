# Kahn: arbitrary-order rank-one block reduction and inverse-support expansion
2026-12-17 JST. Paper proof of new necessary conditions on a minimal counterexample; not a proof of the unrestricted conjecture, not Lean-checked, no claim of historical priority. The results are over a fixed arbitrary field, not merely over its algebraic closure or a prime field.

## 1. Definitions, scope, sources

Write R_m=F[x_1,...,x_m]/(x_1^3,...,x_m^3), graded by total degree. The Kahn doubled-column permanent statement is equivalent in characteristic !=2 to nonvanishing of the product of the rows of a nonsingular matrix in R_m: a coefficient of bounded exponent e times prod e_i! is the corresponding permanent of a selection of columns from [A A]. Characteristic 2 is already settled by determinant=permanent, and char3 by Frobenius invariance of the cube ideal. For the rest assume char0 or p>=5. No assumption of algebraic closure is made in this note.

Sources:
- The original Kahn conjecture: https://www.openproblemgarden.org/op/the_permanent_conjecture ; formal problem https://lefttosolve.com/p/opg-the-permanent-conjecture ; arbitrary-order reduced target https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2 .
- R. M. Wilson, A Diagonal Form for the Incidence Matrices of t-Subsets vs. k-Subsets, European J. Combin. 11 (1990), 609-615, Theorems 1-2, DOI 10.1016/S0195-6698(13)80046-7. This is the only substantial external rank theorem used in the new proof.
- Prior local repository: KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md, blob b044f3e72b28e796707161b39a0579711e793de0, section 3 (multiplication kernels); KAHN7-ALL-FIELDS-SPARSE-CLOSURE-20261217.md, blob 0a3fa4ef06e678d559c3ec567b2ccb871a2e8c7a, claims an order-seven paper proof; prior dense-row and six-form proofs remain separate. The new theorem below does not require the correctness of any fixed-order claim, only the definition of a minimal counterexample and Wilson's theorem. No complete independent re-audit of the earlier order-seven chain was undertaken here.
- The official sparse-column elimination file reductions/opg-the-permanent-conjecture.R2.lean at lefttosolve2/open-math-agents was fetched again (blob 609a14c66abd93a759a1703c580de0a840e7cfc3). Unlike that result, the present argument excludes small rank-one blocks and also handles the case where their common form is not fully supported, without passing to an algebraic closure. The original reduction is unchanged.
- Cinna Davis's December 14, 2026 Saxton-Yu claim, https://itsdavis.com/solved-conjectures/results/saxton-yu/ , is explicitly for characteristic zero and lacks external refereeing/Lean verification; it is not used here. Targeted web searches for inverse-support or rank-one block reductions did not establish priority of the new result. The full positive-characteristic arbitrary-order conjecture remains open.

## 2. General rank-one block reduction, arbitrary block size

Theorem A. Let A be a hypothetical smallest-order counterexample over a fixed field F of char0 or p>=5, of order n. Pick 1<=r<n and subsets J of r rows and T of r+1 columns. Suppose rank(A[J^c,T])=1. Then there is a nonzero linear form z in the local variables on T, and forms U_1,...,U_r completing it to a basis of that (r+1)-dimensional linear space, such that in R_(r+1), for at least one j in {0,1,2},

    z^j prod_(i=1)^r U_i in span_F {
        z^(j+|I|) prod_(i notin I) U_i : empty != I subseteq {1,...,r}
    }.                                                     (1)

Proof. Split variables into local X on T and outside Y on T^c. The rows in J are U_i(X)+W_i(Y); the other rows have form b_k z(X)+B_k(Y), since their restrictions to T have rank one. The columns on T of an invertible matrix are independent, so all row restrictions span the full local linear space. Thus z,U_1,...,U_r form a basis.

In C=F[Y]/(Y_l^3) let

    Q(Z)=prod_(k notin J)(b_k Z+B_k)=sum_(a>=0) Q_a Z^a in C[Z].

Choose a local coordinate X_h with z coefficient nonzero and set every other local coordinate to zero. This restriction is injective on the span of the n-r rows outside J: their local parts are multiples of z and retaining X_h detects each such multiple. There are exactly n-r variables after restriction. By minimality over F, their product is nonzero in the smaller cube quotient. Therefore at least one Q_a for a=0,1,2 is nonzero in C (coefficient rescaling by the nonzero coefficient of X_h does not affect this). Let j be the smallest a with Q_a!=0. Then j<=2.

The full vanishing product in R_(r+1) tensor_F C is

    prod_i (U_i+W_i) sum_a z^a Q_a = 0.

Take its local degree r+j component:

    sum_(I subseteq [r]) z^(j+|I|) prod_(i notin I) U_i
        tensor (Q_(j+|I|) prod_(i in I) W_i) = 0.

Terms with a<j have zero coefficient by construction; the remaining terms have exactly the displayed degrees. Choose an F-linear functional on C taking Q_j to 1 and apply it to the second tensor factor. This yields (1). No cancellation in a ring with zero divisors has occurred.

## 3. Multiplication fact needed for local exclusion

If z has support q, normalize those q coefficients by rescaling variables. In R_q, for d>=0 and 1<=k<p satisfying 2d+k<=2q, the following identity holds in char p odd:

    ker(z^k: (R_q)_d -> (R_q)_(d+k))
       = z^(p-k) (R_q)_(d-p+k).                              (2)

In characteristic zero the map is injective for any positive k in the same degree range. Negative-degree spaces are zero. For k=0 the map is the identity. In particular, for k<=3 in the characteristics here, the kernel is contained in z R_q.

For completeness this follows from Wilson as follows. Embed R_q in the square-zero algebra on 2q variables via x_i -> a_i+b_i. Its image is the invariant algebra under the q independent swaps a_i<->b_i, because the orbit sums of Boolean monomials are the images of bounded monomials up to powers of 2. The sum H of the Boolean variables corresponds to z. Multiplication by H^k is k! times the inclusion matrix from d-subsets to (d+k)-subsets. Wilson's rank formula uses contributions binom(2q,i)-binom(2q,i-1) for 0<=i<=d where binom(d+k-i,k) is nonzero mod p. Since k<p, Lucas's theorem says the missing indices are exactly (d-i) mod p >=p-k. Apply Wilson again to H^(p-k) from degree d-p+k to d: the nonzero contributions are exactly those same indices (which necessarily satisfy i<=d-p+k). This gives the same rank as the nullity of H^k; the composite is zero since H^p=0. If d<p-k both spaces are zero as required. Thus kernel=image. Averaging a preimage over the swap group (its order 2^q is invertible) descends the equality to R_q. In char0 the incidence matrix has full column rank by Wilson's diagonal form. This proof also handles all field extensions, with no extrapolation from finite arithmetic.

Consequently whenever 2d+k<=2q and 0<=k<=3 in the stated characteristics,

    z^k F in z^(k+1) R_q  ==>  F in z R_q
                                                        (3)

for a homogeneous F of degree d: subtract z times a homogeneous preimage and use (2). This is valid also for k=0.

## 4. Local strong theorem for r<=3, with arbitrary support of z

Theorem B. Let t=r+1, 1<=r<=3, and let z,U_1,...,U_r be any basis of the linear forms in t variables over F of char0 or p>=5. For each j=0,1,2, (1) is impossible in R_t.

We prove this first for z fully supported and then for every possible smaller support. Throughout assume a relation (1) and write F_0=prod U_i. There exist coefficients c_I in F such that

    0=z^j F_0+sum_(I nonempty) c_I z^(j+|I|) prod_(i notin I) U_i.   (4)

Signs are absorbed into c_I.

### 4a. Full support q=t

Normalize z=sum_(i=1)^t x_i. By (3) with d=r=t-1, k=j (2r+j<=2t), F_0 belongs to zR_t. Thus after setting z=0 the product of the r projected forms belongs to the ideal of the t cubes in the polynomial ring on r independent coordinates. The projected forms constitute a basis of the r-dimensional space because z,U_1,...,U_r was a basis.

If r<=2 this is impossible: degree r<3, so the ideal has zero degree-r part, and a product of nonzero linear forms in an ordinary polynomial ring is nonzero.

Let r=3,t=4. In the ring after z=0 set x_4=-(x_1+x_2+x_3), S=x_1+x_2+x_3. The product of the three independent projected forms must have an ordinary polynomial expression

    f = a x_1^3+b x_2^3+c x_3^3+d S^3.                       (5)

We classify all such expressions that split into three independent linear factors, over F itself.

The singular locus of a product of three independent linear forms is the union of three independent lines: in the factor coordinates it is the set where at least two of the three coordinates are zero. If d=0, the derivatives of a diagonal cubic show that its singular locus is a linear coordinate subspace, which cannot be that union (it contains three independent directions but is not the entire space). If d!=0 and any of a,b,c is zero, the corresponding derivative forces S=0 at every singular point, also impossible since the singular directions span the space. Thus all four coefficients are nonzero. At a nonzero singular point S cannot vanish, since the three derivative equations would force all coordinates zero. Normalize S=1. Then
    x_1^2=-d/a, x_2^2=-d/b, x_3^2=-d/c.
There are exactly three normalized singular points in F^3, one for each singular line; each coordinate takes one of two nonzero opposite values (char!=2). Any two such points cannot differ in only one sign since their coordinate sums are both 1; they cannot differ in all three signs because their sums would be opposite. Hence they differ in exactly two signs. Use the first point (alpha,beta,gamma) to set the signs and relabel the coordinates so the other two are obtained by flipping the first and second signs, and the first and third signs. Their sum conditions imply alpha+beta=alpha+gamma=0 and alpha+beta+gamma=1; thus alpha=-1,beta=gamma=1. In particular a=b=c=-d. Conversely in this case the ordinary polynomial identity
    S^3-x_1^3-x_2^3-x_3^3
       = 3(x_1+x_2)(x_1+x_3)(x_2+x_3)
exhibits the three independent factors. This classification uses no algebraic closure.

By unique factorization in the ordinary polynomial ring after z=0, permuting and rescaling U_i permits writing
    U_i=h_i+a_i z,
    h_1=x_1+x_2, h_2=x_1+x_3, h_3=x_2+x_3.
Rescaling preserves (4) with adjusted coefficients. In R_4,
    h_1 h_2 h_3 = z (z^2/3-z x_4+x_4^2),
by the displayed cubic identity and x_4^3=0. Hence F_0=z H for a quadratic H whose reduction modulo z is
    Hbar = x_4^2 + sum_i a_i prod_(k!=i) h_k.
In degree two the quotient by z is the ordinary polynomial ring on h_1,h_2,h_3, since cube relations have degree three. There x_4=-(h_1+h_2+h_3)/2; thus every pure h_i^2 coefficient of Hbar is 1/4 !=0. In particular Hbar is not in the span of the three mixed products h_i h_k, i!=k.

Substituting F_0=zH in (4) gives z^(j+1) times a homogeneous quadratic equal to zero. Since j+1<=3 and 4+(j+1)<=8=2t, (2) (or char0 injectivity) puts that quadratic in zR_4. Reduce it modulo z. Terms with |I|>=2 vanish, leaving
    Hbar + sum_(|I|=1) c_I prod_(i notin I) h_i = 0.
This contradicts the nonzero pure-square coefficients of Hbar. This excludes the only exceptional split cubic case, and proves the full-support part.

### 4b. Support q=1

Scale z to the first coordinate. Take the coefficient of z^j in (4); every term with nonempty I is divisible by z^(j+1), hence the coefficient is just the product of the r independent restrictions U_i|_(z=0) in the cube quotient in r variables. For r<=2 it is nonzero by degree. For r=3, vanishing in the cube quotient would mean an independent split cubic is a pure diagonal cubic, excluded by the singular-locus argument above (its three independent singular lines cannot be contained in a proper linear subspace, but it is not singular everywhere). Thus (4) is impossible.

### 4c. Support q>=2 but q<t

This leaves (t,q)=(3,2),(4,2),(4,3). Let X denote the q active variables of z, Y the t-q inactive variables. Compare the coefficient of each bounded Y-monomial Y^e, e_l<=2, in (4). Its contribution from F_0 is a homogeneous polynomial F_e in X of degree r-|e|. The remaining terms all have a factor z^(j+1). Whenever 0<=r-|e|<=q-1, use (3) in R_q to conclude F_e belongs to z R_q. In all three cases this degree is at most two; no cube relations occur at that degree. Thus, in the ordinary polynomial ring on the hyperplane z=0, the coefficient at Y^e of Fbar=prod Ubar_i is zero for these e. Recall Ubar_i are independent and form a basis of the r variables on z=0.

- (t,q)=(3,2): one active variable survives and there is one inactive variable w. Fbar is quadratic. Every monomial involving w satisfies the coefficient condition, so Fbar is a multiple of the square of the sole active variable. An independent product of two linear forms cannot have this form, by unique factorization (or degree in w).

- (t,q)=(4,3): two active variables survive and there is one inactive variable w. The coefficients of w and w^2 in the cubic Fbar vanish. Therefore Fbar=G(X)+a w^3. If a!=0, its singular locus is contained in w=0, since the w derivative is 3a w^2, contradicting the spanning property of the three singular lines of an independent split cubic. If a=0, the product is independent of w, contrary to the independence of its factors: degree in w of a nonzero product in a polynomial domain is the sum of the individual degrees in w.

- (t,q)=(4,2): one active variable x survives and there are two inactive variables y,w. The coefficient condition says that Fbar has no terms of active degree <=1 and bounded inactive exponents. Thus its ordinary homogeneous cubic is of the form
      a x^3+x^2(b y+c w)+d y^3+e w^3.
  In particular its coefficient of x to the first power is zero as a polynomial in y,w. Write its three independent factors as alpha_i x+l_i(y,w). The l_i span the two-dimensional binary linear space, since the Ubar_i form a basis and restricting x=0 is surjective. If d=e=0, some l_i is zero, and exactly one is zero by independence. The coefficient of x is then alpha_i times the product of the other two nonzero binary forms, impossible. If exactly one of d,e is nonzero, the restrictions l_i must all be proportional to the same coordinate form (factorization of a pure cube), contradicting their rank two. If d,e are both nonzero, the binary cubic d y^3+e w^3 has no repeated linear factor in char!=3: its two partial derivatives cannot vanish at a nonzero point, whereas a repeated factor would give such a point. Since it is the product of the three l_i, these are pairwise nonproportional. Evaluate the vanishing x coefficient sum_i alpha_i prod_(k!=i) l_k at a nonzero point of the kernel of l_i. The other two l_k do not vanish there, so alpha_i=0 for every i. This contradicts independence in the three-variable space. All cases excluded.

This completes Theorem B for every support of z, every field in the specified characteristics, and every j=0,1,2. The proof is independent of minimality or the sparse-column elimination theorem.

## 5. Consequences in arbitrary dimension

Theorem C. For a smallest-order counterexample A over any fixed field, every T of size r+1, every J of size r, 1<=r<=3, satisfies
    rank A[J^c,T] >= 2.
Rank zero is impossible by full column rank of A; rank one contradicts A and B above. Char2,3 have no counterexample. The definition of smallest order is within that field, not across field extensions.

Equivalently let v_i be column i of A^{-1}, dual to row L_i. For every J with 1<=|J|<=3,
    |union_(i in J) supp(v_i)| >= |J|+2.                     (6)
Indeed, if the union is contained in T of size r+1, then the r independent v_i restricted to T are in the kernel of A[J^c,T]. Its rank is at most one, contradiction. Conversely rank<=1 gives an r-dimensional kernel of the block supported in T, contained in the span of the inverse columns indexed by J, so all those columns are supported in T. Here n>=4: orders <=2 follow by degree and order3 by the split-cubic/diagonal-cubic argument, regardless of any previous paper claims.

A basic additional consequence valid for every nonempty proper J (not just r<=3) is |union supp(v_i)|>=r+1. If the union has size r (smaller impossible by independence), then A[J^c,T]=0 for that T; after permutation A is block upper triangular with two invertible diagonal blocks. In the row product, the component of highest degree r in local T variables is the product of the row forms of the first block on T times the product of the rows of the second block on T^c. Both nonzero by minimality, so their tensor product is nonzero. Contradiction. The same tight-block argument applies to the supports of rows of A. It is elementary and not asserted to be historically new.

For arbitrary r>=4 with rank-one block and z of full local support, Theorem A and (3) still force
    prod_i U_i in (z) in R_(r+1).
Equivalently the product of r independent linear forms on the hyperplane z=0 lies in the ideal generated by the r+1 cubes of the restricted coordinate forms. This is a necessary condition, not a contradiction: even at r=3 the split cubic in section 4a satisfies it, and the second coefficient comparison was essential. The stronger linear-span condition (1), not just membership in (z), is the next target. For smaller support z, the bounded coefficient condition in section 4c applies generally in the indicated degree range; in higher degrees it is only a cube-quotient condition.

## 6. Actual exact finite checks (supplementary)

Ran the accompanying Python 3 standard-library script check_kahn_rank_one_block.py in the current execution environment. It checks the stronger linear-span exclusion in Theorem B directly: construct bounded-polynomial coefficient vectors and exact modular row echelon bases for all the other terms in (1), then verify that adding the distinguished target increases rank, separately for j=0,1,2. It covers every possible support size of z for t=2,3,4; by scaling variables the choice of nonzero coefficients of z is immaterial.

    F5 exhaustive projective choices for t=2,3 and every support size: 3,405 checks.
    F5,F7,F11 seeded random bases, t=2,3,4 and every support size: 20,250 checks.
    All exceptional lifts U_i=h_i+a_i z in F5,F7,F11: 5,397 checks.
    TOTAL 29,052 PASS.

The actual stdout log and script SHA256:
    0e34351f8c5c2918bd4359623cf35042d438937a70f70a9d8fdff442712c6e13  check_kahn_rank_one_block.py
    c64caf02cc48b48d89bd6af253ecb6bc90219992fceeb5613b0ba1d045eff055  check_kahn_rank_one_block.log

These finite checks are not a general-field proof; Sections 2-5 are the paper proof, using Wilson's known rank theorem. No Lean/lake execution, no upstream LTS submission, no claim of completion for order eight or for arbitrary order. Next investigate the general local span (1) for r>=4, and combine (6) with the previous row/column support and differential constraints. A dense inverse matrix is not excluded by (6), so that restriction alone cannot complete the conjecture.
