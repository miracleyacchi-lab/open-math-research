# Kahn: mixed square-cube four-form theorem over every field; closure of the four-row rank-one obstruction
2026-12-17 JST. Paper proof of a stronger order-four statement and an arbitrary-order structural consequence. Not an arbitrary-order proof of Kahn, not Lean-checked, and no claim of historical priority.

## 1. Statement and dependencies

Theorem A. For every field F, four independent homogeneous linear forms L_1,...,L_4 in F[x,y,z,w] satisfy

    prod_i L_i notin (x^2,y^3,z^3,w^3).

Thus for any invertible 4-by-4 matrix over F, doubling only three of its columns (leaving the fourth, arbitrarily specified, single) already gives a 4-by-7 matrix with a nonzero maximal permanent. In odd characteristic, bounded monomial coefficients multiplied by the product of exponent factorials give the corresponding permanent. In characteristic 2 the ordinary squarefree coefficient is the determinant.

This note addresses exactly the unresolved q=2, j=1,2 branch in KAHN-RANK-ONE-FOUR-ROW-HASSE-20261217.md (blob 2b948f09e7ed70ab72387ed01e5117d345e90485, sections 3 and 6). It also uses the rank-one reduction and earlier r<=3 local obstruction in KAHN-INVERSE-RANK-ONE-BLOCK-20261217.md (blob c8f5f72486cb928c2f154dd108009e22f434b5be). The proof of Theorem A itself is self-contained; no fixed-order Kahn paper claim, Wilson rank theorem, or characteristic-zero solution is required for it. We do not recertify the entire prior seven-form proof chain.

Original conjecture: M. DeVos, Matrix Choosability, JCTA 90 (2000), 197–209, Conjecture 3.3, DOI 10.1006/jcta.1999.3026, https://www.openproblemgarden.org/op/the_permanent_conjecture . Official arbitrary-order target https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2 . Related: Yang Yu, The Permanent Rank of a Matrix, JCTA 85 (1999), 237–242, DOI 10.1006/jcta.1998.2904; R. M. Wilson, A Diagonal Form for the Incidence Matrices of t-Subsets vs. k-Subsets, European J. Combin. 11 (1990), 609–615, for the earlier local exclusions. The December 14, 2026 characteristic-zero Saxton–Yu proof claim https://itsdavis.com/solved-conjectures/results/saxton-yu/ would imply the mixed statement in characteristic zero by support expansion, but is not used here and does not address positive characteristic. Targeted literature searches do not establish historical novelty.

## 2. Characteristics 2 and 3

In char2 the coefficient of xyzw is the permanent of the independent row matrix, equal to its nonzero determinant. It is not in the mixed ideal.

In char3 the ideal I_3=(x^3,y^3,z^3,w^3) is invariant under every invertible linear change of coordinates by Frobenius. If P=prod L_i belonged to (x^2)+I_3, then xP would be zero in the cube quotient. But in coordinates L_i, x is a nonzero linear combination of the L_i; hence xP is the same nonzero linear combination of distinct bounded monomials L_i^2 prod_(k!=i) L_k. Contradiction. This argument actually proves the one-square mixed statement in characteristic 3 in every order. The char2 determinant argument also holds in every order.

Henceforth char F is different from 2,3 (zero or prime >=5).

## 3. Reduction to the unique circuit of the restrictions

Write L_i=alpha_i x+m_i, with m_i linear in the three variables Y=(y,z,w). Let
    P_0=prod_i m_i,
    P_1=sum_i alpha_i prod_(k!=i) m_k.
The assumed mixed-ideal membership implies both P_0 and P_1 belong to I=(y^3,z^3,w^3), by taking the coefficients of x^0,x^1 in the ordinary polynomial ring. In particular P_1 is a pure diagonal cubic.

The m_i span the full three-dimensional linear space: they are the images of a basis under the surjective restriction x=0. There is a unique relation up to scale lambda=(lambda_i)!=0, sum_i lambda_i m_i=0, and sum_i lambda_i alpha_i!=0 by independence of the L_i. Let k=|supp lambda|, with 1<=k<=4. In each of the following cases a contradiction follows.

Useful fact: a product of three independent linear forms in three variables is never a pure diagonal cubic in char!=3. Indeed its gradient vanishes at the three independent dual basis directions (in the factor coordinates only one coordinate is nonzero). For a pure diagonal cubic sum d_i Y_i^3 the vanishing of the gradient at all three spanning directions forces every d_i=0: if d_i!=0, all those directions have i-th coordinate zero. This contradicts a nonzero product. This proof also works for any extension field.

## 4. Circuits of sizes one, two, three

### k=1: a zero restriction
Exactly one m_i is zero, say m_4; the other three are independent and alpha_4!=0. Then P_1=alpha_4 m_1m_2m_3 is not a pure diagonal cubic by the fact above.

### k=2: proportional restrictions
After rescaling, write m_1=m_2=M, m_3=U, m_4=V, with M,U,V independent. We show M^2 U V is nonzero in R=F[y,z,w]/I.

If M has full support three, scale its variables so M=y+z+w. Multiplication by M^2 on degree two of R is injective in char!=2,3. Here is a direct proof without an external rank theorem. Write a quadratic Q with coefficients a_i at Y_i^2 and b_ij at Y_iY_j. In M^2 Q the coefficients at Y_i^2 Y_j^2 are a_i+a_j+2b_ij; the coefficients at Y_i^2 Y_j Y_k (distinct i,j,k) are 2a_i+2b_ij+2b_ik+b_jk. If these all vanish, substitute b_ij=-(a_i+a_j)/2 into the latter, giving -(3/2)(a_j+a_k)=0. All pair sums of a vanish, hence all a and b vanish. Since UV is a nonzero ordinary quadratic, M^2UV!=0.

If M has support two, normalize M=y+z. The coefficient of w^2 in M^2UV is the product of the two w coefficients times M^2 in F[y,z]/(y^3,z^3), with M^2 nonzero. If both coefficients are nonzero, this is already a contradiction. At least one is nonzero by independence; assume exactly one is nonzero, say the coefficient of w in U. The coefficient of w in M^2UV is then that coefficient times M^2V, with V a nonzero linear form on y,z. Multiplication by M^2 from degree one to degree three in F[y,z]/(y^3,z^3) has matrix [[2,1],[1,2]], of determinant 3, so is injective. Contradiction.

If M has support one, scale it to y. The coefficient of y^2 in M^2UV is U|_(y=0) V|_(y=0), nonzero as an ordinary quadratic (the restrictions are independent). It survives in the remaining cube quotient. Contradiction.

### k=3: three binary forms and a fourth independent direction
Relabel so m_1,m_2,m_3 span a two-dimensional space and are pairwise nonproportional, and m_4 is independent of them. Choose a vector v in the three-variable space with m_i(v)=0 for i<=3 and m_4(v)=1. P_1 is at most linear in m_4 when expressed in these linear coordinates, so D_v^2 P_1=0. Since P_1=sum_j d_j Y_j^3 is diagonal, this equation says 6 d_j v_j^2=0 for every j; hence d_j v_j=0 and D_v P_1=0. The latter is exactly
    sum_(i=1)^3 alpha_i prod_(k<=3,k!=i) m_k=0.
These three binary quadratics are linearly independent: for each i, evaluate at a nonzero vector in the kernel of m_i in the two-dimensional factor-coordinate space; the other two factors are nonzero, isolating alpha_i. Consequently alpha_1=alpha_2=alpha_3=0, contradicting sum lambda_i alpha_i!=0 since lambda_4=0.

## 5. Circuit size four: every triple is independent

### 5a. Some restriction has full support
Relabel and rescale the three variables to make m_4=y+z+w=H. Put G=m_1m_2m_3. Since HG=P_0 belongs to I, the class of G is in the degree-three multiplication kernel of H in R.

This kernel is exactly the span of
    V=(y-z)(y-w)(z-w)
     =y^2z-y^2w-yz^2+z^2w+yw^2-zw^2.
For direct verification, write the seven bounded cubic coefficients, in the displayed monomial order without signs followed by yzw, as A,B,C,D,E,F,G0. Multiplication by H gives the six equations
    A+C=B+E=D+F=A+B+G0=C+D+G0=E+F+G0=0.
Their solution is G0=0 (since 3G0=0) and (A,B,C,D,E,F)=A(1,-1,-1,1,1,-1). Hence as an ordinary polynomial
    G=a V + sum_i d_i Y_i^3.
Here a!=0: otherwise G is a pure diagonal cubic, contrary to the independence of m_1,m_2,m_3 and the fact in section 3.

Choose v with m_i(v)=alpha_i for i=1,2,3 (their coefficient matrix is invertible). Then
    P_1=D_v P_0+cG,   c=alpha_4-m_4(v)!=0.
If c were zero, the vector alpha would lie in the column span of the restriction matrix and the four original forms would be dependent.

Use the exact ordinary polynomial identity
    H V = y^3(z-w)+z^3(w-y)+w^3(y-z).
For i!=j, denote by s_ij the coefficient (+1 or -1) of Y_i^2 Y_j in V, which is also the coefficient of Y_i^3Y_j in HV. For each fixed i the two values s_ij are opposite. The coefficient of Y_i^3 Y_j in P_0=HG is thus d_i+a s_ij. The coefficient of Y_i^2 Y_j in the derivative equation for P_1 is
    0=3 v_i(d_i+a s_ij)+c a s_ij.
It is zero because P_1 is diagonal. Subtracting these equations for the two j gives 2a(3v_i+c)=0. Thus v_i=-c/3!=0 for all i, and adding gives 6v_i d_i=0, so all d_i=0. We obtain G=aV. By unique factorization in the polynomial ring, its three linear factors m_1,m_2,m_3 are proportional, after a permutation, to the three pairwise differences of y,z,w. These lie in a two-dimensional linear space, contrary to independence. No algebraic closure was required.

### 5b. No restriction has full support
The support of every nonzero m_i has size one or two. Since every triple is independent, no three supports are contained in two coordinate variables and no two singleton supports coincide. Up to permutation of rows and variables, there are precisely the following five admissible support patterns. Write yz for a form with exactly y,z in its support (not their product), etc.

| Four supports | Bounded monomial with a unique endpoint selection |
|---|---|
| y, z, yw, zw | y^2 z^2 |
| y, yz, yw, zw | y^2 w^2 |
| y, yz, zw, zw | y^2 w^2 |
| yz, yz, yw, yw | z^2 w^2 |
| yz, yz, yw, zw | z^2 w^2 |

Completeness: three singleton supports would make any fourth support violate the triple condition. With two distinct singletons, each remaining support must meet the third coordinate, and they must be the two distinct edges to it, giving the first pattern. With one singleton, the edges incident to it occur at most once and the opposite edge at most twice; three remaining edges give the second or third pattern. With no singletons the three edge multiplicities are at most two and sum four, giving (2,2,0) or (2,1,1). This gives the fourth and fifth patterns. In each row of the table the specified monomial is obtained by exactly one choice of a coordinate from each support, so its coefficient is a product of nonzero coefficients and is nonzero in every field. Its exponents are <=2, contradicting P_0 in I.

This closes k=4 and Theorem A for every field.

## 6. General local reduction for a two-coordinate common form, and the order-four block consequence

For arbitrary r>=1 consider r+1 local variables with z a linear form supported on exactly two coordinates and U_1,...,U_r completing it to a basis. Normalize z=a+b, with the other r-1 coordinates denoted Y. The local obstruction of the previous rank-one block theorem is
    z^j F=0 in R_(r+1),    j in {0,1,2},
    F=prod_i U_i + sum_(I nonempty) c_I z^|I| prod_(i notin I) U_i
an ordinary homogeneous degree-r polynomial.

For each bounded monomial Y^e with |e|=r or r-1, its coefficient in F is homogeneous of degree 0 or 1 in a,b. Multiplication by z^j is injective in those degrees in F[a,b]/(a^3,b^3): for j=0 trivial, for j=1 the degree-one images a^2+ab and ab+b^2 are independent, for j=2 the degree-one matrix is [[2,1],[1,2]] with determinant 3, and all degree-zero images are nonzero. Therefore those coefficient polynomials vanish in the ordinary ring (degrees <=1). Setting z=0, i.e. b=-a, gives
    prod_i Ubar_i in (a^2,Y_1^3,...,Y_(r-1)^3)
in the ordinary polynomial ring of r variables. Indeed every monomial not in that ideal has a-degree 0 or 1 and bounded Y-exponents, and its coefficient vanishes by the preceding comparison. The Ubar_i form a basis on z=0. This is a general implication for every r, not a proof of the mixed statement for arbitrary r.

For r=4, Theorem A contradicts this membership, so it closes q=2, j=1,2, and also j=0. Together with the already established q=1,3,4,5 local exclusions in KAHN-RANK-ONE-FOUR-ROW-HASSE-20261217.md, the local r=4 span obstruction is now excluded for every support size and every j=0,1,2, in char0 or p>=5.

In a smallest-order counterexample over a fixed field, select any 4 rows J and 5 columns T. Rank zero of A[J^c,T] is impossible by full column rank. Rank one, by the preceding rank-one reduction, forces the local span relation just excluded. To recall the reduction, the restricted outside rows have local parts b_k z; the four inside restrictions U_i together with z form a basis. Write the outside product as sum_a Q_a z^a over the outside cube quotient. Restricting the local variables to one active coordinate leaves the outside rows independent, so by minimality some Q_a!=0 for a<=2. Taking the smallest such j and the local degree 4+j component, followed by an F-linear functional sending Q_j to 1, yields the local relation. It uses no cancellation in a ring with zero divisors.

Hence for every such J,T,
    rank A[J^c,T] >= 2.
Equivalently the union of the supports of any four selected columns of A^(-1) has size at least six: if that union were in T of size five, the four independent inverse columns restricted to T would lie in the kernel of A[J^c,T], forcing rank<=1. The prior r<=3 theorem gives the corresponding result for every 1<=r<=4, namely union size >=r+2, with no extra assumption on original column supports. These consequences use the previous local proofs; they do not assert that all arbitrary-order counterexamples have been excluded. Orders <=4 are already covered by Theorem A and the analogous smaller-order statements.

## 7. Actual exact finite regressions and remaining work

Executed check_kahn_mixed_four.py locally, Python 3 standard library. For the nonzero restrictions in F_p^3, normalize each projective row and enumerate every multiset of four row restrictions. If the quartic vanishes in the cube quotient and the restriction matrix has rank three, compute the relation lambda by signed 3-by-3 determinants. Compute the matrix B whose columns are the bounded coefficients of the complementary cubic products. Check rank([B;lambda])=rank(B), exactly equivalent to B alpha=0 implying lambda.alpha=0. This proves the finite cases without sampling alpha; the field-general proof above is independent. Also exhaustively checked the five no-dense support types.

Actual stdout:
    no-dense support patterns 18 labeled 5 up to permutation PASS
    F 5 projective restrictions 31 multisets 46376 vanishing rank-three quartics by circuit size {3: 16} PASS
    F 7 projective restrictions 57 multisets 487635 vanishing rank-three quartics by circuit size {3: 366} PASS

Script SHA256: 84d254c3ff370f99a9f3db3fc6282d708970b437c051e3fc435f1ddd4a720f43
Log SHA256: 6fb21f111eee804be0e40b82c7cf1d3442cfc0f12717d48d32635a1ef1d342e6

The full arbitrary-order Kahn conjecture remains open in this research. The general mixed statement in positive characteristic >=5 for r>=5 is not proved by this note. A useful next question is whether one can establish the mixed statement for arbitrary r, or the local span exclusion for r>=5 and all supports, without assuming the conjecture itself. The previous four-row local proof and the paper claims through order seven have not been formally verified or independently recertified in full. No Lean execution or upstream LTS submission is claimed. Historical novelty has not been certified.
