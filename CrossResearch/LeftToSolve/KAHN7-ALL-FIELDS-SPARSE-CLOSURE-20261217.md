# Kahn permanent conjecture: seven independent forms over every field (sparse-support closure)
2026-12-17 JST. Paper proof using the previous lower-order and dense-row paper results; no Lean verification, no claim of historical priority, no arbitrary-order proof. This note closes the remaining no-dense-row order-seven cases. The new near-dense and regular-support arguments are field-general algebraic arguments, not extrapolations from finite-field enumeration.

## 1. Statement, notation, dependencies

Let F be a field, S_m=F[x_1,...,x_m], I_r=(x_1^r,...,x_m^r), R_m=S_m/I_3, and B_m=S_m/I_2. For any seven independent homogeneous linear forms in m>=7 variables their product is nonzero in R_m. Consequently the Kahn doubled-column permanent conjecture holds through matrix order seven over every field, subject to the validity of the previous lower-order paper proof and dense-row paper proof cited below. The new result in this note is the complete remaining sparse-support argument.

- KAHN6-ALL-FIELDS-20261217.md, blob 2f5864fee45a75c3c05cdf12cdad45efbc2adcf4: six-form theorem over every field.
- KAHN7-DENSE-CHAR5-DIFFERENTIAL-20261217.md, blob 4eb3aeef6dcb79a2d8e8b30a01ed3e243c38085b: order-seven dense-row theorem in every characteristic using the preceding six-form theorem, including the char5 branch. Its differential observation (ordinary derivatives send I_3 into I_2) is reused.
- KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md, blob b044f3e72b28e796707161b39a0579711e793de0: power-kernel identity and odd-prime pair theorem. We use only p=5 for the pair theorem, in its basis-independent version: if independent L,U have union support at least five and L^4 U^4=0 in R, then some nonzero member of their span has support at most one.
- KAHN7-DENSE-CHAR7-20261217.md, blob 74c9a771b0aa42efc0328c9c79d6d1fe93019dfa: sparse-row elimination and the previous char7 dense-row proof.
- Official Lean-checked parent reduction: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-the-permanent-conjecture.R2.lean, previously inspected blob 609a14c66abd93a759a1703c580de0a840e7cfc3 (eliminate_sparse_column). Exact current target https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2, rechecked today, is still arbitrary finite row/column sets and arbitrary algebraically closed field with nonzero column supports >=4. Order seven is only a partial result.
- R. M. Wilson, A Diagonal Form for the Incidence Matrices of t-Subsets vs. k-Subsets, European J. Combin. 11 (1990), 609–615, Theorems 1–2, https://www.sciencedirect.com/science/article/pii/S0195669813800467/pdf#page=1. The rank of t-to-v subset inclusion on N elements, for t<=min(v,N-v), is the sum of binom(N,i)-binom(N,i-1) over i<=t such that binom(v-i,t-i) is nonzero in the field. This supplies all multiplication facts below via the pair-swap invariant Boolean embedding from the preceding note. No use of the claimed characteristic-zero proof on https://itsdavis.com/solved-conjectures/results/saxton-yu/ is needed.

Char2 is already settled for the original permanent via determinant, and the cube-algebra statement in char2 follows by invariance of I_2 and I_2 containing I_3. Char3 follows directly from invariance of I_3. For the remainder assume char0 or p>=5. All calculations commute with scalar extension to an algebraic closure. From a hypothetical vanishing product choose seven columns giving an invertible minor (set other variables to zero); we can thus work with seven variables and a square invertible matrix over an algebraically closed field. The previous six-form theorem and official sparse-column eliminator rule out columns of support 1,2,3; no column has support 0 in a square invertible matrix. Sparse-row elimination in the previous note rules out rows of support 1,2. For completeness: if the row is x, take the coefficient of x in the vanishing product; the other six restricted forms are independent. If the row is x+y, the complementary product has local degrees 0,1 zero and local degree 2 proportional to x^2-xy+y^2, since it is annihilated by x+y. Specializing y=t x at either distinct root of t^2-t+1 kills this product. The two kernel directions y-tx must lie in the span of the other six forms by the smaller-order theorem. They span the deleted row, contradicting independence. Thus assume row supports >=3, column supports >=4, and no fully supported row by the previous dense-row theorem.

Multiplication facts: for L of support s, multiplication by L in R on degree d<s is injective if char0 or p>d+1. In char5 for d<s and d=4 or 5 its kernel is L^4 R_(d-4). Multiplication by L^2 on degree2 is injective if s>=3 in char5. These follow from the preceding power-kernel theorem (with 2d+k<=2s); in characteristic zero the same range is injective. For a support-three L scaled to x+y+z, its multiplication kernel in degree3 is exactly the span of the alternating cubic
    V=x^2 y-x^2 z-x y^2+y^2 z+x z^2-y z^2.
Indeed on local degree3, write coefficients of (x^2y,x^2z,xy^2,y^2z,xz^2,yz^2,xyz) as (a,b,c,d,e,f,g). The six equations from multiplication are a+c=b+e=d+f=a+b+g=c+d+g=e+f+g=0, giving g=0 and (a,b,c,d,e,f) proportional to (1,-1,-1,1,1,-1). Outside-variable components have lower inside degree and are injective. V is, up to sign, the product of the three pairwise differences, and is invariant under simultaneous translation of x,y,z.

## 2. A general coefficient/rank obstruction, valid in arbitrary order

Suppose P=LQ is a vanishing product of n independent linear forms in n variables in R_n. Choose t variables omitted by L and an exponent tuple e in {0,1,2}^t. Let d=n-1-sum e. The coefficient F_e of these exponents in Q is annihilated by L in the cube quotient on the remaining variables. If d<s=supp(L) and char0 or p>d+1, then F_e belongs to the ordinary cube ideal there. In particular for d<=2 it is zero as an ordinary polynomial. Write the other n-1 rows in the form X_i(x)+sum_j a_ij y_j, where the y's are the t omitted variables. Then F_e=f_e(X_1(x),...,X_(n-1)(x)), where f_e is the coefficient of y^e in prod_i (X_i+sum_j a_ij y_j), considered as a polynomial in independent symbols X_i. In degree2 it is a homogeneous multiaffine quadratic form. The image W of x -> (X_i(x)) has dimension >=n-1-t by row independence and removal of t columns. Thus if d=2, f_e vanishes identically on W and
    rank(f_e) <= 2t
in characteristic !=2, since a totally isotropic subspace of codimension <=t forces this rank bound. This criterion is not restricted to dimension seven.

## 3. Near-dense row setup (support 5 or 6 in order seven)

Let L have support 5 or 6 and miss variable y. Among the other six rows exactly r of them use y, with 4<=r<=6. Rescale them to y+M_i, i=1..r. Let U_1,...,U_(6-r) be the remaining rows, missing y. In six variables other than y, the coefficient F of y^2 in Q is
    F = (prod U_i) e_(r-2)(M_1,...,M_r),
where e_d denotes the elementary symmetric polynomial of degree d. It is homogeneous of degree4, annihilated by L in R_6. Thus in R_6,
    F=0                       in char0 or p>=7,
    F=c L^4                   in char5.
We always mean congruences in the stated quotient, not identities in the ordinary polynomial ring.

### 3a. In char5 and support(L)=6 the scalar c is zero

Write Q_j for the ordinary coefficient of y^j in Q. Then Q_1=L^4 N (N linear), Q_2=cL^4 in R_6 by the multiplication-kernel theorem. Let v be the dual vector to L relative to the original row basis: L(v)=1 and every other row vanishes at v. Then D_v Q=0 in the ordinary ring. Ordinary derivatives send I_3 into I_2, so these congruences can be differentiated modulo I_2; in particular the coefficient of y in D_v Q gives
    L^3[-N + L(D_(v_without_y)N+2 v_y c)]=0 in B_6.
Here 4=-1 mod5, and L(v_without_y)=1. Multiplication L^3:B_1->B_4 in six variables has full column rank by Wilson (binomial diagonal entries 4 and 1 mod5). Hence N=tL; substituting gives 2 v_y c=0. If v_y!=0 then c=0. If v_y=0, D_(v_without_y) Q_2=0 as an ordinary polynomial, and differentiating Q_2=cL^4 modulo I_2 gives 4cL^3=0 in B_6, so c=0 as L^3 has a nonzero squarefree coefficient. This proves the assertion without a restriction-rank hypothesis.

## 4. Column support r=4: both c=0 and c!=0 excluded

There are two other missing-y rows U,V. Put q=e_2(M_1,...,M_4). The restriction map M has rank >=3. The quadratic e_2 in four variables has nondegenerate associated bilinear form (matrix J-I up to a nonzero scalar, determinant -3). Its restriction to a subspace of dimension at least three has rank at least two. Thus q has rank >=2, and its gradient span is contained in span(M_i).

If c=0 and either U or V has support >=4, injectivity on degree3 gives that the other linear form times q is a pure diagonal cubic. No nonzero pure diagonal cubic can be divisible by a linear form of support >=3: eliminate one variable of the factor, and the mixed x_a^2 x_b coefficient for two distinct remaining support coordinates forces the corresponding diagonal cube coefficient to be zero; the other coefficients are then all zero. This contradicts q!=0.

If c=0 and both U,V have support3, scale U to x+y'+z on its three-variable set T (the temporary variable y' is not the missing column y). The degree-three kernel fact gives the ordinary polynomial identity
    V q = sum_j d_j x_j^3 + a V_alt(T)
with V_alt the alternating cubic on T. We show V is supported in T. If V includes an outside variable w, eliminate w by V=0. If d_w=0 the entire right side is independent of w, so vanishes identically if divisible by V, impossible. Otherwise the cube of the remaining part of V creates mixed terms. Since V has support3, its remaining support consists of two coordinates. If either is outside T, a mixed term involving that coordinate cannot be canceled; if both lie in T, the alternating cubic has mixed terms involving the third T coordinate, so cannot cancel unless a=0, which again leaves a nonzero mixed term. Hence V is supported in T. Eliminating a variable in T also forces all d_j outside T to vanish. As V!=0, ordinary polynomial degree in each outside variable is additive, so q depends only on T. Rank M cannot be four, since then q would have rank4 in three coordinates. Thus rank M=3. The span of the four independent incident rows y+M_i then contains y (the unique relation among the M_i must have nonzero coefficient sum), and contains every M_i. The span of U,V is two-dimensional on T, while the gradient span of q is at least two-dimensional on T and lies in span(M_i). Their intersection is nonzero, contradicting independence of the original rows.

If c!=0, characteristic is five. The relation UVq=cL^4 in R_6 implies L^4U^4=L^4V^4=0 by Frobenius, since every linear form has fifth power zero. Apply the prior p=5 pair criterion, noting L has at least five active coordinates. Thus U=aL+b x_j and V=a'L+b' x_k with a,b,a',b' all nonzero (independence and support>=3), j,k distinct, neither equal to the missing coordinate y. The coordinate directions x_j,x_k lie in span(L,U,V), and their span has zero intersection with the span of L and the four incident rows. Restrict x_j=x_k=0. The five retained rows are still independent; L' has support >=3, and the restricted incident M'_i have rank >=3. The equality becomes
    aa' (L')^2 e_2(M')=c(L')^4 in the cube quotient.
Multiplication by (L')^2 on degree2 is injective, so the ordinary quadratic e_2(M')=(c/(aa'))(L')^2 has rank1, contradicting rank >=2. This finishes r=4.

## 5. Column support r=5: an elementary cubic lemma and closure

Here F=U f(M), with f=e_3 on five independent symbols X_1,...,X_5. M has rank 4 or 5. We first record facts about f, valid in char0 or p>=5. Define the inessential direction space of a homogeneous polynomial g as K(g)={w:D_w g=0 identically}. Its singular locus Sing(g) is the zero set of all first partial derivatives. Under pullback by a surjective linear map, both sets pull back to the corresponding sets for g. For f itself, K(f)=0: D_w f has coefficients s-w_i-w_j on X_i X_j (i<j), where s=sum w_i. All zero imply w_i equal and then 3w_i=0. Every coordinate vector is singular for f.

Let W be a hyperplane in F^5. If K(f|W) is nonzero then Sing(f|W) is not equal to K(f|W). To prove this, take 0!=w in K(f|W) (so w in W) and write b_i=s/2-w_i. The symmetric matrix of D_w f, up to nonzero scalar, has zero diagonal and off-diagonal b_i+b_j. It is nonzero and has rank <=2 since the quadratic vanishes identically on W. Choose a nonzero entry h in positions i,j. The Schur complement of the principal block [[0,h],[h,0]] forces all entries to be (H_ki H_jl+H_kj H_il)/h. Zero diagonal implies H_ki H_kj=0. Hence nonisolated vertices split into two nonempty classes with all cross-entries nonzero and within-class entries zero. There cannot be an isolated vertex k: b_l=-b_k for all l!=k, which either makes the other four a nonzero triangle (impossible) or makes H zero. One class has >=3 elements, so its b_i are all zero by pairwise sums and char!=2. The other class therefore has either one nonzero b_j=t or two nonzero b_j=t,b_k=-t.

In the singleton case w_j=-2t/3 and w_i=t/3 otherwise. D_w f=t X_j sum_(i!=j) X_i; neither factor hyperplane contains w, contradiction. In the two-index case w_j=-t,w_k=t, the other entries zero, and D_w f=t(X_j-X_k)sum_(i!=j,k)X_i. The only possible W containing w on which it vanishes is sum_(i!=j,k) X_i=0. Then e_j lies in W and is singular for f|W but is not in its inessential space: D_(e_j) f at two of the other three coordinates 1,-1 and all remaining zero is -1. This proves the assertion.

### 5a. Excluding c=0

If U has support >=4, injectivity on degree3 gives f(M) a sum of pure cubes. The singular and inessential sets of such a cubic coincide (char!=3), and the inessential space is a coordinate subspace. If rank M=5, singular directions of f(M) span all six input variables (the preimages of the five coordinate axes span), but its inessential space is only ker M, impossible. If rank M=4, by the preceding hyperplane fact K(f|W)=0. Hence K(f(M))=ker M, a two-dimensional coordinate subspace. Some input coordinate axis is in ker M, which means the corresponding column has zeros in all five incident rows. Only L and U can be nonzero there, violating column support >=4.

If U has support3, scale its three coordinates T as before. The degree-three multiplication kernel gives
    f(M)=sum_j d_j x_j^3 + a V_alt(T)
as an ordinary polynomial. If a=0 the previous pure-cube reasoning applies. Suppose a!=0. If rank M=5, the singular locus spans all input variables. An outside-T pure cube with d_j!=0 would force all singular points to have coordinate x_j=0. Thus all outside coefficients vanish and f(M) depends on only three variables, impossible because K(f)=0 and rank M=5.

If rank M=4, the five incident rows span y and all M_i (as in section 4), so U is not in span(M_i). Choose w in ker M with U(w)!=0. The derivative D_w f(M) is identically zero. In its displayed cubic expression, the mixed coefficients from a V_alt(T) give 2a(w_i-w_j) up to sign for each pair in T. Thus w_i equal on T and nonzero there because U(w)!=0. V_alt is invariant in that direction, so all three d_i on T must be zero. Therefore f(M) is a nonzero multiple of V_alt on T plus independent pure cubes on the other three variables. The alternating cubic has singular locus exactly its inessential line (simultaneous translation): in the two-dimensional difference quotient it is a product of three distinct linear factors; Euler's homogeneous identity and the nonzero derivative along each simple factor show the only singular point is zero. Consequently this entire cubic has Sing=K. The hyperplane fact forces K(f|W)=0 and so K(f(M))=ker M has dimension two. The alternating part has essential dimension two, so exactly two of the three outside pure cubes are nonzero; the remaining outside coordinate axis lies in ker M. This again violates column support >=4. Thus c=0 is impossible in r=5.

### 5b. Excluding c!=0

By section 3a L must have support five in characteristic five. From U f(M)=cL^4 and U^5=0 we get L^4 U^4=0. The prior pair criterion gives U=aL+b x_j with a,b!=0, j!=y. Restrict x_j=0. The six rows L and the five incident rows remain independent because x_j belongs to span(L,U) and not to their span. In the remaining five inside variables L' has support >=4. Injectivity of multiplication by L' on degree3 gives
    f(M')= (c/a) (L')^3 + sum_i d_i x_i^3
as an ordinary polynomial. The restrictions M'_i have rank >=4. If rank4, independence gives L' not in their span (the five original incident rows after restriction span y and the M'_i); choose w in ker M' with L'(w)!=0. Differentiating the cubic identity yields zero on the left, but on the right the mixed quadratic coefficients of 3(c/a)L'(w)(L')^2 cannot be canceled by derivatives of pure cubes. Contradiction. Thus M' is invertible. Every nonzero directional derivative of f on its full five-dimensional space has a nonzero symmetric matrix with zero diagonal, so has rank >=2. If a coefficient of L' were zero, differentiating in that coordinate would give only a single pure square on the right, of rank <=1, contradiction. Hence L' is supported on all five remaining inside coordinates. Since L has support5 and misses y and exactly one other variable z, the removed x_j must be z. Then U=aL+bz has support six and misses y. Using U as the distinguished row, section 3a forces the corresponding coefficient scalar to be zero, and section 5a excludes this case. This finishes r=5.

## 6. Column support r=6: quartic catalecticants

Now F=e_4(M_1,...,M_6), and F-cL^4 belongs to I_3 in six variables (take c=0 in characteristics other than five). Use the rank of the second-derivative map of an ordinary quartic, equivalently the symmetric bilinear matrix indexed by pairs of differential operators of order two, with entries obtained by applying both to the quartic. This rank is unchanged by invertible linear substitutions and by pullback under a surjection (choose adapted coordinates). Each quartic x_i^3 l_i (l_i linear) has second-derivative span contained in span(x_i^2,x_i l_i), so rank <=2; L^4 has rank <=1.

If M has rank six, the catalecticant of e_4 in six variables has rank 15: pure-square differential operators give zero and on the mixed pairs the matrix is 1 for disjoint pairs, 0 otherwise. In five variables the same disjoint-pair matrix has rank 10. To check both, for n=5 or 6 label edge weights w_ij, total T=sum w_ij and degrees d_i=sum_(j!=i) w_ij. If the disjoint-pair map kills w, then w_ij=d_i+d_j-T. Summing over j yields (n-3)(d_i-T)=0, hence d_i=T. Then (n-2)T=0 and all weights zero; these integers are invertible in the permitted characteristics. But F is a sum of at most six quartics x_i^3 l_i and cL^4, rank <=13. Contradiction.

If M has rank five, the six independent incident rows span y and all M_i, so L is not in their span. Take nonzero w in the one-dimensional ker M; L(w)!=0. In char5 differentiating F-cL^4 in I_3 along w gives -4c L(w)L^3 in I_2. L has >=5 nonzero coefficients, so L^3 has nonzero squarefree coefficients; c=0. Therefore F belongs to I_3 in all cases. Write F=sum x_i^3 l_i and let h_w=|supp w|. If w had support one, a column would have all six incident entries zero, violating column support. Thus h_w>=2. From D_w F=0, the coefficient at x_i^2 x_j (i!=j) gives 3w_i (l_i)_j=0; for w_i!=0 all these off-diagonal coefficients vanish. The coefficient of x_i^3 then gives 4w_i (l_i)_i=0. So l_i=0 for all i in supp w, and the catalecticant rank of F is <=2(6-h_w)<=8. Also for every j in supp w, F is of degree at most one in x_j, so D_(e_j)^2 F=0.

It remains to rule out the corresponding hyperplane restriction of e_4. Parametrize W=im M by X_6=sum_(i=1)^5 b_i X_i; after relabeling any hyperplane has this form. The quartic on W is
    G=e_4(X_1,...,X_5)+(sum b_i X_i)e_3(X_1,...,X_5).
Put h=|supp b|. For h=0 the rank is 10 by the disjoint-pair argument. For h>=2 we show rank >=2h+5, hence >=9.

Use the basis of five pure-square operators and ten mixed operators indexed by edges of K_5. The pure-pure block is zero. The pure-to-mixed block C has entries C_(i,e)=2b_i if i not in e, and zero otherwise. Its rank is h: a relation among its active rows gives numbers lambda_i (zero on inactive i) with sum_(i notin e) lambda_i=0 for each edge, hence all lambda_i equal and 3lambda_i=0. The mixed block H has H_(e,e)=0, H_(e,f)=2b_i if distinct edges meet at i, and H_(e,f)=1+sum_(i in e union f) b_i if disjoint. Let K be the space of edge weights w with all five degrees d_i zero. Then T=0 and K lies in ker C. It has dimension five and the ordinary edge dot product on K is nondegenerate: the degree map D has DD^T=3I+J, with eigenvalues 3 and 8, both invertible. For w in K direct summation gives
    (H w)_(ij)=w_ij - R_i-R_j,  R_i=sum_(k!=i) b_k w_ik.
Indeed the sum of weights on disjoint edges equals w_ij, and weights on edges incident to i but not j sum to -w_ij. Multiplying the formula by any other element of K eliminates the R terms. Thus H restricts on K to the nondegenerate dot product. Removing inactive pure rows, elementary block elimination in the matrix [[0,C],[C^T,H]] shows its rank is 2h+rank(H restricted to ker C): take an h-dimensional complement to ker C, where the off-diagonal pairing with the active pure coordinates is invertible, and eliminate the corresponding 2h-dimensional block; its inverse has zero complement-complement block. In particular rank >=2h+5. This contradicts the upper bound 8.

For h=1, say b_1=b!=0, put x=X_1 and Z=(X_2,...,X_5). The quartic is
    G=e_4(Z)+(1+b)x e_3(Z)+b x^2 e_2(Z).
We claim every direction (t,z_1,...,z_4) with D_(t,z)^2 G=0 has t=0 and at most one nonzero z_i. The coefficients of x^2, Z_i Z_j (using complementary pair k,l), and x Z_i, respectively, give
    e_2(z)=0,
    z_k z_l+(1+b)t(z_k+z_l)+b t^2=0   for each pair k,l,
    4bt sum_(j!=i) z_j+2(1+b)e_2(z without i)=0.
If t=0 the pair equations give the assertion. Otherwise rescale t=1 and put a=1+b. All products (z_k+a)(z_l+a) equal a^2-b. If a^2-b!=0, all z_i equal, then e_2(z)=6z_i^2=0 forces z_i=0, contradicting b!=0 in the pair equations. If a^2-b=0, at least three z_i equal -a, and a!=0; e_2=0 forces the fourth to equal a (all four equal -a is impossible). The third coefficient equation for that fourth index becomes 6a(a^2-2b)=-6ab!=0, contradiction. This proves the claim. As vectors in the original six-symbol hyperplane W, the permitted nonzero directions are single coordinate directions, because t=0 also makes X_6=bX_1=0. But for any j in supp w, the direction M e_j satisfies D_(M e_j)^2 G=0 by pullback, and it has at least three nonzero entries by the column-support premise (only L is outside the six incident rows). Contradiction. All rank-five cases are excluded. This completes r=6.

Sections 3–6 exhaust every column missed by a support-5 or support-6 row, with all characteristics and rank alternatives accounted for. Therefore no such row can occur in a minimal order-seven counterexample.

## 7. Final 4-regular support closure

All rows have support at most four (support seven was previously closed), all columns have at least four. Counting entries forces exactly four in each row and column.

Choose any row L and two missing columns y,z. If the supports of these columns meet in exactly two rows, their union is all six other rows. Normalize their binary parts, ordering those rows as two y-only, two z-only and two shared, to
    y, y, z, z, y+a z, y+b z    (a,b!=0).
The coefficient of y^2 z^2 in Q has inside degree2, is annihilated by L of support4 and hence is zero as an ordinary polynomial by section 2. As a quadratic in six independent symbols X_i prior to restriction to the other rows' outside-column parts, its off-diagonal coefficients are
    C =
    [0,1,a+b,a+b,1,1;
     1,0,a+b,a+b,1,1;
     a+b,a+b,0,ab,b,a;
     a+b,a+b,ab,0,b,a;
     1,1,b,b,0,1;
     1,1,a,a,1,0].
Its determinant is -9 a^2 b^2: the differences of the two y-only and of the two z-only coordinate vectors give eigenvalues -1 and -ab, respectively; the complementary four-dimensional subspace has matrix
    [1,2(a+b),1,1;
     2(a+b),ab,b,a;
     2,2b,0,1;
     2,2a,1,0]
with determinant -9ab. This decomposition is valid since char!=2. Hence rank6 in the allowed characteristics. Section 2 requires rank <=4, since t=2. Contradiction. Thus no two column zero triples share exactly one row: if their zero triples intersect in one, the column supports intersect in two, and the shared zero row could be chosen as L.

Let Z_j be the triple of rows in which column j is zero. Each row lies in exactly three of the seven triples (count multiplicity). For each j,
    sum_(k!=j) |Z_j intersect Z_k|=3*(3-1)=6.
All intersections have size 0,2,3. If a pair of triples is equal, the sum 6 implies exactly three copies of that triple, all disjoint from the remaining four triples. The remaining four points each occur in three of those four triples, so these are exactly the four distinct complements of one point in the four-point set. If no triples coincide, the intersection-2 graph would be 3-regular on seven vertices, impossible by parity of degree sum. Therefore, up to row/column permutation, the only possible nonzero pattern is
    [ 0_(3x3)   all-nonzero_(3x4) ;
      all-nonzero_(4x3)   nonzero diagonal_(4x4) ].

Let X=(x_1,x_2,x_3) be the first column group and Y=(y_1,...,y_4) the second. Write the three upper rows L_i(Y), all fully supported on Y, and the lower four rows M_j(X)+b_j y_j with M_j fully supported on X, b_j!=0. Put T(Y)=prod_(i=1)^3 L_i(Y), G_j(X)=prod_(k!=j) M_k(X). Each G_j is nonzero in the cube quotient: the product of any two nonzero linear forms is a nonzero ordinary quadratic (no cubes yet), then multiplication by the third full-support form on three variables is injective in degree2. Similarly T is nonzero. The X-degree-three component of P in the tensor product R_X tensor R_Y is
    sum_(j=1)^4 G_j tensor (b_j y_j T).
Over the algebraic closure choose a linear functional phi on degree-three R_X with phi(G_j)!=0 for all j; a finite union of proper hyperplanes cannot exhaust the dual over an infinite field. Applying it to this component of a supposedly vanishing P yields
    T(Y) H(Y)=0,  H=sum_j b_j phi(G_j) y_j.
But H has full support four, and multiplication by H is injective on degree3 by Wilson (char0 or p>=5). Contradiction. This finishes the last regular pattern.

## 8. Result and limitations

Together with the previous order<=6 paper result and the order-seven dense-row result, this is a complete paper proof for seven independent forms in arbitrary ambient dimension and arbitrary field. In char!=2, bounded coefficients times prod e_i! give the corresponding permanent of a column selection of [A A]; char2 follows from determinant. Thus all orders <=7 are covered, not just a fixed finite field. The arbitrary-order conjecture and official H2 remain open. No official upstream submission was attempted, and no Lean kernel check was run. No claim of priority: targeted searches located the original Kahn formulation (DeVos, Matrix Choosability, JCTA 90 (2000), 197–209, Conj. 3.3) and Yang Yu/other partial work, but did not establish whether an order-seven result exists elsewhere. The characteristic-zero claimed result is separate and not used. The general coefficient/rank criterion of section 2 is a possible starting point for n>=8; it does not by itself close higher orders.

## 9. Independent exact computational regressions (actually executed)

Script check_kahn7_full.py; Python 3, integer modular arithmetic, and SymPy for symbolic determinant. Finite checks are supplementary to the field-general reasoning above.

    symbolic binary-pair determinant -9*a**2*b**2 PASS
    hyperplane quartic ranks 5 126 PASS
    one-ratio square-zero directions 5 5000 PASS
    hyperplane quartic ranks 7 462 PASS
    one-ratio square-zero directions 7 28812 PASS
    hyperplane quartic ranks 11 3003 PASS
    one-ratio square-zero directions 11 292820 PASS
    regular zero-set multiset patterns with first triple fixed 5 PASS

The rank tests range over all sorted five-coefficient tuples in each stated prime field; the direction tests normalize t to 1 when nonzero and test t=0 separately. The regular enumeration fixes one zero triple by relabeling and enumerates all nondecreasing choices subject to degree and intersection conditions. The algebraic proofs, not these finite tests, establish the result over arbitrary extensions and characteristics. See also exact determinant and parity proofs in section 7.
