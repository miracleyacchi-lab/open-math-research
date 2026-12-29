# Small-slack promotion from a true floor witness to a true ceiling witness

AOP research note, 30 December 2026 JST. Exact characteristic-zero proofs. Section 1 is standalone for any number of Segre factors. Section 2 is a separate balanced three-factor gap-four argument (paper proof pending independent audit). Neither section asserts a general floor-to-ceiling implication or the full AOP conjecture. No Lean formalization or H3 update claimed.

## 1. Standalone slack at most three for any Segre

Let X be the Segre product of nonzero vector spaces over C in its ambient vector space V. Let W be the sum of affine tangent spaces at a finite list of nonzero simple tensors. Assume the quotient Q=V/W has dimension g∈{1,2,3}. Then one additional true simple tensor has affine tangent projecting onto Q, so the augmented tangent sum fills V.

Indeed the polynomial map of pure factors to Q is (x_1,...,x_k) -> pi(tensor_i x_i). Its values linearly span Q since simple tensors span V. The resulting rational map from the product of projective factor spaces to P(Q), on its nonzero-output domain, therefore has irreducible nondegenerate image closure Y. If Y is not all P(Q), then in these low dimensions either Y is a point, or g=3 and Y is a curve not contained in a line. The point case is impossible if g>=2 by nondegeneracy; if g=1 the conclusion Y=P(Q) is already immediate. A nondegenerate irreducible projective curve in P² contains no projective line. Holding all factor coordinates but one fixed, the rational image of the resulting single projective-space fiber is the projectivization of a linear map, hence a linear subspace wherever defined. Since Y contains no line, each such fiber image in the nonzero-output domain is just a point (or empty). Choose two general tuples P and Q in the product, such that each of the finitely many hybrid tuples made by taking each coordinate from one of P or Q is in the nonzero-output domain. These conditions define a dense open in the product of two copies of the factor product: each specified hybrid map is onto, so the inverse image of the nonzero-output domain is nonempty open. By changing coordinates one at a time along these hybrids, all these images agree. Hence the rational map is constant on a dense open, contradiction. This controls possible base-locus issues and uses only actual factor fibers.

Thus the projected pure cone is dense in the whole vector quotient (homogeneity gives all scalar multiples of nonzero outputs). Over C the differential of a dominant polynomial map from a smooth affine space has full rank on a nonempty open. Intersect this with nonzero factors and, if desired, with the open avoiding all previous projective marks. At that new point the image of the differential is exactly the projection of its true affine tangent. It fills Q, proving the lemma.

At a nonperfect critical floor with true expected rank and slack <=3, r=floor(N/P) and ceil=r+1, where P=1+sum(dim V_i−1) and N=dim V. The lower rank statements follow by deletion (r tangent spaces independent); higher rank statements follow from filling at r+1. This applies to the one-off rounded example (5,7,17;r22) with slack 1, and to the actual double-star family (4,d,d+1;r2d−1), d>=4,d≡1,2 mod3, with slack 3, provided one uses the actual floor certificates in the separate proof notes. It does not apply to the rounded example (8,16,83;r101), which has slack 19.

## 2. Separate gap-four theorem for balanced critical three-factor formats

Let 3<=a<=b<=c<=(a-1)(b-1), P=a+b+c-2, r=floor(abc/P), and suppose abc-rP=4. Assume a TRUE expected floor rank witness for general marks, i.e. the r general affine tangent spaces have independent sum of dimension rP. Then one additional tangent fills, so all ranks at this format are nondefective. This uses more than the projective-fiber argument of Section 1.

We may choose the floor witness among a general family of actual factors: full floor tangent rank is a nonempty open; intersect with generic linear-position conditions on each factor list, and with the finite collection of quotient evaluation opens specified below. In fact r>=c: since c<=(a-1)(b-1), P<=ab-1, hence abc/P>c and its floor is at least c. Thus r>=t for any of the three dimensions t, regardless which factor is subsequently singled out by an algebraic factorization.

### 2a. If the quotient image is a surface, it is a smooth quadric

Take W as the actual floor tangent sum and quotient by it; Q has dimension 4. The projectivized projected pure image Y is irreducible nondegenerate, as in Section 1. If Y is not all P³, points and curves are excluded by the Section 1 hybrid argument, so Y is a surface. A single-factor projective fiber image is linear; it cannot contain a projective plane, since then that plane (same dimension as irreducible Y) would be all of Y, contradicting nondegeneracy. At a general point where the rational map is defined, its differential has projective rank 2 in characteristic zero. The product tangent is the sum of factor directions. Since each factor fiber contributes differential rank at most 1, there are two distinct factors whose fiber derivative lines are independent at this point. Choose 2-dimensional vector subspaces through the respective actual factor vectors containing these tangent directions, and freeze the third factor. The restricted projected image of P¹×P¹ has differential rank 2 at that point, hence is dense in the irreducible surface Y. The restriction is a linear map of the corresponding four-dimensional tensor product into Q. If its rank were <=3, its image would lie in a hyperplane of P³, contradicting nondegeneracy of Y. Thus it is a linear isomorphism, and its Segre image is an actual smooth quadric equal to Y. No assertion that an arbitrary surface is a quadric is used; it follows from this two-factor bilinear restriction having full four-dimensional span.

### 2b. Algebraic consequence for the four-dimensional quotient

Identify Q linearly with 2-by-2 matrices so that the quadric is the rank-one locus. The four output polynomials P_ij in the actual three vectors are linearly independent (Q is the quotient and pure tensors span V), are multihomogeneous of degree (1,1,1), and satisfy det(P_ij)=0 identically. In the polynomial unique factorization domain, let g0 be the gcd of the first-column polynomials and divide them by g0 to get coprime a_0,a_1. The determinant equation then forces the second column to be (a_0 b_1,a_1 b_1), and the first one is (a_0 g0,a_1 g0). Extract the gcd g of g0,b_1 to write the full output as
g · (a_0,a_1)^T · (b_0,b_1).
Each factor of a polynomial multihomogeneous in the three factor groups is itself multihomogeneous: for each separate nonnegative grading min and max occurring degrees of a product add because the coefficient ring is an integral domain. Thus the common degrees of a_0,a_1, the common degrees of b_0,b_1, and the degree of g partition the three degree-one groups (each entry of each multidegree is 0 or 1). The two vector lists a and b each have linearly independent entries, or else the four output entries would be linearly dependent. Therefore each of those two multidegree groups is nonempty. This leaves exactly:
- a singleton-factor linear two-vector and a bilinear two-vector on the other two factors, with constant scalar (interchange a,b if needed); or
- two independent singleton-factor linear two-vectors and one nonzero scalar linear form on the third factor.

At each original marked triple, these four outputs and all their partial derivatives annihilate the true floor tangent, by the definition of Q. We rule out the two possibilities uniformly.

### 2c. Excluding a singleton-times-bilinear factorization via actual quotients

Let t be the singleton dimension and p<=q the other dimensions, so P=L'+t with L'=p+q-2. At every marked triple the bilinear vector vanishes: vary the singleton and use nonzero independence of its two linear forms. At most t-2 of the general singleton marked vectors can be in the common zero subspace of these two forms (any t-1 of the actual marked factors are independent). Hence at least m0=r-t+2=h+2 marks have nonzero singleton vector image, where h=r-t>=0 established above. At those marks the entire first and second partial derivatives of both bilinear entries vanish, by varying either of their two factors.

If m0>=p, the first- or second-factor marked vectors span the p-axis, so the bilinear forms vanish. Otherwise choose exactly m0 of these marked pairs. Each bilinear form descends to the pair quotient by the selected m0 vectors on each factor, dimension (p-m0)(q-m0). At the other r-m0 marks it satisfies scalar evaluations at the actual projected rank-one pairs. The quotient-evaluation rank is min((p-m0)(q-m0),r-m0) generically. For a fixed selected label set this follows by choosing independent selected factor vectors and then remaining actual pairs projecting to independent coordinate products in the quotient, up to saturation. It is a nonempty open rank condition using minor charts of the selected spans; take the finite intersection over all subset choices and all three possible singleton axes as part of the general-mark condition. This is valid even though the subset is selected only after seeing the putative factorization; it does not replace projected pairs by arbitrary independent constraints.

To show the residual dimension is zero, put D'=p q-r and delta=p q t-r(L'+t), where 0<=delta<P by the floor definition (here delta=4). Since tD'=rL'+delta=(t+h)L'+delta,
D' < L' + (h+1)L'/t + 1.
The untruncated residual dimension is
J=(p-m0)(q-m0)-(r-m0)=D'-m0 L'+m0(m0-1).
Consequently
J < 1-(h+1)[L'-m0-L'/t].
Since m0<=p-1<=L'/2 and t>=3, the bracket is >=L'/6>0. Thus J<1 and is integral, so J<=0. Both bilinear entries vanish, a contradiction.

### 2d. Excluding three singleton groups by the exact floor budget

At each marked triple at least two of the three factors g, a, b have to vanish: if exactly one vanishes, varying its factor gives a nonzero first derivative by the nonzero differential of the relevant nonzero linear map and by both other factors being nonzero. If none vanishes, the output itself is nonzero. General factor position bounds the numbers of zeros by dimension minus one for the scalar, dimension minus two for either independent two-vector. Thus 2r<=a+b+c-5=P-3 would be necessary.

But 2abc>=P(P-1) on the stated balanced range. To check it set L=a+b-2 and regard F(c)=2abc-(L+c)(L+c-1), a concave quadratic in c, so it suffices to test c=b and c=B0=(a-1)(b-1). At c=B0 it is ab[(a-2)(b-2)+1]-2>0. At c=b it is
2(a-2)b²-(4a-10)b-(a-2)(a-3).
This is increasing in b>=a>=3 (its derivative at b=a is 4a(a-3)+10>0). Its value at b=a is 2a³-9a²+15a-6>0 (12 at a=3, 38 at a=4, and positive termwise as a²(2a-9)+15a-6 for a>=5). Hence abc/P >= (P-1)/2, whence r>=floor((P-1)/2) and 2r>=P-2 if P is even, or P-1 if odd. Either contradicts 2r<=P-3.

Thus the quotient image cannot be a quadric, and by Section 2a it is dense in P³. The pure affine image is dense in Q, so its generic differential is onto by characteristic zero. One actual new tangent fills. This proves the gap-four theorem, separately from the any-order result for smaller slack. There is no automatic extension to g>=5, where the projected image can have higher-dimensional nondegenerate proper types.
