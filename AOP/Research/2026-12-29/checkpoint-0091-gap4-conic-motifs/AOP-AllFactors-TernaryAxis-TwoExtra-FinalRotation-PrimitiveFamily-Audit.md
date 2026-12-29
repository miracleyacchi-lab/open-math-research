# Explicit primitive no-binary room-five family and normalization audit

Status: arithmetic and actual-column normalization proof checked. The use of the FinalRotation-Saturation theorem assumes its independent mathematical audit passes. No new claim about general room-one cases.

## 1. Infinite family

For every prime p ≥ 7 with p ≡ 3 (mod 4), let
D0=(3^p−1)/2, D=5D0, L=D−3, K=L/2, E=K−2.
The other factor product Y has one vector dimension 5 and E vector dimensions 3. Add one chosen vector dimension 3. Accordingly Y has projective sum 4+2E=L, dimension M=5·3^E, total X dimension N=3M, tangent dimension D=L+3, and maximum projective other block h=4.

D0 is odd and D0≡1 mod 3. Fermat implies E+1=5(3^p−3)/4 is divisible by p (p≥7). Since 3^p≡1 mod D0, the integer
s=(3^(E+1)−1)/D0
satisfies N=sD+5, giving exactly the lower critical rank and room R=5. Modulo 3, s≡−1≡2, so write s=3t+2. As p≡3 mod 4, 3^p≡11 mod 16, so E+1≡2 mod 4; moreover D0≡(2−1)/2≡3 mod 5. Hence s≡(3²−1)/3≡1 mod 5. Thus gcd(s,3)=gcd(s,5)=1, and the primitive divisor G is 1. The previous defect≤1 argument using G≥2 cannot suffice for this family.

The effective remainders in the two-extra theorem are q=(2L+5)/3, r=q+2=(2L+11)/3 and k=L−r=(L−11)/3. Pure γ=0. L≥5462, K≫9, k≥1, h≤min(L/4,k), and R=3q−2L=5<L+3. M=5·3^(L/2−2)≥(L+2)^5: at L=5462 this is immediate; as L increases in steps of 2, the exponential is multiplied by 3 while ((L+4)/(L+2))^5<3. Then t=(M−r)/(L+3)≥(L+2)^3≥e3 (expand elementary symmetric monomials), so genuine cubic genericity conditions hold.

Write H2dim=Σ n_i n_j and H3dim=Σ n_i n_j n_l for projective block dimensions n_i. We have H2dim≤L²/2 and H3dim=(L³−3LΣ n_i²+2Σ n_i³)/6≥(L³−12L²)/6 since n_i≤4. Consequently B=H3dim−L(L+1)/2≥(L³−15L²−3L)/6. The strengthened divisor gate (A) holds:
(R+1)B ≥ L³−15L²−3L
> L³/2+(5/3)L²+2L
≥ rH2dim+Lr+2kr+L+r,
where r≤L, k≤L/3 and strict inequality is elementary for L≥5462.

For gate (B), r−k−2=(L+16)/3≥L/3, and P0=2kr+Lr+rH2dim≤L³/2+(5/3)L². Thus N0≤(13/6)L²+5L+1. The mixed cubic span bound is
binom(r,3)−(binom(L+2,3)−H3dim)
≥ (4/81)L³−(5/2)L²−L/3
> (13/6)L²+5L+2 ≥ N0+1,
using r−2=q≥2L/3 and L≥5462. All remaining gates of FinalRotation-Saturation follow. Its audited theorem, if accepted, gives full nondefectivity of all ranks of every such format.

The family cannot start any pure same-sign binary or multiway coordinate split. For an axis dimension d∈{3,5}, a split with left dimension x and left rank t' has integer room R' satisfying d R'=x R+(D−d)(x s−d t'). Same-sign would imply R'∈[0,R], and therefore |(D−d)(x s−d t')|≤(d−1)R≤20. Because D−d>20 the integer x s−d t' must vanish. This contradicts gcd(s,d)=1 and 0<x<d. Grouping any multiway same-sign split into a binary one proves the same impossibility. This is a coverage obstruction only, not defectivity. Infinitely many p≡3 mod4 follow by the elementary product argument: 4⋅(product of any finite list of such primes)−1 has a prime factor ≡3 mod4 outside the list.

## 2. Actual skew/radial normalization in FinalRotation §2

Use fixed actual quotient maps A_i from the three grouped slice spaces, and local pure product chart p(ε,v)=⊗_j(u_j+εv_j), where W=⊕_j W_j are complementary tangent-coordinate spaces. The true projected value expansions are
A1 p=ε² Q(v)+ε³ C(v)+O(ε⁴),
A2 p=ε B2(v)+ε² H2(v)+O(ε³),
A3 p=ε B3(v)+ε² H3(v)+O(ε³).
For a velocity δv, the true tangent derivative at fixed ε is ∂_v p(ε,v)[δv]. In normalized slice rows its derivative expansion is obtained literally by differentiating in v, e.g. P_Q(v,δv)+ε dC_v(δv)+O(ε²) and B2(δv)+ε P_H2(v,δv)+O(ε²). Both added pure value vectors occur separately in EACH slice as true omitted-axis derivatives; one may subtract each with arbitrary scalar. No independent jet choice in the other slices is implied.

The leading linear map on the 2L-dimensional velocity domain W⊕W has kernel precisely (v,0),(0,w),(w,−v), by the audited leading proof. Choose complementary 2L−3 directions. For radial (v,0), subtract twice the first normalized actual value in slice1 and once in slice2, then divide by ε. Euler homogeneity gives limits C(v),H2(v),0 respectively. Radial (0,w) works identically in slices1,3. The two radial directions are independent along with the skew whenever v,w are linearly independent. They are not new independent parameter variables; they are three kernel basis columns of the original derivative matrix, each modified by true value-line column operations and nonzero scalar division.

For skew (w,−v), normalized slice1 leading terms P_Q(v,w)−P_Q(w,v)=0; first-order term dC_v(w)−dC_w(v) exactly. Slice2 subtract the normalized second pure value, leaving ε(P_H2(v,w)−H2(w))+O(ε²). Slice3 add the normalized first pure value, leaving ε(−P_H3(v,w)+H3(v))+O(ε²). Divide by ε, and cancel these separate slice2/3 limits with true normalized leading direction columns of variations s2(P_H2(v,w)−H2(w)) and s3(−P_H3(v,w)+H3(v)) at the respective points. Their slice1 components are exactly the corrections in T of FinalRotation §2. These operations stay in the actual tangent+value span at each ε≠0; row scaling and normalizing the value lines are invertible on the rank chart for small ε≠0. Taking projective velocity coordinates rather than W coordinates merely changes skew by combinations of the radial kernel directions; modulo the two already included radial repairs, the resulting class is unchanged.

At ε=0 the selected 2L−3 complementary columns and three normalized repaired kernel columns are independent modulo the true added value-line limits exactly when the three residual class increments occur. Thus a nonzero determinant at ε=0 is a nonzero rational-function/analytic leading determinant on some sufficiently small ε≠0 true configurations. This gives actual rank, not independent marginal Hessian estimates.

## 3. Fixed-v specialization in FinalRotation §5

For ANY v with dim F_v=k+1 and v∉K3, the relation equation in the quotient by F_v is P_Q(w,k3+a v)+b Q(w)∈F_v. For b≠0 rescale to one and complete square, using all affine Q fibers dim≤k: w solutions dim≤2k+1, k3,a parameter dimension k+1, total≤3k+2≤L−4. For b=0 the vector k3+a v cannot vanish unless (k3,a)=0, and uniform dQ rank≥2k+4 loses at most k+1 modulo F_v. Then w solutions dim≤L−k−3, projective parameters dim k, total≤L−3. If remaining columns drop rank by δ≥1 the projective relation-kernel dimension is δ−1, so rank-drop base dimensions ≤L−δ−2. F_v fixed independent, therefore the annihilator fibers over such strata grow by exactly δ, making bad incidence dimension ≤D0−2 [D0 as OneRadial §2]. For every ell∈P(F_v^⊥), height of its k+2 homogeneous equations in w gives affine solution dimension≥L−k−2. Thus any desired good open w has annihilators spanning F_v^⊥, by the same projection dimension argument. No genericity in this particular v remains except the three specified rank/avoidance conditions.

If R_v∉F_v, the intersection equals F_v, so some good w has R_v∉E(v,w). Then the remaining k+1 linear columns H_Q(w)K3,P_Q(v,w) are independent modulo F'_v=F_v+C R_v. In Hom(W,C^r), Hom(W,F'_v) has dimension L(k+2), and these k+1 specified linear maps are independent modulo that subspace by testing evaluation at this w. All columns are polynomial in v, including a basis of Hom(W,F'_v) from the fixed K2-basis, Q(v), R_v(v). Their rank is exactly L(k+2)+k+1 on every such v. If J_v is generically in their span, every one-larger minor vanishes identically in v and hence at all these good v, independent of whether the divisor/UFD proof was originally obtained only on generic v. This is the required legitimate specialization to a good critical root in §8.

No flaw was found in these two requested checks, and §7's critical-root incidence uses actual independent mixed cubic evaluation vectors rather than independent jets at the other slices. Secondary independent audits of all upstream arguments remain required before promoting the theorem.
