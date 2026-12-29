# AOP complementary odd-lower sector by comparing the two exceptional-direction graphs

Status: proposed mathematical proof, secondary audit pending. It uses the proved fixed-subspace stationarity and the exact shared-point Grassmann dominance argument in AOP-AllFactors-OddUpper-Hessian-Uniform-Proof.md, §§2–3. No H3 theorem is assumed; no Lean verification yet.

## 1. Precise statement

Let X=P^1×Y be a Segre over C with Y a product of at least six nontrivial projective spaces. Let L=Σ(d_i−1), M=∏d_i, D=L+2 as in the simultaneous shared-point framework. Assume M≥D^4 and
`M=tD+L, t≥1,`
that is, M mod D = D−2. Set q=L−1, so M=tD+q+1. Then every s has generic affine tangent-span dimension min(2M,sD). The lower expected rank is the odd s=2t+1, with positive room L−2, and the upper expected rank is 2t+2.

The point of the argument is not to assume independent matrices for the two projected jets. Instead it uses their separately proved genericity and the global fact that their two exceptional-direction images cannot be the same graph.

## 2. Generic off-block quadratic projection is not birational

Let W=⊕_{i} C^{n_i} be the L-dimensional free tangent-coordinate space, n_i=d_i−1. Let F:W→H^* be the full mixed quadratic monomial vector F(v)=(v_i⊗v_j)_{i<j}. Thus H is the exact space of off-block quadratic forms. For v supported on at least three factor blocks the affine differential dF_v has rank L.

To prove this, suppose dF_v(w)=0. The equations are
`w_i⊗v_j+v_i⊗w_j=0 for all i≠j.`
Any zero block of v forces the corresponding w block to vanish by pairing it with a nonzero block. For two nonzero blocks of v, applying a linear functional vanishing on v_i to the first factor of the equation shows w_i is a scalar multiple of v_i; similarly w_j is a scalar multiple of v_j. Hence w_i=c_i v_i on the support, and every two support scalars satisfy c_i+c_j=0. There are at least three, so they all vanish in characteristic zero. Therefore w=0.

Because Y has at least six nontrivial factors, choose two vectors v,w supported on two disjoint sets of at least three nonzero blocks each. They represent distinct points of P(W). The vector F(v)−F(w) belongs to neither of the affine tangent images dF_v(W), dF_w(W): the first tangent image has zero coordinates for pairs of blocks both in the support of w, whereas F(w) has nonzero such coordinates; the reverse holds as well. These tangent images each have dimension L. In the quotient of H^* by the line C(F(v)−F(w)), their images still both have dimension L. Choose a linear map π from this quotient to C^L that is an isomorphism on each of these two subspaces. Such π exist by the intersection of two nonempty open conditions on the same affine space of linear maps. Composing with the quotient gives a linear projection, again called π, of H^*.

Then Q=π∘F satisfies Q(v)=Q(w), and this common vector is nonzero because F(v)=dF_v(v)/2 and π is injective on the tangent image. Both affine derivatives dQ_v,dQ_w are invertible, so the induced projective rational map [Q]:P(W)→P^{L−1} has full rank at v and w. They are two distinct nonsingular local preimages of the same point.

This property holds generically among L-tuples of off-block quadratic forms, not only at the constructed π. Indeed, the set of coefficient tuples with two distinct projective preimages of a common value, at both of which the rational map is defined and has full differential rank, is constructible: it is the image of the corresponding locally closed incidence of coefficient tuples and two points. It contains a Euclidean open neighborhood of our constructed π by the complex implicit function theorem applied at the two nonsingular local preimages (fix the common target value and vary π). A Euclidean open subset of a complex affine space is Zariski dense. A constructible dense subset of an irreducible variety contains a nonempty Zariski open subset. Thus a general quadratic map of this type has two nonsingular preimages of a common value. Every such map is nonbirational: the two inverse branches persist over a complex open neighborhood of the common value, and intersect any putative Zariski open on which the birational map is one-to-one. Its differential is full somewhere, so it is dominant. The property is invariant under changing output bases and therefore gives a nonempty generic open condition on L-planes of quadratic forms in H (using the full-rank basis bundle over the Grassmannian).

## 3. Apply to genuine common points

Take t-tuples U,Z of actual pure Y points and the exact subspaces A0=S_U+span Z, B0=S_Z+span U. By fixed-subspace stationarity and M≥D^4, t+1 general tangents of Y are independent, and the order≤2 osculating space at any one mark meets the span of t−1 other generic tangents in zero. The dimension equalities from the previous proof apply with q=L−1: tD=M−L, and q+1=L, so
`dim A0=dim B0=tD,  A0+T_{z_j}=V,  B0+T_{u_i}=V.`
The equalities follow using t+1 independent tangents and t−1 other pure lines, giving min(M,tD+L)=M.

Choose u=u_1 and z=z_1. The Grassmann span map over fixed U is dominant by the derivative calculation in the preceding proof, so the second-order jet of A0^⊥ at u is a general L-plane of off-block quadrics; by §2 its projectivized quadratic map Q_u is dominant but nonbirational. At that same u the first-order jet B_u of B0^⊥ is an invertible map C^L→C^L by the equality B0+T_u=V. Conversely, at z the first-order jet A_z of A0^⊥ is invertible by A0+T_z=V; the second-order jet Q_z of B0^⊥ is obtained from its genuine coefficient functions. It need not satisfy any separate genericity condition for this argument; it is nonzero for generic choices by the same Grassmann proof interchanging U,Z. All stated requirements are simultaneous open conditions on the joint actual points. In particular, fixing either tuple generically for a Grassmann dominance proof does not force the other tuple or its own first-jet maps to be unrelated.

Consider the actual rational evaluation map on Y
`Ψ(p)=([A0^⊥(p)],[B0^⊥(p)]) ∈ P^{L−1}×P^{L−1}.`
Both coordinate vectors are evaluations of fixed linear forms on pure tensors. Let S be its irreducible image closure. At u the forms of the first vector vanish to order ≥2 and of the second to order ≥1. On an actual pure path with coordinates u+ε v, their normalized leading terms are Q_u(v), B_u(v). For v where these are nonzero the actual value tends to ([Q_u(v)],[B_u(v)]) as ε→0. Thus S contains the irreducible closure
`S_u = closure{([Q_u(v)],[B_u(v)]) : [v]∈P^{L−1}, both values nonzero}.`
The same argument at z gives
`S_z = closure{([A_z(w)],[Q_z(w)]) : [w]∈P^{L−1}, both values nonzero} ⊂ S.`
These are genuine limits of actual points, not artificial independent choices. Since the respective first-order maps B_u and A_z are invertible, each of these two closed sets has dimension L−1.

If dim S=L−1 then irreducibility forces S=S_u=S_z. The projection of S_u to the second projective factor is birational because S_u is the closure of the graph of the rational map Q_u∘B_u^{-1}. The projection of S_z to the first projective factor is birational because it is the graph closure of Q_z∘A_z^{-1}. Therefore the first projection of the graph S_u would also be birational, implying that Q_u is birational. This contradicts §2. It follows that dim S≥L. Since Y itself has dimension L, dim S=L.

Over C the generic differential of Ψ has rank equal to the dimension of its image (e.g. take a transcendence basis of image rational coordinate functions; their differentials are independent in characteristic zero). Thus there exists an actual pure point p where its rank is L and neither coordinate vector is zero. At p add the shared mark (e0+e1,p) to the 2t grouped points (e0,U),(e1,Z). The exact direct-sum quotient formula from the earlier odd-point proof gives tangent span dimension
`2(M−q) + L = 2M−L+2 = (2t+1)D.`
This is the lower expected rank s=2t+1, not a filling claim at that rank.

For the upper expected rank 2t+2 take t+1 points in each e0/e1 slice. Each slice has t+1 independent generic tangents of Y plus t+1 independent generic pure lines until saturation, so its rank is min(M,(t+1)D)=M. The two required full-rank conditions are simultaneous opens on the same actual mark pair; each is nonempty by fixing one generic tangent tuple then varying the other generic pure tuple. Therefore the upper rank fills. Downward/upward monotonicity now proves all s as stated.

## 4. Explicit infinite mixed family

For each odd prime p≥7, take Y with A=2^p−1−3p vector dimensions 2 and B=p vector dimensions 4. Add one vector dimension 2 to form X. Then L=2^p−1, D=2^p+1, M=2^(2^p−p−1). Since 2^p≡2 mod 2p, we have 2^p−p−1≡p+1 mod 2p. Hence M≡2^(p+1)≡−2 mod D, giving M mod D = D−2=L. Also 2^p−p−1≥4(p+1) for p≥7, so M≥D^4, and Y has more than six nontrivial factors. This explicit infinite mixed family meets all hypotheses.

This is a sufficient sector theorem only; neither universal AOP closure nor bibliographic novelty is asserted. For q<L−1 in the lower odd/perfect sector the first-order maps are no longer isomorphisms and the two projective direction images are not automatically graphs over their respective full linear coordinates. Extending this graph argument to that situation requires genuine additional geometry.
