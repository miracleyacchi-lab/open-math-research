# One-mode decrement in Cauchy marker rank: one actual extra simple fiber fills the small cokernel
 
30 December 2026 JST. **Candidate mathematical extension for independent audit** of AOP-GenericCauchyMarkerTensorSubspaceRank-WronskiIncidence-BothSigns-20261230.md SHA256 95ba3ec06bda21b0f86ebc6cd1b172190e6cc40a50ac35d216c8e6f23b6818d6. Exact uneven integer dimension, not approximate equal-L claim. This is useful for a possible marker/actual reserve coupling by moving one original simple radial label. It does NOT by itself prove that coupling full; final section explicit.
 
## 1. Statement
 
B dim m, equal mode dimension 1≤L<m, M modes, n≥d positive. Original marker sum Σ Lα⊗Vα as Cauchy source, Vα=diag((t_i−uα)^(-d)) RowSpan(t_i^j)_{j<d}, independent distinct nodes/poles. Suppose
  δ=M L d−m n ∈[1,d],
  x=L/m, Mx(1−x)>1,
  x−1/[M(1−x)] > 1/(M m).
Thus original marker owner domain m n is subabundant by δ. Lower ONE mode dimension from L to L−1, other M−1 independent generic mode subspaces dimension L. Claim
  dim Σ Lα'⊗Vα = (M L−1)d,
i.e. full independent tensor-sum side, since (ML−1)d≤mn. Exact for all finite integers satisfying gates, no large asymptotic necessary. In prior fixed-k marker choices with M>2(k+1) and x near(k+s/m)/M, margin bounded positive, hence extra strict inequality automatic for large m. 
 
Equivalently original marker map B-arm evaluation into bank quotient has cokernel dimension δ, and ONE simple marker fiber at actual eval g(y)=e_1, physical generic w∈B, along all last directions D, fills this cokernel. Because its annihilation cuts the first bank mode L_1 down to L_1∩w^⊥, generic independent dim L−1, rigid actual map (Hmapsto H_1(w)in D^*). Thus eval (H	o D^*) injective on old δ-dimensional coker dual. Actual generic g evaluation and w instead of coordinate e1 also follows open by this explicit witness. 
 
## 2. Wronski and image-space incidence formulas with unequal codim
 
Use exactly polynomial principal-part kernel equivalence of prior: h=Md−n=M(m−L)d/m+δ/m; replacing one L dims creates jet constraints at uα in Lα' with cα=m−dim Lα' equal c=m−L except c_1=c+1. Want nonzero G(t)∈B⊗Pol_{<h} impossible generic. h≤0 trivial; otherwise rank r≥1 ≤min(m,h).
 
Let uα be jet image ranks (integers 0≤uα≤min(r,d,dim Lα')), u=(Σuα)/M, θ=u/r, z=u1/r, v=Σ(uα−u)^2/r, A=M θ(1−θ)−1, Bδ=δ/m. 
By prior true Wronski finite-map proof, row-space stratum dimension ≤r(h−r)−Σ(r−uα)(d−uα). Generic true image K⊂B must have Σ uα(cα−r+uα)≤r(m−r) by exact elementary Schubert incidence as before (if actual codim clipped0, displayed weaker necessary bound still valid). Both necessary. Fixed nonzero rank-r G with given row space and jet ranks has coefficient degrees mr−1 after projectivization and imposes Σ cα uα independent codim in generic Lα'. Hence bad incidence coker if
  Σ[(r−uα)(d−uα)+cα uα] ≥ r(h−r)+m r
for every feasible ranks; projective−1 strict. 
 
Use exact averages of quadratics:
 Σ(r−uα)(d−uα)=M(r−u)(d−u)+r v.
 Σ uα(cα−r+uα)=M u(c−r+u)+u1+r v.
 Σ cα uα=M c u+u1.
Put X=M d(x−θ), Y=M cθ−m. Rearrange row/image feasibility exactly to
  X ≤ r A+Bδ−v,
  Y ≤ r A−z−v.
Desired incidence deficit divided by r is exactly
  F = X+Y−r A−Bδ+z+v.
 
Critical integer variance inequality (not a continuous approximation):
  z+v ≥ θ.
Indeed Σ(uα−u)^2 = (1/M)Σ_{i<j}(u_i−u_j)^2 ≥ (1/M)Σ_j(u_j−u1)^2 ≥ (1/M)Σ_j(u_j−u1)=u−u1, since any integer a has a²≥a. Divide r and add z. If u−u1 negative still valid.
 
A>0: if A≤0, row X≤Bδ≤d/m ⇒ θ≥x−1/(Mm), and image Y≤0 ⇒ θ≤1/[M(1−x)], contradict extra strict gate. Thus 0<θ<1. With r≤m, image yields
  M m θ(x−θ) ≥ z+v+(m−r)A≥0,
so θ≤x. Additionally r θ=u≤d. We do not assume lower θ≥1/[M(1−x)] (may slightly fail now).
 
## 3. Exact two-case nonnegative F proof
 
Case d≥mθ. Rewrite incidence bound exactly
  F = M(x−θ)(d−mθ)+(m−r)A−Bδ+z+v.
Image inequality above gives
  M(x−θ)(d−mθ) ≥ [z+v+(m−r)A](d−mθ)/(mθ).
Thus F≥[z+v+(m−r)A] d/(mθ)−Bδ ≥ d/m−δ/m≥0 by integer variance z+v≥θ. All denominators positive.
 
Case d<mθ. Let T=M(1−x). Since r≤d/θ,
  F=(Tθ−1)(m−d/θ)+(d/θ−r)A−Bδ+z+v
exact algebra. If Tθ≥1, first two terms≥0, z+v≥θ>d/m≥Bδ gives F>0. If Tθ<1, row inequality and identity
  X−(d/θ)A=(d/θ)(1−Tθ)
give
  (d/θ)(1−Tθ)≤Bδ−v−(d/θ−r)A.
Multiply by (m θ/d−1)>0 and substitute into negative first term:
  F≥ z+(mθ/d)[v+(d/θ−r)A−Bδ].
Since mθ/d>1,z≥0, z+(mθ/d)v≥z+v≥θ; other A term nonnegative; (m θ/d)Bδ=δ θ/d≤θ. Thus F≥0. Both cases exact, no numerical estimates. 
 
This proves every feasible incidence stratum strict codim after projectivization. Finite r/uα ranks, generic L tuple no polynomial kernel. Principal part evaluation equivalence actual Cauchy vectors from prior yields independent tensor sum as stated. Single added simple fiber interpretation §1 exact: identify marker target (igoplus_alpha L_alpha^*⊗D), original owner map image dimension mn. Coker dual H consists of principal-part coefficient arrays in (igoplus L_alpha⊗D^*) in sum-evaluation kernel. Added pure base g=e1,w means H annihilation iff each coefficient of mode1 lies in L_1∩w^⊥. Generic L_1 and generic w produce generic such lowered subspace, independent other modes (dominant incidence), whose kernel zero by theorem. Thus H→D^* evaluation injective, fills δ coker.
 
## 4. Honest reserve-coupling consequence and remaining gap
 
Potential apply when physical split into marker and reserve has exact residual mismatch δ∈[1,d]. If true reserve mixed map expected before and after omitting ONE actual simple reserve radial label, and reserve currently superabundant by δ, removing that label's full last-axis fiber crosses independent sign because d≥δ. Thus true reserve relation kernel K dimension δ projects injectively to its coefficient space D at this one simple radial label j (any relation with zero j coefficient would survive into independent rank after omission). Move that actual mark's B factor into marker direction w_j; first-order rank transfer from reserve to marker on relation r uses its actual coefficient v_j(r)∈D and actual core y_j, reads marker coker H by H(y_j)(w_j⊗v_j(r)). This is exact physical derivative of the simple radial fiber, no arbitrary supplied vector. 
Standalone one-mode decrement proves marker H→D^* via pure evaluation y_j,w_j injective generic (g eval e1 specialization, then generic a), so produces a δ-plane in D*. But K's actual coefficient image V⊂D of dim δ may pair degenerately with it. Need genuine transversality for this actual V, given same owner original tuple/last z; cannot infer from two separate injectivities or generic L parameter without proof. Also reserve mixed rank before/after omission itself needs exact prior scope. Thus no claim full extreme AOP closure. This is a sharp next physical bridge target.
