# Cauchy marker exact partial additional fiber of prescribed last dimension
 
30 December 2026 JST. **Candidate mathematical extension, independent audit required.** Uses the exact standalone Cauchy marker rank theorem AOP-GenericCauchyMarkerTensorSubspaceRank-WronskiIncidence-BothSigns-20261230.md SHA256 95ba3ec06bda21b0f86ebc6cd1b172190e6cc40a50ac35d216c8e6f23b6818d6 and one-mode decrement AOP-CauchyMarker-OneModeDecrement-ActualSingleFiber-UniformVariance-Lemma.md SHA256 02c699aed442132e5bc660ed0c177a9721304c558ba2587214690b9bf27a8d78 (root independent PASS). Strengthens full simple fiber to any FIXED partial last subspace of exact dimension δ, by nested Wronski flag. Not uniform over subspaces chosen adaptively from same last parameters; physical integration still pending.

## 1. Exact statement
 
Ambient marker B dim m, M modes of equal L-dimensional independent generic Lα⊂B, actual owner eval a_{iα}, last z_i∈C^d, n≥d. Suppose
 δ=M L d−m n∈[1,d], x=L/m, Mx(1−x)>1,
 x−1/[M(1−x)]>1/(M m).
Given ANY FIXED subspace V⊂C^d dim δ, one additional actual simple radial fiber restricted to V, with generic core eval a_*∈C^M and marker vector w∈B^*, fills the entire old marker cokernel. More explicitly, in Cauchy tensor evaluation side, annihilator H of ordinary marker owner map dimension δ, additional equations (Σ_alpha a_{*,α} H_alpha(w)) vanishing on V imply H=0 generically. Here Hα has actual coefficients in Lα⊗(C^d)*, and pairing with w evaluates its marker factor. Thus true generic evaluation map on marker coker H→V* an isomorphism. Generic parameters include a_i,Z,Lα,a_*,w given fixed V. Not claiming for all V simultaneously with parameters fixed. 
 
Proof use Cauchy witness a_iα=(t_i−uα)^(-d), z_i=(1,t_i,...,t_i^{d−1}), a_*=e1. Identify Hα(w) polynomial of degree<d. Choose special V spanned by δ Taylor derivative evaluation vectors at u1 on polynomials degree<d (orders0..δ−1); independent Vandermonde/triangular derivatives. Additional constraints first δ Taylor coefficients of scalar w(H1 polynomial) vanish. This V is fixed once poles selected. For arbitrary fixed V dimδ, transform actual last coordinates by GL(d) mapping it to special V, preserving all rank; generic open follows. No inference if V depends adaptively on Z.
 
Multiply common pole denominator as earlier: H principal parts corresponds to polynomial vector G∈B⊗Pol_{<h}, h=Md−n=M c d/m+δ/m, c=m−L, ordinary jet order d at all uα in Lα, and first δ jet at u1 additionally in L1^-:=L1∩w⊥. Indeed numerator H1(t) is scalar unit times G(t) modulo (t−u1)^d, because evaluation zeros Q(t_i) disjoint poles and other denominator factors nonzero at u1. Scalar unit multiplication preserves first δ jet annihilation by w. Distinct u nodes, exact physical Cauchy parameters. Need show G=0 generic Lα,w.
 
## 2. Exact nested Wronski codimension
 
Rank-r nonzero G coefficient row space R⊂Pol_<h, r≤min(m,h). Ordinary order-d jet ranks uα, extra initial order-δ jet rank v at u1, v≤min(u1,δ), u1−v≤d−δ. Corresponding vanishing subspace dims r−uα, r−v. At each ordinary pole Wronski multiplicity ≥(r−uα)(d−uα) as prior. At u1 combined flags give extra multiplicity at least
 E_num=(u1−v)(δ−v).
Proof choose basis with strictly increasing t−u1 vanishing orders. First u1 indices have orders<d, of which first v orders<δ and next u1−v orders≥δ. Ordinary minimal sequence for first u1 =0..u1−1 (last r−u1≥d). Nested flag shifts required positions v..u1−1 by at least δ−v, independent of last r−u1 positions. Sum increase ≥(u1−v)(δ−v). Exact possible positions since u1−v≤d−δ. Vandermonde leading Wronskian order as prior. Distinct poles give cumulative multiplicities. Finite Wronski morphism proof unchanged. Thus row-space stratum dimension at most
 r(h−r)−Σ(r−uα)(d−uα)−E_num.
 
Image K⊂B rank r feasibility for generic Lα ordinary:
 Σ uα(c−r+uα) ≤ r(m−r)
as earlier. If v=u1, whole u1 jet image at pole1 lies in L1^- (generic L−1 plane determined by L1,w), hence stronger image necessary:
 Σ uα(c−r+uα)+u1 ≤ r(m−r)
from same Schubert incidence. This extra exactly ordinary one-mode decrement. For v<u1 ordinary bound sufficient (do not assume extra image codim).
 
For fixed G, all ordinary jet images inside Lα impose c Σ uα independent codim among generic Lα. Additional w annihilating first δ jet image of rank v imposes v extra codim among w⊂B* (if no such nonzero w, empty). Thus bad incidence dimension difference at most
 r(h−r)+m r−1−Σ[(r−uα)(d−uα)+c uα]−E_num−v.
Goal nonnegative corresponding deficit (without projective−1) for all feasible ranks.
 
## 3. Exact scalar proof
 
If v=u1, E_num=0, extra w annihilates all u1 jet image, and stronger image constraint above applies. This is exactly proven one-mode decrement proof (same variance), so no bad G.
 
Assume v<u1. Then ordinary rank integers and δ≥v imply
 E_num+v≥δ
(since u1−v≥1). Put u=average uα, θ=u/r, variance Ω=Σ(uα−u)^2/r≥0, E=E_num/r, Bδ=δ/m, A=M θ(1−θ)−1, T=M(1−x), X=M d(x−θ), Y=M cθ−m. Exact row/ordinary image inequalities (expand quadratics) become
 X≤r A+Bδ−Ω−E,
 Y≤r A−Ω.
Desired incidence deficit divided r exactly
 F = X+Y−r A−Bδ+Ω+E+v/r.
As previous, A≤0 would imply θ≥x−1/(Mm) and θ≤1/T, contradict strict gate, hence A>0 and 0<θ<1. Image with r≤m forces θ≤x. Also r≤d/θ since u≤d. Additional basic E+v/r≥δ/r≥Bδ.
 
Case d≥mθ: evaluate X+Y−r A at r=m, gives ≥M(x−θ)(d−mθ)≥0. Thus F≥0 by additional basic bound.
 
Case d<mθ, θ≥1/T: evaluate r=d/θ, gives X+Y−rA≥(Tθ−1)(m−d/θ)≥0, same.
 
Remaining case d<mθ, θ<1/T. Use row inequality and identity
 X−(d/θ)A=(d/θ)(1−Tθ)
to bound (d/θ)(1−Tθ)≤ Bδ−Ω−E−(d/θ−r)A.
Substitution into exact
 F=(Tθ−1)(m−d/θ)+(d/θ−r)A−Bδ+Ω+E+v/r
gives
 F≥ v/r + (mθ/d)[Ω+E+(d/θ−r)A−Bδ].
Set c'=mθ/d>1; use E≥(δ−v)/r from u1−v≥1, Ω≥0,(d/θ−r)A≥0. Then
 F≥ [ c' δ(1−r/m) − (c'−1) v ]/r ≥0.
Last inequality because r≤d/θ=m/c' ⇒ c'(1−r/m)≥c'−1, and v≤δ. All exact integer/rational inequalities.
 
Thus all feasible ranks give strict bad incidence smaller parameter dimension via projective−1, finitely many strata. No nonzero polynomial G, hence actual partial fiber on this V fills δ coker. Generic marker parameters at arbitrary fixed V by GL(d) as §1. No dimension approximations.
 
## 4. Scope for physical reserve transfer
 
If physical reserve true relation kernel projects injectively into coefficient space V⊂D of one actual simple radial label (dimδ), and marker parameters independently generic AFTER that V fixed, this lemma would establish exact desired nondegenerate pairing under moving that label into marker: rank δ of H→V* not just H→D*. However in actual common tuple reserve V and marker share owner last vectors Z and core evals, so may be correlated; theorem only gives generic open for fixed V with marker parameters varying, not uniform for arbitrary V conditional on fixed Z. Need actual common parameter proof or stronger uniform transversality; avoid false inference. No whole AOP or Lean closure.
