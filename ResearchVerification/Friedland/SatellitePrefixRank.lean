import ResearchVerification.Friedland.SatelliteJetLift
import ResearchVerification.Friedland.SatelliteJetTemplates

/-! Rank preservation and simultaneous specialization for the finite
tiles of uniform-satellite-overmark/PROOF.md, sections 3--4.
This handles nonsaturated prefixes, not just the full-row-rank case.
Each witness uses one common polynomial parameter space. -/

namespace ResearchVerification.Friedland.SatellitePrefixRank

open MvPolynomial
open scoped BigOperators

/-- The number of actual independent columns equals the matrix rank. -/
theorem rank_of_injective {I U : Type} [Fintype I] [Fintype U]
    (A : Matrix I U ℂ) (h : Function.Injective A.mulVec) :
    A.rank = Fintype.card U := by
  have H : LinearIndependent ℂ A.transpose.row :=
    Matrix.mulVec_injective_iff.mp h
  have hr := H.rank_matrix
  rwa [Matrix.rank_transpose] at hr

/-- A single specialization with independent columns supplies a
nonzero polynomial whose nonvanishing preserves their independence.
The chosen left inverse is constant, and the determinant is of an
actual square product on the column index set. -/
theorem injectivity_polynomial {I U P : Type} [Fintype I] [Fintype U]
    (M : Matrix I U (MvPolynomial P ℂ)) (x₀ : P → ℂ)
    (h₀ : Function.Injective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial P ℂ, Q ≠ 0 ∧ ∀ x : P → ℂ,
      eval x Q ≠ 0 → Function.Injective (M.map (eval x)).mulVec := by
  classical
  let A := M.map (eval x₀)
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h₀)
  let B := LinearMap.toMatrix' g
  have hBA : B*A=1 := by
    calc
      _ = LinearMap.toMatrix' (g.comp (Matrix.toLin' A)) := by
        rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin']
        rfl
      _ = _ := by rw [hg,LinearMap.toMatrix'_id]
  let D := B.map (MvPolynomial.C : ℂ →+* MvPolynomial P ℂ)*M
  have hEval (x : P → ℂ) : eval x D.det=(B*M.map (eval x)).det := by
    have hconst : (B.map (MvPolynomial.C : ℂ →+* MvPolynomial P ℂ)).map
        (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show D=_ from rfl,
      Matrix.map_mul,hconst]
  have hvalue : eval x₀ D.det=1 := by rw [hEval,← show A=M.map (eval x₀) from rfl,hBA,Matrix.det_one]
  refine ⟨D.det,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [hEval] at hx
    have hi : Function.Injective (B*M.map (eval x)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro v w h
    apply hi
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h]

/-- Arbitrarily many different local independent-column requirements
can be enforced at the same point. Their witness specializations
are allowed to differ; the polynomial variables are not. -/
theorem common_injective {K P : Type} [Fintype K]
    (I U : K → Type) [∀ k,Fintype (I k)] [∀ k,Fintype (U k)]
    (M : ∀ k,Matrix (I k) (U k) (MvPolynomial P ℂ))
    (h : ∀ k,∃ x : P → ℂ,Function.Injective ((M k).map (eval x)).mulVec) :
    ∃ x : P → ℂ,∀ k,Function.Injective ((M k).map (eval x)).mulVec := by
  classical
  choose x hx using h
  choose Q hQ hgood using fun k => injectivity_polynomial (M k) (x k) (hx k)
  have hprod : (∏ k,Q k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => hQ k)
  have he : ∃ v : P → ℂ,eval v (∏ k,Q k) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro v
    rw [hn v,map_zero]
  obtain ⟨v,hv⟩ := he
  have H : (∏ k,eval v (Q k)) ≠ 0 := by simpa only [map_prod] using hv
  exact ⟨v,fun k => hgood k v
    (Finset.prod_ne_zero_iff.mp H k (Finset.mem_univ k))⟩

/-- Unlike the full-row-rank jet lift, this theorem preserves an
arbitrary independent family of columns, possibly a proper prefix.
The identity is checked for the actual polynomial column combinations. -/
theorem jet_rank_polynomial {I U V P : Type}
    [Fintype I] [Fintype U] [Fintype V]
    (M : Matrix I U (MvPolynomial P ℂ))
    (L : Matrix U V (MvPolynomial P ℂ))
    (N : Matrix I V (MvPolynomial P ℂ))
    (d : MvPolynomial P ℂ) (hd : d ≠ 0)
    (hML : M*L=d • N) (x₀ : P → ℂ)
    (hi : Function.Injective (N.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial P ℂ,Q ≠ 0 ∧ ∀ x : P → ℂ,
      eval x Q ≠ 0 → Fintype.card V ≤ (M.map (eval x)).rank := by
  obtain ⟨Q,hQ,hgood⟩ := injectivity_polynomial N x₀ hi
  refine ⟨Q*d,mul_ne_zero hQ hd,?_⟩
  intro x hx
  rw [map_mul] at hx
  have hNx := hgood x (mul_ne_zero_iff.mp hx).1
  have hdx := (mul_ne_zero_iff.mp hx).2
  let A := M.map (eval x)
  let B := L.map (eval x)
  let C₀ := N.map (eval x)
  have hEq : A*B=eval x d • C₀ := by
    ext i j
    have H := congrArg (fun W : Matrix I V (MvPolynomial P ℂ) =>
      eval x (W i j)) hML
    simpa [A,B,C₀,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul] using H
  have hAB : Function.Injective (A*B).mulVec := by
    intro v w h
    apply hNx
    rw [hEq,Matrix.smul_mulVec,Matrix.smul_mulVec] at h
    funext i
    have H := congrFun h i
    change eval x d*C₀.mulVec v i=eval x d*C₀.mulVec w i at H
    exact mul_left_cancel₀ hdx H
  have hr := rank_of_injective (A*B) hAB
  exact hr.symm.le.trans (Matrix.rank_mul_le_left A B)

/-- The selected jet rank condition is a genuine nonempty
polynomial open condition, so different external prefixes can use
one common perturbation parameter. -/
theorem selected_jet_polynomial {I U V S : Type}
    [Fintype I] [Fintype U] [Fintype V] [Fintype S]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ)
    (hW : A*W=0) (sel : S → U ⊕ V)
    (hi : Function.Injective
      (((SatelliteJetLift.augmented A B D W).submatrix id sel).map
        (eval (fun _ => (0:ℂ)))).mulVec) :
    ∃ Q : SatelliteJetLift.Poly,Q ≠ 0 ∧ ∀ e : ℂ,
      eval (fun _ => e) Q ≠ 0 →
      e ≠ 0 ∧ Fintype.card S ≤
        ((SatelliteJetLift.quadratic A B D).map (eval (fun _ => e))).rank := by
  let M := SatelliteJetLift.quadratic A B D
  let L := (SatelliteJetLift.coefficients W).submatrix id sel
  let N := (SatelliteJetLift.augmented A B D W).submatrix id sel
  have heq : M*L=(X () : SatelliteJetLift.Poly) • N := by
    apply Matrix.ext
    intro i j
    exact congrFun₂ (SatelliteJetLift.dependency_identity A B D W hW) i (sel j)
  obtain ⟨Q,hQ,hgood⟩ := jet_rank_polynomial M L N
    (X () : SatelliteJetLift.Poly) (X_ne_zero ()) heq (fun _ => 0) hi
  refine ⟨Q*(X () : SatelliteJetLift.Poly),mul_ne_zero hQ (X_ne_zero ()),?_⟩
  intro e he
  rw [map_mul,eval_X] at he
  exact ⟨(mul_ne_zero_iff.mp he).2,hgood (fun _ => e) (mul_ne_zero_iff.mp he).1⟩

/-- In the quadratic case the denominator is the actual perturbation
parameter. The selected augmented columns can be any subset, so the
rank lower bound does not require saturation. -/
theorem selected_jet_rank {I U V S : Type}
    [Fintype I] [Fintype U] [Fintype V] [Fintype S]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ)
    (hW : A*W=0) (sel : S → U ⊕ V)
    (hi : Function.Injective
      (((SatelliteJetLift.augmented A B D W).submatrix id sel).map
        (eval (fun _ => (0:ℂ)))).mulVec) :
    ∃ e : ℂ,e ≠ 0 ∧ Fintype.card S ≤
      ((SatelliteJetLift.quadratic A B D).map (eval (fun _ => e))).rank := by
  let M := SatelliteJetLift.quadratic A B D
  let L := (SatelliteJetLift.coefficients W).submatrix id sel
  let N := (SatelliteJetLift.augmented A B D W).submatrix id sel
  have heq : M*L=(X () : SatelliteJetLift.Poly) • N := by
    apply Matrix.ext
    intro i j
    exact congrFun₂ (SatelliteJetLift.dependency_identity A B D W hW) i (sel j)
  obtain ⟨Q,hQ,hgood⟩ := jet_rank_polynomial M L N
    (X () : SatelliteJetLift.Poly) (X_ne_zero ()) heq (fun _ => 0) hi
  have hprod : Q*(X () : SatelliteJetLift.Poly) ≠ 0 := mul_ne_zero hQ (X_ne_zero ())
  have hex : ∃ v : Unit → ℂ,eval v (Q*(X () : SatelliteJetLift.Poly)) ≠ 0 := by
    by_contra! H
    apply hprod
    apply MvPolynomial.funext
    intro v
    rw [H v,map_zero]
  obtain ⟨v,hv⟩ := hex
  rw [map_mul,eval_X] at hv
  have hc : v=(fun _ => v ()) := by funext i; cases i; rfl
  refine ⟨v (), (mul_ne_zero_iff.mp hv).2,?_⟩
  rw [← hc]
  exact hgood v (mul_ne_zero_iff.mp hv).1

#print axioms injectivity_polynomial
#print axioms common_injective
#print axioms jet_rank_polynomial
#print axioms selected_jet_rank

end ResearchVerification.Friedland.SatellitePrefixRank
