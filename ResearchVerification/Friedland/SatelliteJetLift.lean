import ResearchVerification.Friedland.CommonBorderGlue

/-! The actual first-order specialization argument used in
uniform-satellite-overmark/PROOF.md. A fixed dependency at epsilon=0
produces a new column by division by epsilon. A nonzero minor of
the augmented system at zero is a genuine nonzero minor witness at
a nonzero epsilon. This formalizes the paper's perturbation step,
without assuming any new directions are independent. -/

namespace ResearchVerification.Friedland.SatelliteJetLift

open MvPolynomial GroupedCollisionGlue
open scoped BigOperators

abbrev Poly := MvPolynomial Unit ℂ

noncomputable def quadratic {I U : Type}
    (A B D : Matrix I U ℂ) : Matrix I U Poly :=
  fun i j => MvPolynomial.C (A i j)+(X () : Poly)*MvPolynomial.C (B i j)+
    (X () : Poly)^2*MvPolynomial.C (D i j)

noncomputable def augmented {I U V : Type} [Fintype U]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ) :
    Matrix I (U ⊕ V) Poly :=
  fun i j => match j with
    | .inl u => quadratic A B D i u
    | .inr v => MvPolynomial.C ((B*W) i v)+(X () : Poly)*MvPolynomial.C ((D*W) i v)

noncomputable def coefficients {U V : Type}
    (W : Matrix U V ℂ) : Matrix U (U ⊕ V) Poly := by
  classical
  exact fun i j => match j with
    | .inl u => if i=u then (X () : Poly) else 0
    | .inr v => MvPolynomial.C (W i v)

/-- This is an exact polynomial equality, not a limiting estimate.
The entire old constant term of the dependency is zero. -/
theorem dependency_identity {I U V : Type} [Fintype U]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ) (hW : A*W=0) :
    quadratic A B D*coefficients W = (X () : Poly) • augmented A B D W := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  rcases j with j|j
  · change (∑ k,quadratic A B D i k*(if k=j then (X () : Poly) else 0))=
      (X () : Poly)*quadratic A B D i j
    simp [mul_comm]
  · change (∑ k,quadratic A B D i k*MvPolynomial.C (W k j))=
      (X () : Poly)*(MvPolynomial.C ((B*W) i j)+(X () : Poly)*MvPolynomial.C ((D*W) i j))
    have hsum (M : Matrix I U ℂ) :
        (∑ k,(MvPolynomial.C (M i k) : Poly)*MvPolynomial.C (W k j))=
          (MvPolynomial.C ((M*W) i j) : Poly) := by
      simp only [Matrix.mul_apply,map_sum,map_mul]
    calc
      _ = (∑ k,MvPolynomial.C (A i k)*MvPolynomial.C (W k j))+
          (X () : Poly)*(∑ k,MvPolynomial.C (B i k)*MvPolynomial.C (W k j))+
          (X () : Poly)^2*(∑ k,MvPolynomial.C (D i k)*MvPolynomial.C (W k j)) := by
        simp only [quadratic,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [hsum,hsum,hsum,hW]; simp; ring

/-- A nonzero minor at the jet specialization gives surjectivity at
some genuine nonzero epsilon, with no appeal to an unformalized
geometric continuity claim. -/
theorem lift {I U V : Type} [Fintype I] [DecidableEq I]
    [Fintype U] [Fintype V] (M : Matrix I U Poly)
    (L : Matrix U V Poly) (N : Matrix I V Poly)
    (hML : M*L = (X () : Poly) • N)
    (hzero : Function.Surjective (N.map (eval (fun _ => (0:ℂ)))).mulVec) :
    ∃ e : ℂ,e ≠ 0 ∧ Function.Surjective (M.map (eval (fun _ => e))).mulVec := by
  obtain ⟨Q,hQ,hgood⟩ := CommonBorderGlue.surjectivity_polynomial N
    (fun _ => 0) hzero
  have hn : Q*(X () : Poly) ≠ 0 := mul_ne_zero hQ (X_ne_zero ())
  have hex : ∃ p : Unit → ℂ,eval p (Q*(X () : Poly)) ≠ 0 := by
    by_contra! h
    apply hn
    apply MvPolynomial.funext
    intro p
    rw [h p,map_zero]
  obtain ⟨p,hp⟩ := hex
  rw [map_mul,eval_X] at hp
  have hqe := (mul_ne_zero_iff.mp hp).1
  have he := (mul_ne_zero_iff.mp hp).2
  have hpconst : p=(fun _ => p ()) := by funext x; cases x; rfl
  have hN := hgood p hqe
  let A := M.map (eval p)
  let B := L.map (eval p)
  let D := N.map (eval p)
  have H : A*B=p () • D := by
    ext i j
    have h := congrArg (fun M : Matrix I V Poly => eval p (M i j)) hML
    change eval p ((M*L) i j)=eval p (((X () : Poly) • N) i j) at h
    simpa [A,B,D,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,eval_X] using h
  refine ⟨p (),he,?_⟩
  rw [← hpconst]
  intro y
  obtain ⟨v,hv⟩ := hN ((p ())⁻¹ • y)
  refine ⟨B.mulVec v,?_⟩
  change A.mulVec (B.mulVec v)=y
  rw [Matrix.mulVec_mulVec,H,Matrix.smul_mulVec,hv,smul_smul,mul_inv_cancel₀ he,one_smul]

/-- The augmented columns at zero are precisely the old columns
and the derivative combinations, as used by the finite templates. -/
theorem augmented_zero {I U V : Type} [Fintype U]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ) :
    (augmented A B D W).map (eval (fun _ => (0:ℂ))) =
      Matrix.of (fun i (j : U ⊕ V) => j.elim (A i) ((B*W) i)) := by
  ext i j
  cases j <;> simp [augmented,quadratic,Matrix.map_apply]

theorem actual_quadratic_witness {I U V : Type} [Fintype I] [DecidableEq I]
    [Fintype U] [Fintype V]
    (A B D : Matrix I U ℂ) (W : Matrix U V ℂ)
    (hW : A*W=0)
    (hspan : Function.Surjective
      (Matrix.of (fun i (j : U ⊕ V) => j.elim (A i) ((B*W) i))).mulVec) :
    ∃ e : ℂ,e ≠ 0 ∧
      Function.Surjective ((quadratic A B D).map (eval (fun _ => e))).mulVec := by
  apply lift (quadratic A B D) (coefficients W) (augmented A B D W)
    (dependency_identity A B D W hW)
  rw [augmented_zero]
  exact hspan

section Tangent

variable {I J C R : Type} [DecidableEq I] [DecidableEq J] [DecidableEq C]

/-- First derivative of all three actual tangent arms when the two
long factors are perturbed linearly. -/
def derivative (x : R → I → ℂ) (y : R → J → ℂ) (z : R → C → ℂ)
    (dy : R → J → ℂ) (dz : R → C → ℂ) :
    Matrix (I × J × C) (R × (I ⊕ (J ⊕ C))) ℂ :=
  fun q (t,d) => match d with
    | .inl i => if i=q.1 then dy t q.2.1*z t q.2.2+y t q.2.1*dz t q.2.2 else 0
    | .inr (.inl j) => if j=q.2.1 then x t q.1*dz t q.2.2 else 0
    | .inr (.inr k) => if k=q.2.2 then x t q.1*dy t q.2.1 else 0

def secondDerivative (dy : R → J → ℂ) (dz : R → C → ℂ) :
    Matrix (I × J × C) (R × (I ⊕ (J ⊕ C))) ℂ :=
  fun q (t,d) => match d with
    | .inl i => if i=q.1 then dy t q.2.1*dz t q.2.2 else 0
    | .inr _ => 0

/-- Exact identification of the polynomial perturbation with the
literal original tangent matrix at every scalar epsilon. -/
theorem actual_tangent (x : R → I → ℂ) (y : R → J → ℂ) (z : R → C → ℂ)
    (dy : R → J → ℂ) (dz : R → C → ℂ) (e : ℂ) :
    (quadratic (tangent x y z) (derivative x y z dy dz)
        (secondDerivative (I:=I) dy dz)).map (eval (fun _ => e)) =
      tangent x (fun t j => y t j+e*dy t j) (fun t k => z t k+e*dz t k) := by
  ext q col
  rcases col with ⟨t,i|j|k⟩
  · by_cases h : i=q.1
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]; ring
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]
  · by_cases h : j=q.2.1
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]; ring
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]
  · by_cases h : k=q.2.2
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]; ring
    · simp [Matrix.map_apply,quadratic,tangent,derivative,secondDerivative,h]

end Tangent

#print axioms dependency_identity
#print axioms lift
#print axioms actual_tangent
#print axioms actual_quadratic_witness

end ResearchVerification.Friedland.SatelliteJetLift
