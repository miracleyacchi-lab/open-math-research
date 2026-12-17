import ProjectiveRadialChart108
/-! Post-radial polynomial density is a consequence of pre-radial density
on exactly the same parameter set. No genericity at a new independently
sampled quotient is assumed. -/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false

variable {K H V W T : Type*} [Field K] [Infinite K] [Fintype W] [DecidableEq W]

theorem split_left_value (m : H ↪ T) (t : Retained m) :
    splitChart m (.inl t) = t.val := rfl

private def liftRadialRecord (m : H ↪ T) (e : H ⊕ V ≃ W) (z : V × Retained m → K) :
    W × T → K :=
  fun (w,t) => ((splitChart m).symm t).elim
    (fun r => (e.symm w).elim (fun _ => 0) (fun i => z (i,r)))
    (fun h => if w = e (.inl h) then 1 else 0)

private theorem liftRadialFrame (m : H ↪ T) (e : H ⊕ V ≃ W) (z : V × Retained m → K) :
    radialFrame m e (liftRadialRecord m e z) = 1 := by
  ext w i
  obtain ⟨s,rfl⟩ := e.surjective i
  cases s with
  | inl h =>
    have hh : (splitChart m).symm (m h) = .inr h :=
      (splitChart m).symm_apply_eq.mpr (split_right m h).symm
    simp [radialFrame,liftRadialRecord,hh,Matrix.one_apply]
  | inr j =>
    simp [radialFrame,Matrix.one_apply]

private theorem liftRadialValue (m : H ↪ T) (e : H ⊕ V ≃ W) (z : V × Retained m → K) :
    (fun (i,t) => radialRecord m e (liftRadialRecord m e z) i t) = z := by
  funext ⟨i,t⟩
  have ht : (splitChart m).symm t.val = .inl t :=
    (splitChart m).symm_apply_eq.mpr (split_left_value m t).symm
  simp [radialRecord,radialProjection,liftRadialFrame,Matrix.mul_apply,
    Matrix.one_apply,liftRadialRecord,ht]

private theorem evaluateRadialFrame (m : H ↪ T) (e : H ⊕ V ≃ W)
    (y : W × T → K) :
    (eval y).mapMatrix (radialFrame m e (X : W × T → MvPolynomial (W × T) K)) =
      radialFrame m e y := by
  ext w i
  obtain ⟨s,rfl⟩ := e.surjective i
  cases s with
  | inl h => simp [radialFrame]
  | inr j => simp [radialFrame,apply_ite]

private theorem evaluateRadialRecord (m : H ↪ T) (e : H ⊕ V ≃ W)
    (y : W × T → K) :
    (radialRecord m e (X : W × T → MvPolynomial (W × T) K)).map (eval y) =
      radialRecord m e y := by
  unfold radialRecord radialProjection
  rw [Matrix.map_mul]
  have hm : (((radialFrame m e (X : W × T → MvPolynomial (W × T) K)).adjugate).submatrix
      (fun v => e (.inr v)) id).map (eval y) =
      (radialFrame m e y).adjugate.submatrix (fun v => e (.inr v)) id := by
    have hd := RingHom.map_adjugate (eval y)
      (radialFrame m e (X : W × T → MvPolynomial (W × T) K))
    rw [evaluateRadialFrame] at hd
    exact congrArg (fun A : Matrix W W K => A.submatrix (fun v => e (.inr v)) id) hd
  rw [hm]
  congr 1
  ext w t
  simp

private def radialPullback (m : H ↪ T) (e : H ⊕ V ≃ W)
    (f : MvPolynomial (V × Retained m) K) : MvPolynomial (W × T) K :=
  (radialFrame m e X).det * bind₁ (fun (i,t) => radialRecord m e X i t) f

private theorem radialPullback_eval (m : H ↪ T) (e : H ⊕ V ≃ W)
    (f : MvPolynomial (V × Retained m) K) (y : W × T → K) :
    eval y (radialPullback m e f) = (radialFrame m e y).det *
      eval (fun (i,t) => radialRecord m e y i t) f := by
  rw [radialPullback,map_mul,RingHom.map_det,evaluateRadialFrame]
  congr 1
  change eval₂Hom (RingHom.id K) y (bind₁ (fun (i,t) => radialRecord m e X i t) f) = _
  rw [eval₂Hom_bind₁]
  have hv : (fun (p : V × Retained m) =>
      eval₂Hom (RingHom.id K) y (radialRecord m e X p.1 p.2)) =
      (fun (i,t) => radialRecord m e y i t) := by
    funext ⟨i,t⟩
    exact congrArg (fun M : Matrix V (Retained m) K => M i t) (evaluateRadialRecord m e y)
  rw [hv]
  rfl

/-- Any nonzero polynomial test on the genuine post-radial records can
be pulled back to a nonzero polynomial test before reduction. Its
nonvanishing also certifies the selected radial images are independent. -/
theorem radial_descent_dense (m : H ↪ T) (e : H ⊕ V ≃ W) (S : Set (W × T → K))
    (hS : ∀ f : MvPolynomial (W × T) K, f ≠ 0 → ∃ y ∈ S, eval y f ≠ 0)
    (f : MvPolynomial (V × Retained m) K) (hf : f ≠ 0) :
    ∃ y ∈ S, (radialFrame m e y).det ≠ 0 ∧
      eval (fun (i,t) => radialRecord m e y i t) f ≠ 0 := by
  have h : radialPullback m e f ≠ 0 := by
    intro hz
    apply hf
    apply MvPolynomial.funext
    intro z
    have h0 := radialPullback_eval m e f (liftRadialRecord m e z)
    rw [hz,map_zero,liftRadialFrame,Matrix.det_one,one_mul,liftRadialValue] at h0
    simpa using h0.symm
  obtain ⟨y,hy,hep⟩ := hS _ h
  rw [radialPullback_eval,mul_ne_zero_iff] at hep
  exact ⟨y,hy,hep⟩

#print axioms radial_descent_dense
end
end RectangularH3.Projective
