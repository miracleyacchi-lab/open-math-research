import SharedSpineActualOutsideMinorPolynomial
import SharedSpineActualCommonLocalAndOutside
import SharedSpineActualSchubertGuardPolynomial

namespace RectangularH3.SharedSpine.Literal
open Matrix MvPolynomial

/-- Apply the physical raw Schubert guard on the very same point as
the contact pivots, outside columns and free-normal guards. -/
theorem actual_selected_case3a_schubert_point
    {Z q I J p n t H : Type} [Fintype q] [Fintype I]
    [Fintype J] [Fintype t] [Fintype p] [Fintype H]
    {a b c r w : ℕ}
    (X : Fin r → Fin a → MvPolynomial Z ℂ)
    (Y : Fin r → Fin b → MvPolynomial Z ℂ)
    (Z₃ : Fin r → Fin c → MvPolynomial Z ℂ)
    (P : Matrix (RawIndex a b c) q (MvPolynomial Z ℂ))
    (ρ : I → Vel a b) (keep : Fin w ↪ Fin r)
    (outRows : {i : Fin r // i ∉ Set.range keep} → Fin w → Vel a b)
    (G : MvPolynomial (Z ⊕ q) ℂ) (hG : G ≠ 0)
    (s : J → Fin r)
    (erS : J → p ⊕ n ≃ MarkPairArm a b r) (ecS : J → p ⊕ t ≃ Fin a × Fin b)
    (C : Matrix H (Fin a × Fin b) ℂ)
    (Q : MvPolynomial (J × H × t) ℂ)
    (GS : MvPolynomial Z ℂ) (hGS : GS ≠ 0)
    (hFrame : ∀ v : Z → ℂ, eval v GS ≠ 0 →
      ∃ (A : J → Matrix (p ⊕ t) t ℂ),
      (∀ i, LinearMap.range (A i).mulVecLin =
        LinearMap.ker ((rawPairNormalConstraint (fun l j => eval v (X l j))
          (fun l j => eval v (Y l j)) (s i)).submatrix (erS i) (ecS i)).mulVecLin) ∧
      eval (fun t => (C.submatrix _root_.id (ecS t.1) * A t.1) t.2.1 t.2.2) Q ≠ 0)
    (hLocal : ∀ i : Fin r, ∃ (v : Z → ℂ) (u : q → ℂ),
      (actual_static_support_restriction (P.map (eval v) *ᵥ u)
        (fun j => eval v (X i j)) (fun j => eval v (Y i j)) ρ).rank = w)
    (hOut : ∀ i : {i : Fin r // i ∉ Set.range keep}, ∃ (v : Z → ℂ) (u : q → ℂ),
      Matrix.det (Matrix.of (fun k j : Fin w =>
        rawNormal (P.map (eval v) *ᵥ u) (fun l => eval v (Z₃ (keep j) l))
          (pairD (fun l => eval v (X i.val l)) (outRows i k).1
            (fun l => eval v (Y i.val l)) (outRows i k).2))) ≠ 0) :
    ∃ (v : Z → ℂ) (u : q → ℂ), eval (Sum.elim v u) G ≠ 0 ∧
      (∃ (A : J → Matrix (p ⊕ t) t ℂ),
        (∀ i, LinearMap.range (A i).mulVecLin =
          LinearMap.ker ((rawPairNormalConstraint (fun l j => eval v (X l j))
            (fun l j => eval v (Y l j)) (s i)).submatrix (erS i) (ecS i)).mulVecLin) ∧
        eval (fun t => (C.submatrix _root_.id (ecS t.1) * A t.1) t.2.1 t.2.2) Q ≠ 0) ∧
      (∀ i : Fin r, ∃ (n q' : Type) (_ : Fintype q') (er : Fin w ⊕ n ≃ I) (ec : Fin w ⊕ q' ≃ Fin c),
        ((actual_static_support_restriction (P.map (eval v) *ᵥ u)
          (fun j => eval v (X i j)) (fun j => eval v (Y i j)) ρ).submatrix
          (fun j => er (.inl j)) (fun j => ec (.inl j))).det ≠ 0) ∧
      ∀ i : {i : Fin r // i ∉ Set.range keep},
        Matrix.det (Matrix.of (fun k j : Fin w =>
          rawNormal (P.map (eval v) *ᵥ u) (fun l => eval v (Z₃ (keep j) l))
            (pairD (fun l => eval v (X i.val l)) (outRows i k).1
              (fun l => eval v (Y i.val l)) (outRows i k).2))) ≠ 0 := by
  classical
  let Qraw := MvPolynomial.rename (Sum.inl : Z → Z ⊕ q) GS
  have hQraw : Qraw ≠ 0 := by
    intro h
    apply hGS
    apply MvPolynomial.rename_injective (Sum.inl : Z → Z ⊕ q) Sum.inl_injective
    change Qraw = MvPolynomial.rename (Sum.inl : Z → Z ⊕ q) 0
    rw [h,map_zero]
  obtain ⟨v,u,hvu,hPiv,hO⟩ := actual_common_local_and_outside_in_normal_chart
    X Y Z₃ P ρ keep outRows (G*Qraw) (mul_ne_zero hG hQraw) hLocal hOut
  rw [map_mul] at hvu
  have hq := right_ne_zero_of_mul hvu
  dsimp only [Qraw] at hq
  rw [actual_free_normal_lift_raw_eval] at hq
  exact ⟨v,u,left_ne_zero_of_mul hvu,hFrame v hq,hPiv,hO⟩

#print axioms actual_selected_case3a_schubert_point
end RectangularH3.SharedSpine.Literal
