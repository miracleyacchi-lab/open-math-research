import X2CotypeBasicSlopeClear1419
import X2CotypeFullOutSource1444
import X2CotypeTargetAction1419

namespace RectangularH3.X2
open Matrix

variable {K B T N A D U E V₁ V₂ V₃ : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]

local notation "F" => (B ⊕ T)

def cotypeBasicLift1444 (W : Matrix B A K) : Matrix F A K :=
  fun i j => Sum.elim (fun b => W b j) (fun _ => 0) i

/-- One chart with the original basic-slope numerator, fixed actual target
banks, and cofactor readback. Source column-block addresses are independent of
physical coefficient labels; the equivalence e fixes their placement. -/
theorem x2_cotype_full_out_orbit1444
    (s : B → K) (anchor : K) (hs : ∀ i, s i ≠ anchor)
    (W : Matrix B A K) (WP : Matrix A D K) (RO : Matrix F U K) (R : Matrix F E K)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Next : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K)
    (X : Matrix V₁ A K) (Y : Matrix V₂ (D ⊕ U) K) (Z : Matrix V₃ E K)
    (π : Equiv.Perm B) :
    let a := Equiv.sumCongr π (Equiv.refl T)
    let P := (1 : Matrix F F K).submatrix a.symm id
    let S := (cotypeFullOutSource1444 (cotypeBasicLift1444 W) WP
        (cotypeBasicCleared1419 s anchor) RO R).submatrix id e
    let S' := (cotypeFullOutSource1444 (cotypeBasicLift1444 (W.submatrix π.symm id)) WP
        (cotypeBasicCleared1419 (s ∘ π.symm) anchor) (RO.submatrix a.symm id) (R.submatrix a.symm id)).submatrix id e
    let J := (cotypeTarget1419 Next Out Own X Y Z).submatrix id e * S.adjugate
    let J' := (cotypeTarget1419 Next Out Own (P.det⁻¹ • X)
        (P.det⁻¹ • Y) (P.det⁻¹ • Z)).submatrix id e * S'.adjugate
    S' = S.submatrix a.symm id ∧
      (S.det ≠ 0 → S'.det ≠ 0) ∧
      J' = J.submatrix id a.symm := by
  intro a P S S' J J'
  have hw : cotypeBasicLift1444 (T:=T) (W.submatrix π.symm id) =
      (cotypeBasicLift1444 W).submatrix a.symm id := by
    ext i j
    cases i <;> rfl
  have hS : S' = S.submatrix a.symm id := by
    change (cotypeFullOutSource1444 _ _ _ _ _).submatrix id e = _
    rw [hw,x2_cotype_basic_cleared_action1419 s anchor hs]
    rw [x2_full_out_source_action1444 (cotypeBasicLift1444 W) WP _ RO R a]
    rfl
  let T₀ : Matrix N F K := (cotypeTarget1419 Next Out Own X Y Z).submatrix id e
  obtain ⟨hp,hj⟩ := owner_cofactor_label_action1328 S T₀ a
  refine ⟨hS,fun hD => ?_,?_⟩
  · have hMul : S' = P*S := by
      rw [hS]
      change S.submatrix a.symm id = (1 : Matrix F F K).submatrix a.symm id * S
      rw [show (1 : Matrix F F K).submatrix a.symm id * S =
          ((1 : Matrix F F K)*S).submatrix a.symm id from
        Matrix.submatrix_mul_equiv (1 : Matrix F F K) S a.symm (Equiv.refl F) (id : F → F), Matrix.one_mul]
    rw [hMul,Matrix.det_mul]
    exact mul_ne_zero hp hD
  · have hscale :
        (cotypeTarget1419 Next Out Own (P.det⁻¹ • X) (P.det⁻¹ • Y) (P.det⁻¹ • Z)).submatrix id e =
          P.det⁻¹ • T₀ := by
      have ht : cotypeTarget1419 Next Out Own (P.det⁻¹ • X)
          (P.det⁻¹ • Y) (P.det⁻¹ • Z) =
          P.det⁻¹ • cotypeTarget1419 Next Out Own X Y Z := by
        unfold cotypeTarget1419
        rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul]
        ext i j
        rcases j with (j'|(j'|j')) <;> rfl
      rw [ht]
      rfl
    change (cotypeTarget1419 Next Out Own (P.det⁻¹ • X)
      (P.det⁻¹ • Y) (P.det⁻¹ • Z)).submatrix id e * S'.adjugate =
      (T₀ * S.adjugate).submatrix id a.symm
    rw [hscale,hS]
    exact hj

#print axioms x2_cotype_full_out_orbit1444
end RectangularH3.X2
