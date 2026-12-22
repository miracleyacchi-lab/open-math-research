import X2ActualTargetCoefficient1419
import X2CotypeTargetAction1419

namespace RectangularH3.X2
open Matrix

variable {K N V₁ V₂ V₃ C₁ C₂ C₃ : Type*} [Field K]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [Fintype C₁] [Fintype C₂] [Fintype C₃]
  [DecidableEq C₁] [DecidableEq C₂] [DecidableEq C₃]

local notation "F" => (C₁ ⊕ C₂ ⊕ C₃)

/-- Exact entry of an original physical owner matrix into the three-bank
cofactor chart, with coefficients on the prescribed actual target generators.
The source uses the input labels verbatim. -/
theorem x2_cotype_actual_admit1419
    (Nxt : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K)
    (S : Matrix F F K) (hS : S.det ≠ 0) (J : Matrix N F K)
    (hN : ∀ j : C₁, J.mulVec (S.col (Sum.inl j)) ∈ LinearMap.range Nxt.mulVecLin)
    (hO : ∀ j : C₂,
      J.mulVec (S.col (Sum.inr (Sum.inl j))) ∈ LinearMap.range Out.mulVecLin)
    (hU : ∀ j : C₃,
      J.mulVec (S.col (Sum.inr (Sum.inr j))) ∈ LinearMap.range Own.mulVecLin) :
    ∃ (X : Matrix V₁ C₁ K) (Y : Matrix V₂ C₂ K) (Z : Matrix V₃ C₃ K),
      cotypeTarget1419 Nxt Out Own X Y Z * S.adjugate = J := by
  obtain ⟨X,hX,hJ⟩ := x2_actual_bank_coefficient1419 S hS J Nxt Sum.inl hN
  obtain ⟨Y,hY,_⟩ := x2_actual_bank_coefficient1419 S hS J Out (Sum.inr ∘ Sum.inl) hO
  obtain ⟨Z,hZ,_⟩ := x2_actual_bank_coefficient1419 S hS J Own (Sum.inr ∘ Sum.inr) hU
  refine ⟨X,Y,Z,?_⟩
  have ht : cotypeTarget1419 Nxt Out Own X Y Z = S.det⁻¹ • (J*S) := by
    unfold cotypeTarget1419
    rw [hX,hY,hZ]
    ext i j
    rcases j with (j|(j|j)) <;> rfl
  rw [ht,hJ]

/-- Admissible actual banks need no change when all owner coefficient labels
are permuted, including the case in which noneligible labels are fixed by π.
This statement keeps the same actual target banks across both witnesses. -/
theorem x2_cotype_actual_admit_relabel1419
    (Nxt : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K)
    (S : Matrix F F K) (hS : S.det ≠ 0) (J : Matrix N F K)
    (hN : ∀ j : C₁, J.mulVec (S.col (Sum.inl j)) ∈ LinearMap.range Nxt.mulVecLin)
    (hO : ∀ j : C₂,
      J.mulVec (S.col (Sum.inr (Sum.inl j))) ∈ LinearMap.range Out.mulVecLin)
    (hU : ∀ j : C₃,
      J.mulVec (S.col (Sum.inr (Sum.inr j))) ∈ LinearMap.range Own.mulVecLin)
    (π : Equiv.Perm F) :
    ∃ (X : Matrix V₁ C₁ K) (Y : Matrix V₂ C₂ K) (Z : Matrix V₃ C₃ K),
      cotypeTarget1419 Nxt Out Own X Y Z * (S.submatrix π.symm id).adjugate =
        J.submatrix id π.symm := by
  obtain ⟨X,Y,Z,hT⟩ := x2_cotype_actual_admit1419 Nxt Out Own S hS J hN hO hU
  obtain ⟨_,h⟩ := cotype_target_eligible_action1419 Nxt Out Own X Y Z S π
  rw [hT] at h
  exact ⟨_,_,_,h⟩

#print axioms x2_cotype_actual_admit1419
#print axioms x2_cotype_actual_admit_relabel1419
end RectangularH3.X2
