import SharedSpineFixedPAdmissibleCenter
import SharedSpineFixedPEigenbasisLight1159

namespace RectangularH3.SharedSpine
open Matrix Module
variable {K V D I : Type*} [Field K] [IsAlgClosed K]
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype I] [DecidableEq I]

/-- Descend the polynomial numerator's rank and spectrum to the literal pair
(P,A). The spectrum test itself stays denominator-free. -/
theorem fixedP_descend_admissible_numerator_light1159
    (P : Matrix D V K) (lam : I → K) (A B : Matrix V V K) (Δ : K) (hδ : Δ ≠ 0)
    (hr : ∀ i, Function.Injective (fixedPBatchPencil (Δ • P) (Δ * lam i) (Δ • A)).mulVec)
    (hd : Function.Injective (fixedPDirectnessMatrix (Δ • P) (Δ * lam ·) (Δ • A)).mulVec)
    (hs : ((Δ • A) - Δ • B).charpoly.Separable) :
    (∀ i, Function.Injective (fixedPBatchPencil P (lam i) A).mulVec) ∧
      Function.Injective (fixedPDirectnessMatrix P lam A).mulVec ∧
      ∃ (μ : V → K) (v : Basis V K (V → K)), Function.Injective μ ∧
        ∀ i, (A-B) *ᵥ v i = μ i • v i := by
  classical
  have hM (i : I) :
      fixedPBatchPencil (Δ • P) (Δ * lam i) (Δ • A) = Δ • fixedPBatchPencil P (lam i) A := by
    ext r j
    cases r
    · simp [fixedPBatchPencil, mul_sub, mul_assoc]
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i x y h
    apply hr i
    rw [hM, Matrix.smul_mulVec, Matrix.smul_mulVec, h]
  · rw [fixedPDirectnessMatrix_injective_iff] at hd ⊢
    intro n hp hsum
    apply hd n _ hsum
    intro i
    rw [hM, Matrix.transpose_smul, Matrix.smul_mulVec, hp, smul_zero]
  · obtain ⟨μ,v,hμ,hv⟩ := fixedP_simple_shift_eigenbasis_light1159 (Δ • A) (Δ • B) hs
    refine ⟨(Δ⁻¹ * μ ·), v, ?_, ?_⟩
    · intro i j h
      exact hμ (mul_left_cancel₀ (inv_ne_zero hδ) h)
    · intro i
      have h := congrArg (fun w : V → K => Δ⁻¹ • w) (hv i)
      simpa only [← smul_sub, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hδ,
        one_smul] using h

#print axioms fixedP_descend_admissible_numerator_light1159
end RectangularH3.SharedSpine
