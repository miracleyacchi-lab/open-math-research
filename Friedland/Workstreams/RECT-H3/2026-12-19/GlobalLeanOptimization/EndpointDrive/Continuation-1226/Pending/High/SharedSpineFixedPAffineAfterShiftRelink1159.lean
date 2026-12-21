import SharedSpineFixedPAffineAllBatchesRelink1159
import SharedSpineFixedPCenterFramesRelink1159
import SharedSpineFixedPNumeratorDescentRelink1159

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial Module
variable {K B D : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Fintype D] [DecidableEq B]
variable {b₀ k f d : ℕ}

set_option maxHeartbeats 600000 in
/-- No separately assumed H-frame, pivot, common center, or simple spectrum:
derive them from the actual fixed-P shift rank/directness references. The one
value of x witnesses Q and all later rows in their original literal variables. -/
theorem normalAffine_actual_fixedP_after_shift
    {G : Type} [Fintype G]
    (batch : Fin k → B) (g : G → B) (hd : Fintype.card D = d)
    (P : Matrix D (Fin b₀) K) (A₁ : Matrix (Fin b₀) (Fin b₀) K)
    (lam : ∀ j, ActualBatchLabels batch (g j) → K)
    (hShift : ∀ j, ∃ A : Matrix (Fin b₀) (Fin b₀) K,
      (∀ i, Function.Injective (fixedPBatchPencil P (lam j i) A).mulVec) ∧
      Function.Injective (fixedPDirectnessMatrix P (lam j) A).mulVec)
    (Q : MvPolynomial (NormalFrameAffineVars b₀ k f d D) K) (hQ : Q ≠ 0) :
    ∃ x : NormalFrameAffineVars b₀ k f d D → K, eval x Q ≠ 0 ∧
      ∀ j, ∃ (A : Matrix (Fin b₀) (Fin b₀) K)
        (E : Matrix (Fin b₀) (ActualBatchCoreRows batch (g j) d) K),
        ((normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x) * E).det ≠ 0 ∧
        (normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x) * A +
          (normalAffineBatchTheta (b₀ := b₀) (f := f) batch (g j)).map (eval x) * P =
            Matrix.diagonal (fun u : ActualBatchCoreRows batch (g j) d => lam j u.1) *
              (normalAffineBatchZ (f := f) (D := D) batch (g j)).map (eval x) ∧
        (∀ i, Function.Injective (fixedPBatchPencil P (lam j i) A).mulVec) ∧
        Function.Injective (fixedPDirectnessMatrix P (lam j) A).mulVec ∧
        ∃ (μ : Fin b₀ → K) (v : Basis (Fin b₀) K (Fin b₀ → K)),
          Function.Injective μ ∧ ∀ i, (A - A₁) *ᵥ v i = μ i • v i := by
  classical
  choose S hsR hsD using hShift
  choose A₀ hRank hDir hSpec using fun j =>
    fixedP_admissible_center P (lam j) A₁ (S j) (hsR j) (hsD j)
  choose Z₀ Θ₀ E hPiv hEq using fun j => fixedP_center_frames hd P (lam j) (A₀ j) (hRank j) (hDir j)
  obtain ⟨x,hx,hAll⟩ := normalAffine_sameP_Q_safe_all_batches batch g P A₁ lam
    (fun j => Matrix.diagonal (fun u => lam j u.1)) A₀ E Z₀ Θ₀ hPiv hEq hRank hDir hSpec Q hQ
  refine ⟨x,hx,?_⟩
  intro j
  obtain ⟨Δ,A,hΔ,hn,hEq',hRank',hDir',hSpec'⟩ := hAll j
  obtain ⟨hr,hd',he⟩ := fixedP_descend_admissible_numerator P (lam j) A A₁ Δ hn hRank' hDir' hSpec'
  exact ⟨A,E j,hΔ ▸ hn,hEq',hr,hd',he⟩

#print axioms normalAffine_actual_fixedP_after_shift
end RectangularH3.SharedSpine
