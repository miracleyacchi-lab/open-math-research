import CenteredSuccessor112

/-! One reverse-cyclic step in SPLIT_LADDER §4, using the actual
successor row matrix rather than an independently chosen quotient. -/
namespace RectangularH3.Centered
open Matrix
variable {ι : Type*} [Fintype ι]
variable {m s b k : ℕ} {p n : ι → ℕ}

/-- The candidate (Y₀) supplies the fixed projected coefficient
kernel. The solver's output preserves that exact kernel, adds
independent products jointly in the already populated slots, and
supplies the far rank for its own predecessor. -/
theorem reverse_actual_step113
    (Q : Matrix (Fin b) (Fin k) ℂ)
    (U : Matrix (Fin s) (Fin b) ℂ)
    (hU : Function.Surjective U.mulVec)
    (far : Packet.farRank (U * Q)) (sw : k ≤ s)
    (Y₀ : Matrix (Fin m) (Fin b) ℂ)
    (hY₀ : Function.Surjective Y₀.mulVec)
    (B : ∀ i, Matrix (Fin (p i)) (Fin k) ℂ)
    (hB : ∀ i, Function.Surjective (B i).mulVec)
    (cap : ∀ i, p i + n i ≤ k)
    (C : Matrix (Fin m) (Fin b) ℂ → ∀ i, Matrix (Fin (n i)) (Fin m) ℂ)
    (hC : ∀ F, (∀ v : Fin b → ℂ, vecMul v F = 0 ↔
        ∃ w : Fin s → ℂ, vecMul w U = v) →
      ∀ i, Function.Surjective (C (Y₀ * F) i).mulVec) :
    ∃ (F : Matrix (Fin b) (Fin b) ℂ) (Y : Matrix (Fin m) (Fin b) ℂ),
      (∀ v : Fin b → ℂ, vecMul v F = 0 ↔ ∃ w : Fin s → ℂ, vecMul w U = v) ∧
      Y * F = Y₀ * F ∧ Function.Surjective Y.mulVec ∧ Packet.farRank (Y * Q) ∧
      (∀ w : Fin m → ℂ, vecMul (vecMul w Y) F = 0 ↔
        vecMul (vecMul w Y₀) F = 0) ∧
      ∀ i, Function.Surjective (Packet.stackRows (B i) (C (Y * F) i * (Y * Q))).mulVec := by
  obtain ⟨F,hF,_,hker⟩ := successor_projector112 U hU
  obtain ⟨Y,hkeep,hraw,hfar,hslots⟩ :=
    Packet.strong_conditioned_slots B (C (Y₀ * F)) hB (hC F hker)
      cap Y₀ hY₀ U F Q hF (far sw)
  refine ⟨F,Y,hker,hkeep,hraw,hfar,successor_label_kernel112 Y Y₀ F hkeep,?_⟩
  simpa only [hkeep] using hslots

#print axioms reverse_actual_step113
end RectangularH3.Centered
