import FortyEightOwnerLoss

/-! Mixed exit applied directly to cut forms and an evaluation code.
The remaining geometric inputs are explicit: supported-code trace,
outside evaluation (8), and the sum of column ranks from the incidence. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section

variable {K I : Type*} [Field K] [Infinite K] [Fintype I] {a b n : ℕ}
  (P C : Fin b → Submodule K (Dual K (Fin a → K)))

def cutSize (j : Fin b) : ℝ :=
  ((finrank K (P j) - finrank K (P j ⊓ C j : Submodule K (Dual K (Fin a → K))) : ℕ) : ℝ)

def cutRank (t : Fin n ↪ Fin b) : ℝ :=
  dimR (productSpace (fun i => (P (t i) ⊓ C (t i) : Submodule K (Dual K (Fin a → K)))))

def MixedData (owner : I → Fin b) (x : I → Fin a → K) (code : Submodule K (I → K))
    (n : ℕ) (Kmax Budget : ℝ) : Prop :=
  (∀ W : Submodule K (I → K), W ≤ code →
    Fintype.card I * (dimR W / dimR code) ≤ (codeSupport W).card) ∧
  OutsideEvaluation owner x (fun j => P j ⊓ C j) (cutSize P C) Kmax n ∧
  colRank (diagonals x (fun j => P j ⊓ C j)) code ≤ Budget

theorem actual_exit (owner : I → Fin b) (x : I → Fin a → K)
    (code : Submodule K (I → K)) {Kmax Budget scale B Bp : ℝ}
    (hb : 0 < b) (hC : 0 < dimR code) (hs : 0 < scale)
    (hB : 0 < B) (hp : 0 ≤ Bp) (hk : 0 ≤ Kmax) (hI : 0 < Fintype.card I)
    (hprod : ∀ t : Fin n ↪ Fin b, B - Bp * ∑ i, cutSize P C (t i) ≤ cutRank P C t)
    (htest : MixedTest n (distinctProb n b)
      (gain n b (Bp / B) B (∑ j, cutSize P C j) (Fintype.card I) / scale)
      (cost n b Kmax (∑ j, cutSize P C j) / scale)
      (dimR code / scale) (Budget / (b * dimR code)))
    (hg : MixedData P C owner x code n Kmax Budget) : False := by
  apply mixed_product_exit (diagonals x (fun j => P j ⊓ C j)) code (cutSize P C)
    (cutRank P C) hb hC hs hB hp hk (by exact_mod_cast hI)
    (fun _ => Nat.cast_nonneg _) rfl (fun _ => dimR_nonneg _) hprod htest hg.2.2
  intro W hw
  refine ⟨ownerMass owner (codeSupport W), fun _ => Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · rw [ownerMass_sum]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  · rw [ownerMass_sum]
    exact hg.1 W hw
  · rw [ownerMass_sum]
    exact supported_evaluation owner hg.2.1 W

#print axioms actual_exit
end
end RectangularH3.FortyEight
