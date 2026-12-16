import FortyEightEvaluateCode

/-! The labels owned by a tuple are removed exactly once. The lower
bound is the evaluation statement (8), not an independence convention. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  {b n : ℕ} (owner : I → Fin b)

def ownerMass (s : Finset I) (j : Fin b) : ℝ :=
  (s.filter fun i => owner i = j).card

def outside (t : Fin n ↪ Fin b) (s : Finset I) : Finset I :=
  s.filter fun i => owner i ∉ Finset.univ.map t

theorem ownerMass_sum (s : Finset I) : ∑ j, ownerMass owner s j = s.card := by
  unfold ownerMass
  rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
  simp

theorem outside_card (t : Fin n ↪ Fin b) (s : Finset I) :
    ((outside owner t s).card : ℝ) = s.card - ∑ i, ownerMass owner s (t i) := by
  unfold ownerMass outside
  rw [eq_sub_iff_add_eq, ← Nat.cast_sum, ← Finset.sum_map (f :=
    fun j => (s.filter fun i => owner i = j).card) Finset.univ t,
    Finset.sum_card_fiberwise_eq_card_filter, add_comm, ← Nat.cast_add]
  rw [Finset.card_filter_add_card_filter_not]

def OutsideEvaluation (x : I → V)
    (F : Fin b → Submodule K (Dual K V)) (cuts : Fin b → ℝ) (Kmax : ℝ) (n : ℕ) : Prop :=
  ∀ t : Fin n ↪ Fin b, ∀ s : Finset I, (∀ i ∈ s, owner i ∉ Finset.univ.map t) →
    min (dimR (productSpace (fun j => F (t j))))
      ((s.card : ℝ) - Kmax * ∑ j, cuts (t j)) ≤
      dimR ((productSpace (fun j => F (t j))).map (evalSet x s))

variable [Fintype I] [Infinite K]

/-- Surviving-label evaluation gives the local estimate needed by
mixed_product_exit for every subcode simultaneously. -/
theorem supported_evaluation {x : I → V} {F : Fin b → Submodule K (Dual K V)}
    {cuts : Fin b → ℝ} {Kmax : ℝ}
    (he : OutsideEvaluation owner x F cuts Kmax n) (W : Submodule K (I → K))
    (t : Fin n ↪ Fin b) :
    min (dimR (productSpace (fun i => F (t i))))
      ((codeSupport W).card - (∑ i, ownerMass owner (codeSupport W) (t i)) -
        Kmax * ∑ i, cuts (t i)) ≤ tupleRank (diagonals x F) W t := by
  obtain ⟨w, hw, hn⟩ := exists_codeword W
  rw [← outside_card]
  exact (he t _ (fun _ hi => (Finset.mem_filter.mp hi).2)).trans
    (eval_le_tupleRank x F W t _ w hw fun i hi => hn i (Finset.mem_filter.mp hi).1)

#print axioms ownerMass_sum
#print axioms outside_card
#print axioms supported_evaluation
end
end RectangularH3.FortyEight
