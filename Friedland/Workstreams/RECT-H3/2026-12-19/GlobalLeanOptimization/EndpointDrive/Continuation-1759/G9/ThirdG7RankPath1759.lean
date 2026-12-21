import ThirdG7ActualPrefixRoster1759

namespace RectangularH3.ThirdG9
open scoped BigOperators
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [Module.Finite K X]
variable {n : ℕ}

def g7OriginalCentreSpan (sel : Fin n → Prop) (f : Fin n → X) (j : ℕ) : Submodule K X :=
  Submodule.span K (Set.range fun a : G7BeforeCut sel j => f a.val)

noncomputable def g7OriginalRankIncrement (sel : Fin n → Prop) (f : Fin n → X)
    (j : ℕ) : ℕ := by
  classical
  exact if hj : j < n then
    @ite ℕ (∃ _ : sel ⟨j,hj⟩, f ⟨j,hj⟩ ∉ g7OriginalCentreSpan (K := K) sel f j)
      (Classical.propDecidable _) 1 0
    else 0

/-- Across the entire physical left (or right) centre roster, all independent
rank increments add without counting any old dependent centre twice.
This is a genuine finite prefix induction, including the empty prefix. -/
theorem g7_original_rank_path_sum (sel : Fin n → Prop) (f : Fin n → X)
    (k : ℕ) (hk : k ≤ n) :
    Module.finrank K (g7OriginalCentreSpan (K := K) sel f k) =
      ∑ j ∈ Finset.range k, g7OriginalRankIncrement (K := K) sel f j := by
  classical
  induction k with
  | zero =>
      have he : Set.range (fun a : G7BeforeCut sel 0 => f a.val) = ∅ :=
        Set.range_eq_empty_iff.mpr (g7_empty_prefix sel)
      rw [g7OriginalCentreSpan, he, Submodule.span_empty, finrank_bot,
        Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
      have hkn : k < n := by omega
      let j : Fin n := ⟨k,hkn⟩
      have hs := g7_actual_prefix_span_step (K := K) sel f j
      dsimp only at hs
      have hs' : Module.finrank K (g7OriginalCentreSpan (K := K) sel f (k+1)) =
          Module.finrank K (g7OriginalCentreSpan (K := K) sel f k) +
            g7OriginalRankIncrement (K := K) sel f k := by
        unfold g7OriginalRankIncrement
        rw [dif_pos hkn]
        exact hs
      rw [hs', ih (Nat.le_of_lt hkn), Finset.sum_range_succ]

/-- Terminal path accounting is the rank of the actual set of chosen
physical labels, not the count of all selected labels. -/
theorem g7_terminal_rank_path_sum (sel : Fin n → Prop) (f : Fin n → X) :
    Module.finrank K (Submodule.span K (Set.range fun a : {i : Fin n // sel i} => f a.val)) =
      ∑ j ∈ Finset.range n, g7OriginalRankIncrement (K := K) sel f j := by
  have hs : Set.range (fun a : {i : Fin n // sel i} => f a.val) =
      Set.range (fun a : G7BeforeCut sel n => f a.val) := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨⟨a.val,a.val.isLt,a.property⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨⟨a.val,a.property.2⟩,rfl⟩
  rw [hs]
  exact g7_original_rank_path_sum sel f n le_rfl

#print axioms g7_original_rank_path_sum
#print axioms g7_terminal_rank_path_sum
end RectangularH3.ThirdG9
