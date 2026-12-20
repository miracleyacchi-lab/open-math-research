import CenteredConsecutiveTokens

namespace RectangularH3.Centered

/-- The physical selected-label predicate of the two nonempty-token runs;
the forcedBit is included exactly when it belongs to the secondary receiver. -/
def literalTokenRuns (f s m r : ℕ) (forcedBit : Bool) (j : ℕ) : Prop :=
  (forcedBit = true ∧ j < f) ∨
  (f+s ≤ j ∧ j < f+s+(m-r)) ∨
  (0 < r ∧ f+s+(m-r)+1 ≤ j ∧ j < f+s+m+1)

theorem literalTokenRuns_eq_pick {f s m r j : ℕ} (hr : r ≤ m)
    (forcedBit : Bool) :
    literalTokenRuns f s m r forcedBit j ↔
      (forcedBit = true ∧ j < f) ∨
      ∃ i : Fin m, j = f+i.val+s+(if m-r ≤ i.val then 1 else 0) := by
  unfold literalTokenRuns
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · obtain ⟨hl, hu⟩ := h
      refine Or.inr ⟨⟨j-(f+s), by omega⟩, ?_⟩
      have hh : ¬ m-r ≤ j-(f+s) := by omega
      simp only [hh, if_false]
      omega
    · obtain ⟨hpos, hl, hu⟩ := h
      refine Or.inr ⟨⟨j-(f+s+1), by omega⟩, ?_⟩
      have hh : m-r ≤ j-(f+s+1) := by omega
      simp only [hh, if_true]
      omega
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · have hib := i.isLt
      split at hi
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega))

/-- The two token runs fit in the available physical width, including the
one-position gap exactly when the remainder is positive. -/
theorem literalTokenRuns_fit {m n Δ : ℕ} (hmn : m ≤ n) (hΔ : Δ ≤ m*(n-m)) :
    Δ/m + m + (if 0 < Δ%m then 1 else 0) ≤ n := by
  by_cases hz : m = 0
  · subst m
    have h0 : Δ = 0 := by simpa using hΔ
    simp [h0]
  have hm : 0 < m := Nat.pos_of_ne_zero hz
  have hmod := Nat.div_add_mod Δ m
  have hq : Δ/m ≤ n-m := by
    apply Nat.le_of_mul_le_mul_left _ hm
    omega
  split
  · rename_i hr
    have hlt : Δ/m < n-m := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left m h
      omega
    omega
  · omega

#print axioms literalTokenRuns_eq_pick
#print axioms literalTokenRuns_fit
end RectangularH3.Centered
