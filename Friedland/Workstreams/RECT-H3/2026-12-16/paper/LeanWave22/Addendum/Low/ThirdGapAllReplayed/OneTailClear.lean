import OneTailCore

namespace RectangularH3.OneSided.Many.Unary
noncomputable section
variable {m n : ℕ} [NeZero m] (h : m ≤ 2*n)

theorem spare_coeff (k : Bucket m) :
    sharedRel (mask wideGroup (wideGroup (owner h k)) (extParam h k))
      none (.inr ()) = -1 := by
  change -(∑ j : Wide m n, sharedY
    (mask wideGroup (wideGroup (owner h k)) (extParam h k)) j (.inr ())) = -1
  rw [Finset.sum_eq_single (owner h k)]
  · simp [sharedY,mask,extParam,extY]
  · intro j _ hj
    by_cases hh : wideGroup j = wideGroup (owner h k) <;>
      simp [sharedY,mask,extParam,extY,hh,hj]
  · simp

theorem dep_clear (j : Fin m) (s : Option (Wide m n) → ℂ) (hs : Function.Injective s)
    (lam : Wide m n → ℂ) (hl : Function.Injective lam) :
    SlotClears wideGroup assignment (.inr j) s lam (extParam h (.inr j)) := by
  intro f h₀ h₁ h₂
  have hf := core_zero h (.inr j) s hs lam hl f h₀ h₁ h₂
  have hF (q : Lot m n) : f (.inl q)=0 := congrFun hf q
  have hz := h₀ _ _ (dep_mark h j)
  change markFirst (mask wideGroup (wideGroup (owner h (.inr j)))
    (extParam h (.inr j))) none f=0 at hz
  have he : -f (.inr ()) = 0 := by
    simpa [markFirst,sharedDot,Fintype.sum_sum_type,hF,spare_coeff h (.inr j)] using hz
  funext p
  cases p with
  | inl p => exact hF p
  | inr u => cases u; exact neg_eq_zero.mp he

#print axioms dep_clear
end
end RectangularH3.OneSided.Many.Unary
