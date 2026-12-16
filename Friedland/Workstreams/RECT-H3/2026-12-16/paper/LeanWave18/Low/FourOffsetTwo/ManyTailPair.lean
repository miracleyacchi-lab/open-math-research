import ManyTailCore

namespace RectangularH3.OneSided.Many.Offset
noncomputable section
variable {m n : ℕ} [NeZero m] (h : m ≤ 2*n) (k : Bucket m)

theorem spare_coeff (u : Fin 2) :
    sharedRel (mask wideGroup (wideGroup (owner h k)) (extParam h k))
      none (.inr u) = -1 := by
  change -(∑ j : Wide m n, sharedY
    (mask wideGroup (wideGroup (owner h k)) (extParam h k)) j (.inr u)) = -1
  rw [Finset.sum_eq_single (owner h k)]
  · simp [sharedY,mask,extParam,extY]
  · intro j _ hj
    by_cases hh : wideGroup j = wideGroup (owner h k) <;>
      simp [sharedY,mask,extParam,extY,hh,hj]
  · simp

theorem tail_zero (f : Wide m n → ℂ) (hf : f ∘ Sum.inl = 0)
    (hz : markFirst (mask wideGroup (wideGroup (owner h k)) (extParam h k)) (extra k) f = 0) :
    f (.inr 0) + f (.inr 1) = 0 := by
  have hx (j : Lot m n) : f (.inl j)=0 := congrFun hf j
  let v := mask wideGroup (wideGroup (owner h k)) (extParam h k)
  have ho (u : Fin 2) : sharedRel v (some (owner h k)) (.inr u) = 1 := by
    rw [show v=mask wideGroup (wideGroup (owner h k)) (extParam h k) from rfl,
       mask_some,if_pos rfl]
    simp [sharedY,extParam,extY]
  have hn (u : Fin 2) : sharedRel v none (.inr u) = -1 := spare_coeff h k u
  change markFirst v (extra k) f = 0 at hz
  have hcases : extra k = some (owner h k) ∨ extra (n:=n) k = none := by
    cases k with
    | inl u => exact Or.inl rfl
    | inr j => exact Or.inr rfl
  rcases hcases with he|he
  · rw [he] at hz
    simpa [markFirst,sharedDot,Fintype.sum_sum_type,hx,ho,Fin.sum_univ_two] using hz
  · rw [he] at hz
    have heq : -f (.inr 1) + -f (.inr 0) = 0 := by
      simpa [markFirst,sharedDot,Fintype.sum_sum_type,hx,hn,Fin.sum_univ_two,add_comm] using hz
    linear_combination -heq

theorem slot_clear (s : Option (Wide m n) → ℂ) (hs : Function.Injective s)
    (lam : Wide m n → ℂ) (hl : Function.Injective lam) :
    SlotClears wideGroup assignment k s lam (extParam h k) := by
  intro f h₀ h₁ h₂
  have hf := core_zero h k s hs lam hl f h₀ h₁ h₂
  have hx := tail_zero h k f hf (h₀ _ _ (extra_mark h k))
  have hy : lam (.inr 0)*f (.inr 0) + lam (.inr 1)*f (.inr 1) = 0 := by
    apply tail_zero h k (fun p => lam p*f p)
    · funext p
      have hp : f (.inl p)=0 := congrFun hf p
      simp [hp]
    · simpa [markFirst,markSecond,sharedDot,mul_assoc,mul_comm,mul_left_comm] using
        h₁ _ _ (extra_mark h k)
  have ha : lam (.inr 0) ≠ lam (.inr 1) :=
    fun e => (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj (hl e))
  obtain ⟨hf₀,hf₁⟩ := pair_kernel ha hx hy
  funext p
  cases p with
  | inl p => exact congrFun hf p
  | inr i => fin_cases i
             · exact hf₀
             · exact hf₁

#print axioms spare_coeff
#print axioms slot_clear
end
end RectangularH3.OneSided.Many.Offset
