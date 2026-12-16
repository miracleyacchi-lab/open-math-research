import FanTransfer26

namespace RectangularH3.OneSided.Many.Fan
open TailPlus (Tail Wide)
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {m n : ℕ} [NeZero m] {B : Type*} [Fintype B] [DecidableEq B] {T : Type*} [Fintype T] [DecidableEq T]
  {k : Bucket m} {g : Wide m n (B × Fin 2 ⊕ T) → Fin m}
  {mark : Labels (Wide m n (B × Fin 2 ⊕ T)) m → Bucket m}
  (C : Route k g mark)

private theorem solve {I J S : Type*} [Fintype I] [Fintype J]
    (s : S → ℂ) (hs : Function.Injective s)
    (u : I → S) (v : J → S) (hu : Function.Injective u) (hv : Function.Injective v)
    (hn : Fintype.card I ≤ Fintype.card J) (hd : ∀ i j, u i ≠ v j)
    (f : I → ℂ) (hz : ∀ j, ∑ i, f i / (s (u i) - s (v j))=0) :
    ∀ i, f i = 0 := by
  refine Packing.cauchy_kernel (s ∘ u) (fun j => -s (v j)) (hs.comp hu)
    (fun _ _ e => hv (hs (neg_injective e))) ?_ hn f ?_
  · intro i j
    rw [Function.comp_apply,add_comm,← sub_eq_add_neg]
    exact sub_ne_zero.mpr (fun e => hd i j (hs e))
  · intro j
    simpa only [Function.comp_apply,add_comm,← sub_eq_add_neg] using hz j

theorem orig_inj : Function.Injective (orig C) := by
  intro i j e
  exact (Prod.mk.inj (Sum.inl.inj (Option.some.inj e))).2

theorem old_inj (d : Fin m) : Function.Injective (oldSend C d) := by
  intro i j e
  exact (Prod.mk.inj (C.core.injective (Option.some.inj e))).2

theorem old_ne_orig (d : Fin m) (i j : Fin n) : oldSend C d i ≠ orig C j :=
  fun e => C.coreReceivers (d,i) j (Option.some.inj e)

theorem solve_short (s : Option (Wide m n (B × Fin 2 ⊕ T)) → ℂ) (hs : Function.Injective s)
    (f : Wide m n (B × Fin 2 ⊕ T) → ℂ)
    (h₀ : ∀ d i, markThird (mask g d (param C)) s (orig C i) f=0)
    (d : Fin m) (hd : d ∉ Set.range C.color) :
    ∀ i : Fin n, f (.inl (.inr d,i))=0 := by
  apply solve s hs (oldSend C d) (orig C) (old_inj C d) (orig_inj C) le_rfl
    (old_ne_orig C d)
  intro j
  have he (t : T) : C.color t ≠ d := fun e => hd ⟨t,e⟩
  simpa [he] using (transfer C d (orig C j) s f (oldRecvV C j)).symm.trans (h₀ d j)

theorem solve_long (s : Option (Wide m n (B × Fin 2 ⊕ T)) → ℂ) (hs : Function.Injective s)
    (f : Wide m n (B × Fin 2 ⊕ T) → ℂ)
    (h₀ : ∀ d i, markThird (mask g d (param C)) s (orig C i) f=0)
    (h₁ : ∀ t, markThird (mask g (C.color t) (param C)) s none f=0)
    (t : T) :
    (∀ i : Fin n, f (.inl (.inr (C.color t),i))=0) ∧ f (.inr (.inr (.inr t)))=0 := by
  let d := C.color t
  let u : Option (Fin n) → Option (Wide m n (B × Fin 2 ⊕ T)) := fun i => i.elim (newSend C t) (oldSend C d)
  let v : Option (Fin n) → Option (Wide m n (B × Fin 2 ⊕ T)) := fun i => i.elim none (orig C)
  let w : Option (Fin n) → ℂ := fun i => i.elim (f (.inr (.inr (.inr t)))) (fun i => f (.inl (.inr d,i)))
  have hu : Function.Injective u := by
    intro i j e
    cases i <;> cases j
    · rfl
    · exact (C.sendDonor t (d,_) (Option.some.inj e)).elim
    · exact (C.sendDonor t (d,_) (Option.some.inj e.symm)).elim
    · exact congrArg some (old_inj C d e)
  have hv : Function.Injective v := by
    intro i j e
    cases i <;> cases j
    · rfl
    · simp [v,orig] at e
    · simp [v,orig] at e
    · exact congrArg some (orig_inj C e)
  have hd : ∀ i j, u i ≠ v j := by
    intro i j e
    cases i <;> cases j
    · simp [u,v,newSend] at e
    · exact C.sendRecv t _ (Option.some.inj e)
    · simp [u,v,oldSend] at e
    · exact old_ne_orig C d _ _ e
  have ht (i : Option (Fin n)) :
      markThird (mask g d (param C)) s (v i) f=0 := by
    cases i with
    | none => exact h₁ t
    | some i => exact h₀ d i
  have hz (i : Option (Fin n)) : extendV C (v i) = 0 := by
    cases i with
    | none => rfl
    | some i => exact oldRecvV C i
  have hr (i : Option (Fin n)) : ∑ j, w j / (s (u j) - s (v i))=0 := by
    have he := (transfer C d (v i) s f (hz i)).symm.trans (ht i)
    rw [Fintype.sum_option]
    simpa [d,C.color.injective.eq_iff,u,w,add_comm] using he
  have H := solve s hs u v hu hv le_rfl hd w hr
  exact ⟨fun i => H (some i),H none⟩

#print axioms solve_short
#print axioms solve_long
end
end RectangularH3.OneSided.Many.Fan
