import SymShare28

/-! An arbitrary extra tail combination on one sender of voice zero. Regular receiver
rows and divided differences are unchanged by this extra sender, even though
the colour's negative row changes. -/
namespace RectangularH3.OneSided.Many.Pair
open _root_.RectangularH3.OneSided.Many.Symmetric
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P T : Type*} [Fintype P] [Fintype T] [DecidableEq T]

def stripe (u : T) (t : T → ℂ) (v : SharedVar P → ℂ) : SharedVar (P ⊕ T) → ℂ :=
  Sum.elim (fun r => r.1.elim
    (fun p => padY (fun _ => 1) v (.inl p) r.2)
    (fun l => if l=u then r.2.elim (fun _ => 0) t else 0))
    (padV v)

variable (g : P ⊕ T → Fin m) (d : Fin m) (u : T) (t : T → ℂ)
    (v : SharedVar P → ℂ) (f : P ⊕ T → ℂ)

theorem stripe_first (i : P) :
    markFirst (mask g d (stripe u t v)) (some (.inl i)) f =
      markFirst (mask (g ∘ Sum.inl) d v) (some i) (project (fun _ => 1) f) := by
  rw [←first_pad,←mask_pad]
  rfl

theorem stripe_hit :
    markFirst (mask g d (stripe u t v)) (some (.inr u)) f=
      if g (.inr u)=d then sharedDot t (f ∘ Sum.inr) else 0 := by
  unfold markFirst sharedDot
  rw [Fintype.sum_sum_type]
  change (∑ p : P, (if g (.inr u)=d then (if u=u then 0 else 0) else 0)*f (.inl p))+
    (∑ p : T, (if g (.inr u)=d then (if u=u then t p else 0) else 0)*f (.inr p))=_
  by_cases h : g (.inr u)=d <;> simp [h]

theorem stripe_miss (j : T) (hj : j≠u) :
    markFirst (mask g d (stripe u t v)) (some (.inr j)) f=0 := by
  unfold markFirst sharedDot
  apply Finset.sum_eq_zero
  intro i _
  change (if g (.inr j)=d then (if j=u then _ else (0:ℂ)) else 0)*_=0
  simp [hj]

theorem stripe_neg (h0 : project (fun _ => 1) f=0) (hg : g (.inr u)=d) :
    markFirst (mask g d (stripe u t v)) none f= -sharedDot t (f ∘ Sum.inr) := by
  rw [neg_mark,Fintype.sum_sum_type]
  have reg (i : P) : markFirst (mask g d (stripe u t v)) (some (.inl i)) f=0 := by
    rw [stripe_first,h0]
    simp [markFirst,sharedDot]
  simp only [reg,Finset.sum_const_zero,zero_add]
  congr 1
  rw [Finset.sum_eq_single u]
  · exact (stripe_hit g d u t v f).trans (if_pos hg)
  · intro j _ hj
    exact stripe_miss g d u t v f j hj
  · simp

theorem stripe_third (s : Option (P ⊕ T) → ℂ) (i : P)
    (h0 : sharedV v none=0) (hi : sharedV v (some i)=0) :
    markThird (mask g d (stripe u t v)) s (some (.inl i)) f =
      markThird (mask (g ∘ Sum.inl) d v) (s ∘ inc) (some i) (project (fun _ => 1) f) := by
  let w := mask g d (stripe u t v)
  let r := some (Sum.inl i : P ⊕ T)
  let V := mask (g ∘ Sum.inl) d v
  have hi' : sharedV w r=0 := hi
  have h0' : sharedV w none=0 := h0
  have hl (p : T) : sharedV w (some (.inr p))=0 := rfl
  have hi'' : sharedV V (some i)=0 := hi
  have h0'' : sharedV V none=0 := h0
  change (∑ j, (sharedV w j-sharedV w r)/(s j-s r)*markFirst w j f) =
     (∑ j, (sharedV V j - sharedV V (some i))/((s ∘ inc) j-(s ∘ inc) (some i))*
       markFirst V j (project (fun _ => 1) f))
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_sum_type]
  simp only [hi',h0',hl,hi'',h0'',sub_zero,zero_div,zero_mul,Finset.sum_const_zero,add_zero,zero_add]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun z => (sharedV w (some (.inl p)) / (s (some (.inl p)) - s r))*z)
    (stripe_first g d u t v f p)

#print axioms stripe_first
#print axioms stripe_neg
#print axioms stripe_third
end
end RectangularH3.OneSided.Many.Pair
