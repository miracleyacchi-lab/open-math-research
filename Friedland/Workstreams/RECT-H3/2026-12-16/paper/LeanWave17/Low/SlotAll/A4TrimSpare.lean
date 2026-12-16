import A4TrimIndex

namespace RectangularH3.OneSided.Twin.Trim
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

def g3 : Fin 3 → Fin 2 := fun j => (codes j).1
def y3 (j p : Fin 3) : ℂ :=
  if j=0 then (if p=2 then 0 else 1) else if j=2 then (if p=2 then 1 else 0) else 0

theorem spare_total (d : Fin 2) (f : Three T → ℂ)
    (h : f ∘ Sum.inl=0)
    (h₀ : markFirst (mask (wideGroup g3) d (tails 1 y3)) none f=0) :
    (∑ i : Fin 3, if g3 i=d then sharedDot (y3 i) (f ∘ Sum.inr) else 0) = 0 := by
  let v := mask (wideGroup g3) d (tails (T:=T) 1 y3)
  have ht : ∑ j, markFirst v j f=0 := by
    unfold markFirst sharedDot
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro p _
    rw [← Finset.sum_mul,shared_relation,zero_mul]
  have h1 (p : Quad T) : markFirst v (some (.inl p)) f=0 := by
    rw [show markFirst v (some (.inl p)) f =
      markFirst (mask Prod.fst d (qParam 1)) (some p) (f ∘ Sum.inl) from core_first _ _ _ _ _ _,h]
    simp [markFirst,sharedDot]
  have h2 (i : Fin 3) : markFirst v (some (.inr i)) f =
      if g3 i=d then sharedDot (y3 i) (f ∘ Sum.inr) else 0 := by
    unfold v markFirst
    rw [mask_some]
    by_cases he : g3 i=d <;>
      simp [he,wideGroup,sharedDot,sharedY,tails,Fintype.sum_sum_type]
  rw [Fintype.sum_option,Fintype.sum_sum_type,
    show markFirst v none f=0 from h₀] at ht
  simpa only [h1,h2,Finset.sum_const_zero,zero_add] using ht

theorem spare_slots (f : Three T → ℂ)
    (h : f ∘ Sum.inl=0)
    (h₀ : ∀ d, markFirst (mask (wideGroup g3) d (tails 1 y3)) none f=0) :
    f (.inr 0)+f (.inr 1)=0 ∧ f (.inr 2)=0 := by
  constructor
  · simpa [Fin.sum_univ_succ,g3,codes,sharedDot,y3] using spare_total 0 f h (h₀ 0)
  · simpa [Fin.sum_univ_succ,g3,codes,sharedDot,y3] using spare_total 1 f h (h₀ 1)

theorem spare_clear (f lam : Three T → ℂ) (hl : Function.Injective lam)
    (h : f ∘ Sum.inl=0)
    (h₀ : ∀ d, markFirst (mask (wideGroup g3) d (tails 1 y3)) none f=0)
    (h₁ : ∀ d, markSecond (mask (wideGroup g3) d (tails 1 y3)) lam none f=0) : f=0 := by
  have hx := spare_slots f h h₀
  have hy : lam (.inr 0) * f (.inr 0) + lam (.inr 1) * f (.inr 1)=0 := by
    apply (spare_slots (fun p => lam p * f p) ?_ ?_).1
    · funext p
      have hp : f (.inl p)=0 := congrFun h p
      simp [hp]
    · intro d
      simpa [markFirst,markSecond,sharedDot,mul_assoc,mul_comm,mul_left_comm] using h₁ d
  have hn : lam (.inr 0) ≠ lam (.inr 1) :=
    fun e => (by decide : (0 : Fin 3) ≠ 1) (Sum.inr.inj (hl e))
  obtain ⟨hf,hg⟩ := pair_kernel hn hx.1 hy
  funext p
  cases p with
  | inl p => exact congrFun h p
  | inr i =>
    fin_cases i
    · exact hf
    · exact hg
    · exact hx.2

#print axioms spare_clear
end
end RectangularH3.OneSided.Twin.Trim
