import A4SlotExtension

namespace RectangularH3.OneSided.Twin
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

abbrev EvenTail (T : Type*) := Wide T (Fin 2)

def extra (d w : Fin 2) : Option (EvenTail T) := if w=0 then some (.inr d) else none

def fill (w : Fin 2) := tails (T:=T) (U:=Fin 2) w (fun _ _ => 1)

theorem tail_pair_zero (d w : Fin 2) (f : EvenTail T → ℂ) (h : f ∘ Sum.inl = 0)
    (h₀ : markFirst (mask (wideGroup id) d (fill w)) (extra d w) f = 0) :
    f (.inr 0) + f (.inr 1) = 0 := by
  have hh (p : Quad T) : f (.inl p)=0 := congrFun h p
  have h1 (j : Fin 2) : sharedRel (mask (wideGroup id) d (fill (T:=T) w))
      (some (.inr d)) (.inr j)=1 := by
    simp [mask_some,wideGroup,sharedY,fill,tails]
  have h2 (j : Fin 2) : sharedRel (mask (wideGroup id) d (fill (T:=T) w))
      none (.inr j)= -1 := by
    fin_cases d <;> simp [sharedRel,sharedY,mask,wideGroup,fill,tails,Fintype.sum_sum_type]
    · apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i.1=0 <;> simp [hi]
    · apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i.1=1 <;> simp [hi]
  unfold extra at h₀
  split at h₀
  · simpa [markFirst,sharedDot,Fintype.sum_sum_type,hh,h1,Fin.sum_univ_two] using h₀
  · have hneg : -f (.inr 1) + -f (.inr 0) = 0 := by
      simpa [markFirst,sharedDot,Fintype.sum_sum_type,hh,h2,Fin.sum_univ_two] using h₀
    linear_combination -hneg

theorem tail_clear (d w : Fin 2) (f lam : EvenTail T → ℂ) (hl : Function.Injective lam)
    (h : f ∘ Sum.inl = 0)
    (h₀ : markFirst (mask (wideGroup id) d (fill w)) (extra d w) f = 0)
    (h₁ : markSecond (mask (wideGroup id) d (fill w)) lam (extra d w) f = 0) : f=0 := by
  have hx := tail_pair_zero d w f h h₀
  have hy : lam (.inr 0)*f (.inr 0) + lam (.inr 1)*f (.inr 1) = 0 := by
    apply tail_pair_zero d w (fun p => lam p*f p)
    · funext p
      have hp : f (.inl p)=0 := congrFun h p
      simp [hp]
    · simpa [markFirst,markSecond,sharedDot,mul_assoc,mul_comm,mul_left_comm] using h₁
  have ha : lam (.inr 0) ≠ lam (.inr 1) :=
    fun e => (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj (hl e))
  obtain ⟨hf,hg⟩ := pair_kernel ha hx hy
  funext p
  cases p with
  | inl p => exact congrFun h p
  | inr i => fin_cases i
             · exact hf
             · exact hg

#print axioms tail_clear
end
end RectangularH3.OneSided.Twin
