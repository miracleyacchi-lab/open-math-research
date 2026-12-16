import OneTailMixedRows
import CenteredCauchy

namespace RectangularH3.OneSided.Many.Unary
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m n : ℕ} [NeZero m]

def regular (i₀ : Fin n) (lam : Wide m n → ℂ) (f : Fin 2 → Wide m n → ℂ) : Prop :=
  ∀ u i,
    markFirst (mask wideGroup (wideGroup (core u i)) (mixParam i₀)) (some (core u i)) (f u)=0 ∧
    markSecond (mask wideGroup (wideGroup (core u i)) (mixParam i₀)) lam (some (core u i)) (f u)=0

theorem mix_ordinary (i₀ : Fin n) (lam : Wide m n → ℂ) (hl : Function.Injective lam)
    (f : Fin 2 → Wide m n → ℂ) (H : regular i₀ lam f)
    (u : Fin 2) (i : Fin n) (h : (¬ (u=1 ∧ i=i₀)) ∨ f u tail=0) :
    f u (core 0 i)=0 ∧ f u (core 1 i)=0 := by
  have hneq : lam (core 0 i) ≠ lam (core 1 i) := fun e =>
    (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (congrArg Prod.fst (Sum.inl.inj (hl e))))
  obtain ⟨ha,hb⟩ := H u i
  rw [mix_pair] at ha
  rw [weighted_first,mix_pair] at hb
  apply pair_kernel hneq
  · rcases h with h|h <;> simpa [h] using ha
  · rcases h with h|h <;> simpa [h] using hb

theorem mix_both (i₀ : Fin n) 
    (s : Option (Wide m n) → ℂ) (hs : Function.Injective s)
    (lam : Wide m n → ℂ) (hl : Function.Injective lam)
    (f : Fin 2 → Wide m n → ℂ) (H : regular i₀ lam f)
    (ht : ∀ u d i, markThird (mask wideGroup d (mixParam i₀)) s (some (core u i)) (f u)=0)
    (ha : markFirst (mask wideGroup 0 (mixParam i₀)) (some tail) (f 0+f 1)=0)
    (hb : markSecond (mask wideGroup 0 (mixParam i₀)) lam (some tail) (f 0+f 1)=0) :
    ∀ u, f u=0 := by
  have hinner (u : Fin 2) (d : Fin m) (i : Fin n) : f u (.inl (.inr d,i))=0 := by
    refine Packing.cauchy_kernel (fun j => s (some (.inl (.inr ((rot j).symm d),j))))
      (fun i => -s (some (core u i)))
      (fun _ _ e => (Prod.mk.inj (Sum.inl.inj (Option.some.inj (hs e)))).2)
      (fun _ _ e => (Prod.mk.inj (Sum.inl.inj (Option.some.inj (hs (neg_injective e))))).2)
      ?_ le_rfl (fun j => f u (.inl (.inr d,j))) ?_ i
    · intro x y
      rw [add_comm,← sub_eq_add_neg]
      exact sub_ne_zero.mpr (fun e => by cases Sum.inl.inj (Option.some.inj (hs e)))
    · intro j
      exact (mix_transfer i₀ j u d s (f u)).symm.trans (ht u d j)
  have hleft : f 0 (core 0 i₀)=0 := (mix_ordinary i₀ lam hl f H 0 i₀
    (Or.inl (by intro he; exact (by decide : (0:Fin 2)≠1) he.1))).1
  have hn : lam tail ≠ lam (core 0 i₀) := fun e => by cases hl e
  rw [mix_tail] at ha
  rw [weighted_first,mix_tail] at hb
  obtain ⟨hmt,hma⟩ := pair_kernel hn ha hb
  have hright : f 1 (core 0 i₀)=0 := by simpa [hleft] using hma
  obtain ⟨hc,hd⟩ := H 1 i₀
  rw [mix_pair] at hc
  rw [weighted_first,mix_pair] at hd
  have hc' : f 1 (core 1 i₀)+f 1 tail=0 := by simpa [hright] using hc
  have hd' : lam (core 1 i₀)*f 1 (core 1 i₀)+lam tail*f 1 tail=0 := by
    simpa [hright] using hd
  have ht1 : f 1 tail=0 := (pair_kernel
    (fun e : lam (core 1 i₀)=lam tail => by cases hl e) hc' hd').2
  have ht0 : f 0 tail=0 := by simpa [ht1] using hmt
  have htall (u : Fin 2) : f u tail=0 := by fin_cases u <;> assumption
  intro u
  funext p
  rcases p with ⟨tag,i⟩ | _
  · rcases tag with t | d
    · have hpair := mix_ordinary i₀ lam hl f H u i (Or.inr (htall u))
      fin_cases t
      · exact hpair.1
      · exact hpair.2
    · exact hinner u d i
  · exact htall u

#print axioms mix_both
end
end RectangularH3.OneSided.Many.Unary
