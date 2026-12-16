import PairOverlay28
import PairPivot28

/-! A crossed chart can leave at most two active tail coordinates after
the d radial pivots. One physical mark, testing both direct contractions,
separates them by their distinct opposite eigenvalues. -/
namespace RectangularH3.OneSided.Many.Pair
open _root_.RectangularH3.OneSided.Many.Symmetric
noncomputable section
set_option linter.unusedSectionVars false
variable {m n d e : ℕ} {P T : Type*} [Fintype P] [Fintype T] [DecidableEq T]

def indicator (d e : ℕ) : Fin d ⊕ Fin e → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem pair_kill (he : e≤2) (l : Fin e → ℂ) (hl : Function.Injective l)
    (f h : Fin e → ℂ) (hf : ∀ i, f i=-(l i*h i))
    (h₀ : ∑ i, h i=0) (h₁ : ∑ i, f i=0) : ∀ i, h i=0 := by
  have hcase : e=0 ∨ e=1 ∨ e=2 := by omega
  rcases hcase with rfl|rfl|rfl
  · intro i;exact Fin.elim0 i
  · intro i
    fin_cases i
    simpa using h₀
  · rw [Fin.sum_univ_two] at h₀ h₁
    rw [hf,hf,eq_neg_of_add_eq_zero_left h₀,mul_neg,neg_neg,← sub_eq_add_neg,←sub_mul] at h₁
    have hx := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr
      (fun eq => (by decide : (0:Fin 2)≠1) (hl eq)))
    intro i
    fin_cases i
    · change h 0=0
      rw [hx,add_zero] at h₀
      exact h₀
    · exact hx

theorem indicator_kill (he : e≤2)
    (l : P ⊕ (Fin d ⊕ Fin e) → ℂ) (hl : Function.Injective l)
    (f h : P ⊕ (Fin d ⊕ Fin e) → ℂ) (hf : ∀ p, f p=-(l p*h p))
    (h₀ : sharedDot (indicator d e) (h ∘ Sum.inr)=0)
    (h₁ : sharedDot (indicator d e) (f ∘ Sum.inr)=0) : ∀ i : Fin e, h (.inr (.inr i))=0 := by
  refine pair_kill he (fun i => l (.inr (.inr i)))
    (fun _ _ eq => Sum.inr.inj (Sum.inr.inj (hl eq))) (fun i => f (.inr (.inr i)))
    (fun i => h (.inr (.inr i))) (fun i => hf _) ?_ ?_
  · simpa [sharedDot,indicator,Fintype.sum_sum_type] using h₀
  · simpa [sharedDot,indicator,Fintype.sum_sum_type] using h₁

variable [NeZero m]
    (g : Pad m n T → Fin m) (tag : Tags m (Pad m n T))
    (hg : g ∘ Sum.inl=group)
    (ht : ∀ k i, tag (.inl (.inl (k,i)))=k)

include hg ht in
theorem old_cleared (k : Bucket m) (hw : m≤2*n)
    (s : Option (Pad m n T) → ℂ) (hs : Function.Injective s)
    (l : Pad m n T → ℂ) (hl : Function.Injective l)
    (u : T) (t : T → ℂ) (f h : Pad m n T → ℂ) (hf : ∀ p, f p=-(l p*h p))
    (H : Tests g tag k s (stripe u t (locParam hw k)) f h) :
    project (fun _ => 1) h=0 := by
  have hr (d : Fin m) (i : Fin n) := H d (some (.inl (k,i))) (ht k i)
  let lam := fun j : Option (Pad m n T) => j.elim 0 l
  have hl' : Function.Injective (fun p => lam (some (.inl p))) :=
    fun _ _ eq => Sum.inl.inj (hl eq)
  refine receiver hw k (s ∘ inc) (hs.comp inc_inj) _ hl' _ ?_ ?_ ?_
  · intro j i
    have h0 := (hr j i).1
    rw [stripe_first,hg] at h0
    exact h0
  · intro j i
    have h1 := (hr j i).2.1
    rw [stripe_first,hg,←first_pad,second_project _ _ lam f h hf,neg_eq_zero] at h1
    exact h1
  · intro j i
    have h2 := (hr j i).2.2
    rw [stripe_third g j u t (locParam hw k) h s (k,i) rfl (recv_zero hw k i),hg] at h2
    exact h2

include hg ht in
theorem short_local (k : Bucket m) (hw : m≤2*n)
    (s : Option (Pad m n T) → ℂ) (hs : Function.Injective s)
    (l : Pad m n T → ℂ) (hl : Function.Injective l) :
    ∃ v, Local g tag k Sum.inr s l v := by
  refine ⟨pad (fun _ => 1) (locParam hw k),?_⟩
  intro f h hf H
  have hr (d : Fin m) (i : Fin n) := H d (some (.inl (k,i))) (ht k i)
  let lam := fun j : Option (Pad m n T) => j.elim 0 l
  have hl' : Function.Injective (fun p => lam (some (.inl p))) :=
    fun _ _ eq => Sum.inl.inj (hl eq)
  have hz : project (fun _ => 1) h=0 := by
    refine receiver hw k (s ∘ inc) (hs.comp inc_inj) _ hl' _ ?_ ?_ ?_
    · intro j i
      have h0 := (hr j i).1
      rw [mask_pad,hg,first_pad] at h0
      exact h0
    · intro j i
      have h1 := (hr j i).2.1
      rw [mask_pad,hg,second_project _ _ lam f h hf,neg_eq_zero] at h1
      exact h1
    · intro j i
      have h2 := (hr j i).2.2
      rw [mask_pad,hg,third_pad] at h2
      exact h2
  rintro (p|t) hfree
  · simpa [project] using congrFun hz p
  · exact (hfree ⟨t,rfl⟩).elim

#print axioms pair_kill
#print axioms old_cleared
#print axioms short_local
end
end RectangularH3.OneSided.Many.Pair
