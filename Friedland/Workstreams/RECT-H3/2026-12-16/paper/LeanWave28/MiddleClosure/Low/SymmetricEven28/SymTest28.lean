import SymEmbed28

/-! Two-plane slice open: one direction at one chosen quotient coordinate.
The ambient test uses both genuine ordinary rows and each masked transferred
row. The local witness is allowed to be sparse on its maker plane. -/
namespace RectangularH3.OneSided.Many.Symmetric
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m n : ℕ} {P R T : Type*} [Fintype P] [Fintype T]

def Slice (g : P → Fin m) (recv : R → P) (s lam : Option P → ℂ)
    (v w : SharedVar P → ℂ) : Prop :=
  ∀ f h : P → ℂ, Radial g lam w f h →
    (∀ d i, markFirst (mask g d v) (some (recv i)) h=0) →
    (∀ d i, markFirst (mask g d v) (some (recv i)) f=0) →
    (∀ d i, markThird (mask g d v) s (some (recv i)) h=0) →
    f=0 ∧ h=0

theorem second_project (a : P → ℂ) (v : SharedVar P → ℂ) (lam : Option (P ⊕ T) → ℂ)
    (f h : P ⊕ T → ℂ) (hf : ∀ p, f p=-(lam (some p)*h p)) (p : P) :
    markFirst (pad a v) (some (.inl p)) f=
      -markSecond v (fun i => lam (some (.inl i))) (some p) (project a h) := by
  rw [first_pad]
  simp only [markFirst,markSecond,sharedDot,project,hf,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [NeZero m] [DecidableEq T]

theorem witness (k : Bucket m) (hw : m≤2*n) (g : Lot m n ⊕ T → Fin m)
    (hg : ∀ x, g (.inl x)=group x)
    (r : Fin m → Lot m n ⊕ T) (hr : ∀ i, g (r i)=i) (ht : ∀ i : T, Sum.inr i ∈ Set.range r)
    (s lam : Option (Lot m n ⊕ T) → ℂ) (hs : Function.Injective s) (hl : Function.Injective lam) :
    ∃ v, Slice g (fun i : Fin n => Sum.inl (k,i)) s lam v base := by
  classical
  let a : Lot m n → ℂ := fun p => if Sum.inl p∈Set.range r then 0 else 1
  have e : g ∘ Sum.inl=group := funext hg
  refine ⟨pad a (locParam hw k),?_⟩
  intro f h H h₀ h₁ h₂
  have hf := ordinary g lam f h H
  have hz : project a h=0 := by
    refine receiver hw k (s ∘ inc) (hs.comp inc_inj) (fun i => lam (some (.inl i)))
      (fun _ _ he => Sum.inl.inj (Option.some.inj (hl he))) (project a h) ?_ ?_ ?_
    · intro d i
      have h0 := h₀ d i
      rw [mask_pad,e,first_pad] at h0
      exact h0
    · intro d i
      have h1 := h₁ d i
      rw [mask_pad,e,second_project a _ lam f h hf,neg_eq_zero] at h1
      exact h1
    · intro d i
      have h2 := h₂ d i
      rw [mask_pad,e,third_pad] at h2
      exact h2
  apply radial_kills g lam hl r hr f h H
  rintro (p|t) hfree
  · have e0 := congrFun hz p
    simpa only [project,a,if_neg hfree,one_mul,Pi.zero_apply] using e0
  · exact (hfree (ht t)).elim

#print axioms second_project
#print axioms witness
end
end RectangularH3.OneSided.Many.Symmetric
