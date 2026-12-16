import SymTail28

/-! The m+1 tail. Reserve every "some" index for its own opposite
radial equation. Each quotient bucket receives one additional genuine arm,
using a dependent label in exactly one bucket. -/
namespace RectangularH3.OneSided.Many.Symmetric
noncomputable section
set_option linter.unusedSectionVars false
variable {m n : ℕ} {P R : Type*} [Fintype P]

abbrev Mark (m : ℕ) (P : Type*) := Fin m × Option P

def Aug (g : P → Fin m) (recv : R → P) (a : Mark m P)
    (s lam : Option P → ℂ) (v w : SharedVar P → ℂ) : Prop :=
  ∀ f h : P → ℂ, Radial g lam w f h →
    (∀ d i, markFirst (mask g d v) (some (recv i)) h=0) →
    (∀ d i, markFirst (mask g d v) (some (recv i)) f=0) →
    (∀ d i, markThird (mask g d v) s (some (recv i)) h=0) →
    markFirst (mask g a.1 v) a.2 h=0 →
    f=0 ∧ h=0

variable [NeZero m]

abbrev Tail (m n : ℕ) := Pad m n (Option (Fin m))
def hue : Tail m n → Fin m := Sum.elim group (Option.elim · 0 id)

def addMark : Bucket m → Mark m (Tail m n)
  | .inl i => (0,if i=0 then some (.inr none) else none)
  | .inr d => (d,some (.inr (some d)))

theorem aug_witness (k : Bucket m) (hw : m≤2*n) (s lam : Option (Tail m n) → ℂ)
    (hs : Function.Injective s) (hl : Function.Injective lam) :
    ∃ v, Aug hue (recv k) (addMark k) s lam v base := by
  classical
  let u : Option (Fin m) := k.elim (fun _ => none) some
  let v := locParam hw k
  let w := sing u none v
  let r : Fin m → Tail m n := fun d => .inr (some d)
  have hu : hue (n:=n) (.inr u)=(addMark (n:=n) k).1 := by cases k <;> rfl
  refine ⟨w,?_⟩
  intro f h H h₀ h₁ h₂ h₃
  have hf := ordinary hue lam f h H
  have hz : project (fun _ => 1) h=0 := by
    refine receiver hw k (s ∘ inc) (hs.comp inc_inj) (fun i => lam (some (.inl i)))
      (fun _ _ he => Sum.inl.inj (Option.some.inj (hl he))) _ ?_ ?_ ?_
    · intro d i
      exact (sing_first hue d u none v h (k,i)).symm.trans (h₀ d i)
    · intro d i
      have h1 := (sing_first hue d u none v f (k,i)).symm.trans (h₁ d i)
      rw [←first_pad,second_project (fun _ => 1) _ lam f h hf,neg_eq_zero] at h1
      exact h1
    · intro d i
      exact (sing_third hue d u none v h s (k,i) rfl (recv_zero hw k i)).symm.trans (h₂ d i)
  have ha : (addMark (n:=n) k).2=some (.inr u) ∨ (addMark (n:=n) k).2=none := by
    cases k with
    | inl i => by_cases hi : i=0 <;> simp [addMark,hi,u]
    | inr d => exact Or.inl rfl
  have hh : h (.inr none)=0 := by
    rcases ha with ha|ha
    · rw [ha] at h₃
      exact ((sing_hit hue _ u none v h).trans (if_pos hu)).symm.trans h₃
    · rw [ha] at h₃
      exact neg_eq_zero.mp ((sing_neg hue _ u none v h hz hu).symm.trans h₃)
  apply radial_kills hue lam hl r (fun _ => rfl) f h H
  rintro (p|_|d) hfree
  · have h0 := congrFun hz p
    simpa [project] using h0
  · exact hh
  · exact (hfree ⟨d,rfl⟩).elim

#print axioms aug_witness
end
end RectangularH3.OneSided.Many.Symmetric
