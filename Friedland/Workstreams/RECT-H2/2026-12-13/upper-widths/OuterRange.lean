import UpperWidths
import RestrictedCols
namespace ResearchVerification.Friedland.RectH2.OuterRange
open OrderedPathWitness PoleCompression

def Test (b c : ℕ) : Prop :=
  let r := expected b c
  let a := 2*b-r
  let g := 3*r-5*b
  let u := r-c
  let d := 4*c-3*r
  let n := (g+a-1)/a
  let m := min u (d/n)
  r=5*a+2*g ∧ b=3*a+g ∧ r=4*u+d ∧ c=3*u+d ∧
  0<g ∧ 1≤n ∧ a*(n-1)≤g*2 ∧ m*n≤d ∧ g≤a*n ∧ a*d≤g*m+(4*u+d)
instance (b c : ℕ) : Decidable (Test b c) := by unfold Test; dsimp only; infer_instance

theorem by_test (b c : ℕ) (h : Test b c) : BoundedWitness b c (expected b c) := by
  let r := expected b c
  let a := 2*b-r
  let g := 3*r-5*b
  let u := r-c
  let d := 4*c-3*r
  let n := (g+a-1)/a
  let m := min u (d/n)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := h
  apply bounded_of_complex
  apply full_owner_witness
  exact JointWitness.of_slot_data a g u d _ _ _ _ le_rfl h₁ h₂ h₃ h₄
    (slots_sub a g u d n g m (min_le_left _ _) h₅ h₆ h₇ h₈ h₉ le_rfl h₁₀)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked :
    ∀ b : Fin 33, ∀ c : Fin 62, 30 ≤ b.val → b.val+2 ≤ c.val →
      c.val<2*(b.val-1) → GapBound.Test b.val c.val ∨ SlotWidth.Test b.val c.val ∨
        Test b.val c.val := by decide +kernel

theorem to32 (b c : ℕ) (hb : 5 ≤ b) (hs : b<c) (hc : c<2*(b-1))
    (hu : b≤32) : BoundedWitness b c (expected b c) := by
  by_cases h : b≤29
  · exact SlotWidth.to29 b c hb hs hc h
  by_cases he : c=b+1
  · subst c;exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  rcases checked ⟨b,by omega⟩ ⟨c,by omega⟩ (by change 30≤b;omega) (by change b+2≤c;omega) hc with h₁|h₂|h₃
  · exact GapBound.by_test _ _ hb (by omega) hc h₁
  · exact SlotWidth.by_test _ _ h₂
  · exact by_test _ _ h₃

def Remaining : Prop := ∀ b c d : ℕ,33≤b → b+1<c → c<2*b-4 →
    4*b+12 ≤ (3*(c-b)+1)*(c-b-1) → 4*expected b c < (2*b-c)^2 →
    ¬GapBound.Test b c → ¬SlotWidth.Test b c → ¬Test b c →
    GapBound.Between b (c-b) d → 4*d+5 ≤ c-b → ((c-b)%2=0 → 6*d+6 ≤ c-b) →
    ComplexWitness b c (expected b c)
theorem iff_remaining : H2Exact ↔ Remaining := by
  constructor
  · intro h b c d hb hc hu _ _ _ _ _ _ _ _
    exact complex_of_bounded (h b c (by omega) (by omega) (by omega))
  · intro h
    apply SlotWidth.iff_remaining.mpr
    intro b c d hb hc hu h₁ h₂ h₃ h₄ h₅ h₆
    by_cases ht : b≤32
    · exact complex_of_bounded (to32 b c (by omega) (by omega) (by omega) ht)
    by_cases he : (2*b-c)^2≤4*expected b c
    · exact complex_of_bounded (SlotWidth.upper b c (by omega) (by omega) (by omega) he)
    by_cases hn : Test b c
    · exact complex_of_bounded (by_test b c hn)
    exact h b c d (by omega) hc hu h₁ (Nat.lt_of_not_ge he) h₂ h₃ hn h₄ h₅ h₆
end ResearchVerification.Friedland.RectH2.OuterRange
