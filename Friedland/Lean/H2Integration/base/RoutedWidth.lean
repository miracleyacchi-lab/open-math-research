import SelectRows
import CapacityWidth
namespace ResearchVerification.Friedland.RectH2.SlotWidth
open OrderedPathWitness PoleCompression

theorem criterion (b c r a g u d n k : ℕ)
    (hq : r=5*a+2*g) (hb : b=3*a+g) (hp : r=4*u+d) (hc : c=3*u+d)
    (hg : 0<g) (hn : 1≤n) (hleft : a*(n-1)≤g*2) (hd : u*n≤d)
    (hk : k≤a*n) (hgk : k≤g) (hr : a*d≤k*u+(4*u+d)) :
    BoundedWitness b c r := by
  apply bounded_of_complex
  apply full_owner_witness
  exact JointWitness.of_slot_data a g u d _ _ _ _ le_rfl hq hb hp hc
    (slots_for a g u d n k hg hn hleft hd hk hgk hr)

def Test (b c : ℕ) : Prop :=
  let r := expected b c
  let a := 2*b-r
  let g := 3*r-5*b
  let u := r-c
  let d := 4*c-3*r
  let k := (a*d-r+u-1)/u
  let n := (k+a-1)/a
  r=5*a+2*g ∧ b=3*a+g ∧ r=4*u+d ∧ c=3*u+d ∧
  0<g ∧ 1≤n ∧ a*(n-1)≤g*2 ∧ u*n≤d ∧ k≤a*n ∧ k≤g ∧ a*d≤k*u+(4*u+d)
instance (b c : ℕ) : Decidable (Test b c) := by unfold Test; dsimp only; infer_instance

theorem by_test (b c : ℕ) (h : Test b c) : BoundedWitness b c (expected b c) := by
  let r := expected b c
  let a := 2*b-r
  let g := 3*r-5*b
  let u := r-c
  let d := 4*c-3*r
  let k := (a*d-r+u-1)/u
  let n := (k+a-1)/a
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := h
  exact criterion b c r a g u d n k h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁

theorem penultimate_all (b : ℕ) (hb : 5≤b) :
    BoundedWitness b (2*b-4) (expected b (2*b-4)) := by
  by_cases hs : b≤12
  · exact BinaryExtension.to12 _ _ hb (by omega) (by omega) hs
  rw [penultimate_rank b hb]
  exact criterion b (2*b-4) (2*b-2) 2 (b-6) 2 (2*b-10) ((b-6)/2) (2*((b-6)/2))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) le_rfl (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked :
    ∀ b : Fin 30, ∀ c : Fin 56, 13 ≤ b.val → b.val+2 ≤ c.val →
      c.val<2*(b.val-1) → GapBound.Test b.val c.val ∨ Test b.val c.val := by decide +kernel

theorem to29 (b c : ℕ) (hb : 5 ≤ b) (hs : b<c) (hc : c<2*(b-1))
    (hu : b≤29) : BoundedWitness b c (expected b c) := by
  by_cases h : b≤12
  · exact BinaryExtension.to12 b c hb hs hc h
  by_cases he : c=b+1
  · subst c;exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  rcases checked ⟨b,by omega⟩ ⟨c,by omega⟩ (by change 13≤b;omega) (by change b+2≤c;omega) hc with h₁|h₂
  · exact GapBound.by_test _ _ hb (by omega) hc h₁
  · exact by_test _ _ h₂

open GapBound
def Remaining : Prop := ∀ b c d : ℕ,30≤b → b+1<c → c<2*b-4 →
    4*b+12 ≤ (3*(c-b)+1)*(c-b-1) → ¬GapBound.Test b c → ¬SlotWidth.Test b c →
    Between b (c-b) d → 4*d+5 ≤ c-b → ((c-b)%2=0 → 6*d+6 ≤ c-b) →
    ComplexWitness b c (expected b c)
theorem iff_remaining : H2Exact ↔ Remaining := by
  constructor
  · intro h b c d hb hc hu _ _ _ _ _ _
    exact complex_of_bounded (h b c (by omega) (by omega) (by omega))
  · intro h
    apply GapBound.iff_left.mpr
    intro b c d hb hc hu h₁ h₂ h₃ h₄ h₅
    by_cases ht : b≤29
    · exact complex_of_bounded (to29 b c (by omega) (by omega) (by omega) ht)
    by_cases he : c=2*b-4
    · subst c;exact complex_of_bounded (penultimate_all b (by omega))
    by_cases hn : SlotWidth.Test b c
    · exact complex_of_bounded (SlotWidth.by_test b c hn)
    exact h b c d (by omega) hc (by omega) h₁ h₂ hn h₃ h₄ h₅
end ResearchVerification.Friedland.RectH2.SlotWidth
