import UpstreamFiveWidth136
import FastBinaryTangent
import ShortFiveData5
import ShortFiveData6
import ShortFiveData7
import ShortFiveData8
import PaperOrder126

/-! Local use of the public, independently sourced five-slice construction.
The four base matrices use the original public factors and the shared
kernel-only fast GF(2) right-inverse checker, not numerical rank. -/
namespace RectangularH3.Backwards107

theorem short_five_seeds136 : FriedlandFiveSliceInduction.H1 :=
  ⟨FastBinary.binary_span FastBinary.ShortFiveData5_verified,
   FastBinary.binary_span FastBinary.ShortFiveData6_verified,
   FastBinary.binary_span FastBinary.ShortFiveData7_verified,
   FastBinary.binary_span FastBinary.ShortFiveData8_verified⟩

theorem short_five_plus_one136 {b : ℕ} (hb : 5≤b) : Goal 5 b (b+1) :=
  grid_of_complex
    (FriedlandFiveSliceInduction.main short_five_seeds136 FriedlandWidthTwo.extension b hb)

/-- This independently proved infinite family disappears from the early
callback. The other early conditions and scope are unchanged. -/
theorem early_of_except_short_five136 {P : Scope}
    (hrest : ∀ {a b c}, Need P a b c → c≤L a b+4 →
      (a,c)≠(5,b+1) → Goal a b c) :
    ∀ {a b c}, Need P a b c → c≤L a b+4 → Goal a b c := by
  intro a b c h hc
  by_cases hf : (a,c)=(5,b+1)
  · injection hf with ha hb
    subst a
    subst c
    exact short_five_plus_one136 h.strict.ordered₁
  · exact hrest h hc hf

#print axioms short_five_seeds136
#print axioms short_five_plus_one136
#print axioms early_of_except_short_five136
end RectangularH3.Backwards107
