import PairClass34
import OddReduction29
import Mathlib.Tactic.FinCases
import TernaryTangent
import TernaryParts
import Paired4_10_20Plane0
import Paired4_10_20Plane1
import Paired4_10_20Plane2
import Paired4_10_20Plane3

namespace RectangularH3.Ternary.Paired4_10_20

theorem witnessCheck : check D 4 10 20 25 = true := by
  unfold check
  apply checked_of_each
  intro i
  fin_cases i
  · exact plane0
  · exact plane1
  · exact plane2
  · exact plane3

theorem exact_grid : GridSpan 4 10 20 (expected 4 10 20) :=
  ternary_grid (by decide) witnessCheck

#print axioms witnessCheck
#print axioms exact_grid
end RectangularH3.Ternary.Paired4_10_20

namespace RectangularH3.Four.PairedArithmetic
open Bins.Shape.Opposite.Asym
theorem first_paired {b c : ℕ} (h : Paired b c) (hb : b≤15) :
    (b=10 ∧ c=20) ∨ (b=12 ∧ c=18) ∨ (b=13 ∧ c=26) := by
  obtain ⟨D,k,l,δ,h₁,h₂,_,hd,hd',hk,_,_,hg,hs,_⟩ := h
  exact first_deficits h₁ rfl h₂ hk hd hd' hg hs hb

theorem through_eleven {b c : ℕ} (h : Strict 4 b c) (hb : b≤11) :
    GridSpan 4 b c (expected 4 b c) := by
  by_cases hp : Paired b c
  · rcases first_paired hp (by omega) with ⟨rfl,rfl⟩|hk|hk
    · exact Ternary.Paired4_10_20.exact_grid
    · omega
    · omega
  · exact outside_paired h hp

theorem small_except_two {b c : ℕ} (h : Strict 4 b c) (hb : b≤15)
    (h₁ : ¬(b=12 ∧ c=18)) (h₂ : ¬(b=13 ∧ c=26)) :
    GridSpan 4 b c (expected 4 b c) := by
  by_cases hp : Paired b c
  · obtain ⟨rfl,rfl⟩ := (first_paired hp hb).resolve_right (not_or.mpr ⟨h₁,h₂⟩)
    exact Ternary.Paired4_10_20.exact_grid
  · exact outside_paired h hp

#print axioms first_paired
#print axioms through_eleven
#print axioms small_except_two
end RectangularH3.Four.PairedArithmetic
