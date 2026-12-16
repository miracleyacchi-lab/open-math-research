import PairFirst34
import Paired4_12_18Plane0
import Paired4_12_18Plane1
import Paired4_12_18Plane2
import Paired4_12_18Plane3
import Paired4_13_26Plane0
import Paired4_13_26Plane1
import Paired4_13_26Plane2
import Paired4_13_26Plane3

namespace RectangularH3.Ternary.Paired4_12_18

theorem witnessCheck : check D 4 12 18 27 = true := by
  unfold check
  apply checked_of_each
  intro i
  fin_cases i
  · exact plane0
  · exact plane1
  · exact plane2
  · exact plane3

theorem exact_grid : GridSpan 4 12 18 (expected 4 12 18) :=
  ternary_grid (by decide) witnessCheck

#print axioms witnessCheck
#print axioms exact_grid
end RectangularH3.Ternary.Paired4_12_18

namespace RectangularH3.Ternary.Paired4_13_26

theorem witnessCheck : check D 4 13 26 33 = true := by
  unfold check
  apply checked_of_each
  intro i
  fin_cases i
  · exact plane0
  · exact plane1
  · exact plane2
  · exact plane3

theorem exact_grid : GridSpan 4 13 26 (expected 4 13 26) :=
  ternary_grid (by decide) witnessCheck

#print axioms witnessCheck
#print axioms exact_grid
end RectangularH3.Ternary.Paired4_13_26

namespace RectangularH3.Four.PairedArithmetic
open Bins.Shape.Opposite.Asym

theorem positive_second : Strict 4 12 18 ∧ Paired 12 18 :=
  ⟨⟨by decide,by decide,by decide,by decide⟩,1,10,4,1,by decide⟩

theorem positive_third : Strict 4 13 26 ∧ Paired 13 26 :=
  ⟨⟨by decide,by decide,by decide,by decide⟩,3,9,9,1,by decide⟩

theorem through_fifteen {b c : ℕ} (h : Strict 4 b c) (hb : b≤15) :
    GridSpan 4 b c (expected 4 b c) := by
  by_cases hp : Paired b c
  · rcases first_paired hp hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Ternary.Paired4_10_20.exact_grid
    · exact Ternary.Paired4_12_18.exact_grid
    · exact Ternary.Paired4_13_26.exact_grid
  · exact outside_paired h hp

theorem after_fifteen :
    (∀ b c : ℕ, Strict 4 b c → GridSpan 4 b c (expected 4 b c)) ↔
    (∀ b c : ℕ, Strict 4 b c → 16≤b → Paired b c → GridSpan 4 b c (expected 4 b c)) := by
  refine ⟨fun h b c hs _ _ => h b c hs,?_⟩
  intro h
  apply four_iff_paired.mpr
  intro b c hs hp
  rcases Nat.lt_or_ge b 16 with hb|hb
  · exact through_fifteen hs (by omega)
  · exact h b c hs hb hp

#print axioms positive_second
#print axioms positive_third
#print axioms through_fifteen
#print axioms after_fifteen
end RectangularH3.Four.PairedArithmetic
