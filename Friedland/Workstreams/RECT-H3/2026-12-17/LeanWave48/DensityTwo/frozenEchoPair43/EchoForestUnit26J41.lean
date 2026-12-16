import EchoForestA26J2Q37Chain39
import EchoForestA26J2Q38Chain39
import EchoForestUnit25J41

/-! All widths on the unit-offset layer, directly from two actual
  finite witnesses; no first-axis insertion is needed in this base case. -/
namespace RectangularH3.Wide29.Forest39.Splice
open Raster

theorem line26 : ∀ q, 41≤q → Scaled 26 q (2*q+1) 1 (q-24) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  exact every (s:=24) (j:=2) (q:=37)
    (A26J2Q37Chain.checked.redeem rfl rfl rfl)
    (A26J2Q38Chain.checked.redeem rfl rfl rfl)

variable {a b c : ℕ}

theorem unit26 (H : Strict 26 b c)
    (he : deficit 26 b c=2*(b+24)+1) :
    GridSpan 26 b c (expected 26 b c) :=
  Invoice.upright (s:=24) H (by decide) he line26

theorem unit_pair (H : Strict a b c) (lo : 25≤a) (hi : a≤26)
    (he : deficit a b c=2*L a b+1) : GridSpan a b c (expected a b c) := by
  have e : L a b=b+(a-2) := by unfold L; omega
  rw [e] at he
  rcases (show a=25 ∨ a=26 by omega) with rfl|rfl
  · exact unit25 H he
  exact unit26 H he

theorem unit_pair_span (H : Strict a b c) (lo : 25≤a) (hi : a≤26)
    (he : deficit a b c=2*L a b+1) : SpanAt a b c :=
  complex_of_grid (unit_pair H lo hi he)

#print axioms line26
#print axioms unit26
#print axioms unit_pair
#print axioms unit_pair_span
end RectangularH3.Wide29.Forest39.Splice
