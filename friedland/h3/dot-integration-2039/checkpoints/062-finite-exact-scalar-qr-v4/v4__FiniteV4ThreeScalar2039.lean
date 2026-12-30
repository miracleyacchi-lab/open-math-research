import FiniteScalarCuts9852039V2

/-! Source-only original THREE V.4 last3 scalar premises, not a geometry
    proof or assertion of true residual membership. Each conditional
    GridSpan theorem consumes the exact actual bad→same w,p inequalities
    of grid_of_scalarCuts9852039, j=5, with no native alias assumption. -/
open RectangularH3
namespace RectangularH3.DotFiniteNarrow2039
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
local notation "pay" => RectangularH3.Upper.Ridge.pay700
local notation "screen" => RectangularH3.Upper.Ridge.screen705
local notation "charge" => RectangularH3.Upper.Ridge.charge705
local notation "tests" => RectangularH3.V24U2.twoTests

/-- Exact finite width-ten reformulation of the old screen705 at j=5. -/
theorem screen5_of_fin2039 {l E c r : ℕ}
    (h : ∀ w : Fin 10, tests E c r w.val (charge l 5 w.val)) :
    screen l E c r 5 := by
  unfold RectangularH3.Upper.Ridge.screen705
  intro w hw
  exact h ⟨w,by omega⟩

theorem v4_scalar_25_125_2039 :
    pay (L 25 25) (deficit 25 25 125) 125 5 ∧
    screen (L 25 25) (deficit 25 25 125) 125 (expected 25 25 125) 5 := by
  constructor
  · unfold RectangularH3.Upper.Ridge.pay700
    decide +kernel
  · apply screen5_of_fin2039
    unfold RectangularH3.V24U2.twoTests
    decide +kernel

theorem v4_scalar_25_124_2039 :
    pay (L 25 25) (deficit 25 25 124) 124 5 ∧
    screen (L 25 25) (deficit 25 25 124) 124 (expected 25 25 124) 5 := by
  constructor
  · unfold RectangularH3.Upper.Ridge.pay700
    decide +kernel
  · apply screen5_of_fin2039
    unfold RectangularH3.V24U2.twoTests
    decide +kernel

theorem v4_scalar_27_154_2039 :
    pay (L 27 27) (deficit 27 27 154) 154 5 ∧
    screen (L 27 27) (deficit 27 27 154) 154 (expected 27 27 154) 5 := by
  constructor
  · unfold RectangularH3.Upper.Ridge.pay700
    decide +kernel
  · apply screen5_of_fin2039
    unfold RectangularH3.V24U2.twoTests
    decide +kernel

/-- Exact required geometric input to the accepted scalar endpoint at j=5.
    Merely checking records, modular rank, or a weak row bank does not prove
    this condition. The same w,p must come from the actual failed GridSpan. -/
def V4Geometry2039 (a b c : ℕ) : Prop :=
  ¬GridSpan a b c (expected a b c) → ∃w p : ℕ,
    w≤p ∧ p≤deficit a b c ∧
    (10≤w → w≤L a b ∧
      1+expected a b c*w-c*p+(p-w)*(L a b-w)≤w*(deficit a b c-p) ∧
      1+expected a b c*w-c*p+6*(L a b-w)*(p-w)≤p*(deficit a b c-p)) ∧
    (w<10 → 1+expected a b c*w-c*p+charge (L a b) 5 w*(p-w)≤p*(deficit a b c-p))

theorem v4_grid_25_125_2039 (g : V4Geometry2039 25 25 125) :
    GridSpan 25 25 125 452 := by
  have h := grid_of_scalarCuts9852039 (a:=25) (b:=25) (c:=125) (j:=5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    v4_scalar_25_125_2039.1 v4_scalar_25_125_2039.2 g
  have eq : expected 25 25 125=452 := by decide +kernel
  rwa [eq] at h

theorem v4_grid_25_124_2039 (g : V4Geometry2039 25 25 124) :
    GridSpan 25 25 124 451 := by
  have h := grid_of_scalarCuts9852039 (a:=25) (b:=25) (c:=124) (j:=5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    v4_scalar_25_124_2039.1 v4_scalar_25_124_2039.2 g
  have eq : expected 25 25 124=451 := by decide +kernel
  rwa [eq] at h

theorem v4_grid_27_154_2039 (g : V4Geometry2039 27 27 154) :
    GridSpan 27 27 154 545 := by
  have h := grid_of_scalarCuts9852039 (a:=27) (b:=27) (c:=154) (j:=5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    v4_scalar_27_154_2039.1 v4_scalar_27_154_2039.2 g
  have eq : expected 27 27 154=545 := by decide +kernel
  rwa [eq] at h

#print axioms screen5_of_fin2039
#print axioms v4_scalar_25_125_2039
#print axioms v4_scalar_25_124_2039
#print axioms v4_scalar_27_154_2039
#print axioms v4_grid_25_125_2039
#print axioms v4_grid_25_124_2039
#print axioms v4_grid_27_154_2039
end RectangularH3.DotFiniteNarrow2039
