import Centered157OrderedGuard1352

namespace RectangularH3.Backwards107.Centered157Native1352
open ShortPencil.Wide

/-- Isolated arithmetic scope using a necessary guard at every original
cut.  This declaration does not redefine or impersonate the official
Scope name; the original-specialized consumer also checks equality of
the ordered original chain with the official definition. -/
def wider : Guard → PointScope
  | .gap => fun a b c => c=a+b+1
  | .otherA => fun a _ _ => a≠25
  | .otherB47 => fun _ b _ => b=47
  | .seven => fun a b _ => b=26 ∨ a=41 ∨ a=42
  | .pencilSpare => fun a b c =>
      ShortPencil.Wide.Certified a b c ∨
      b*c ≤ expected a b c+(expected a b c/a)*L b c ∨
      a*c ≤ expected a b c+(expected a b c/b)*L a c
  | .matching => Boundary.Matching.Covers
  | .low => fun a b c => deficit a b c ≤ L a b+9
  | .second => fun a b c => deficit a b c = L a b+2
  | .half => fun a b c => 2*deficit a b c ≤ 3*b
  | .wide => fun _ b _ => 350 ≤ b
  | .static => fun a b c => deficit a b c ≤ 2*L a b
  | .quota => fun _ b _ => 348 ≤ b/2
  | .remainder => fun a b c => 2*(deficit a b c-L a b) ≤ L a b
  | .odd => fun a b c =>
      let r := expected a b c
      OddGate2320 a b c r ∨ OddGate2320 a c b r ∨ OddGate2320 b c a r
  | .mixed => fun a b c =>
      let r := expected a b c
      MixedThreeGate2342 a b c r ∨ MixedThreeGate2342 a c b r ∨
        MixedThreeGate2342 b c a r

theorem wider_readback1352 (g : Guard) : wider g 25 76 157 = guard g := by
  cases g <;> rfl

theorem wider_necessary1352 (gs : List Guard) : NecessaryAt157 (gs.map wider) gs := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih =>
      exact .cons (fun h => (wider_readback1352 g).mp h) ih

def widerP37Arithmetic1352 : PointScope :=
  PointCuts (fun _ _ _ => True) (p37OrderedGuards1352.map wider)

theorem isolated_centered_157_native_1352 :
    Strict 25 76 157 ∧ widerP37Arithmetic1352 25 76 157 ∧
      PointCap widerP37Arithmetic1352 25 76 157 :=
  original_ancestor_consumer1352 (wider_necessary1352 p37OrderedGuards1352)

end RectangularH3.Backwards107.Centered157Native1352
