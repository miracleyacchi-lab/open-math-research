import FBActualAmbientOrbitFinalV9_2039
import QROriginalNumericalCoreV6_2039
namespace RectangularH3.FAOriginalQR2039
open Matrix RectangularH3.FBOriginalV24 RectangularH3.PaperPencil
set_option autoImplicit false
theorem qrNumericalOrbit_of_full_ambient2039 {a b c r : Nat} {M R B O : Type} [Fintype M] [Fintype R] [Fintype B] [Fintype O] [DecidableEq M] [DecidableEq O] :
    ∀     (ax:M⊕R≃Fin a) (bx:M⊕B≃Fin b) (tag:M⊕O≃Fin r) (_e:(Fin a × Fin b)≃(Fin r ⊕ Fin (a*b-r)))
    (X:O→Fin a→ℂ) (Y:O→Fin b→ℂ),
    (Function.Surjective (ambientRadial (fbRadialX ax tag X) (fbRadialY bx tag Y)).mulVec) →
    (Function.Surjective (ambientPhysicalMatrix X Y (fbRadialX ax tag X) (fbRadialY bx tag Y)
      (physicalFreeCell ax bx) (physicalPrivateCell ax bx) (physicalOwnerA ax) (physicalOwnerB bx)).mulVec) →
    QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) (fbTagMark tag) := by
  intro ax bx tag e X Y hR hM
  exact qrNumericalOrbit_to_poly2039 (c:=c) (fbTagMark tag)
    (fbActualOrbit_of_full_ambient2039 ax bx tag e X Y hR hM)
#check @qrNumericalOrbit_of_full_ambient2039
#print axioms qrNumericalOrbit_of_full_ambient2039
end RectangularH3.FAOriginalQR2039
