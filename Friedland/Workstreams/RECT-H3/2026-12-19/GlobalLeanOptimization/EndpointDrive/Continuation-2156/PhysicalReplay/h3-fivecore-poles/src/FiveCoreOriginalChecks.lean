import FiveCore_sameARankZero
import FiveCore_diffAARankZero
import FiveCore_diffABpRankZero
import FiveCore_diffBpARankZero
import FiveCore_sameBpPackedSplit
import FiveCore_diffBpBpPackedSplit
import FiveCore_diffBpCRankZero
import FiveCore_diffCBpRankZero
import FiveCore_sameCRankZero
import FiveCore_diffCCRankZero

namespace RectangularH3.FiveCorePoles
open Matrix

/-- Exactly the ten same/private-block cases of the original program.
The packet count disallows both A–C orientations; they are not inferred. -/
inductive OriginalCase
  | sameA
  | diffAA
  | diffABp
  | diffBpA
  | sameBp
  | diffBpBp
  | diffBpC
  | diffCBp
  | sameC
  | diffCC

def OriginalCase.rows : OriginalCase → ℕ
  | .sameA => 35
  | .diffAA => 11
  | .diffABp => 23
  | .diffBpA => 21
  | .sameBp => 86
  | .diffBpBp => 44
  | .diffBpC => 23
  | .diffCBp => 21
  | .sameC => 29
  | .diffCC => 11

def OriginalCase.cols : OriginalCase → ℕ
  | .sameA => 8
  | .diffAA => 8
  | .diffABp => 20
  | .diffBpA => 14
  | .sameBp => 35
  | .diffBpBp => 35
  | .diffBpC => 21
  | .diffCBp => 15
  | .sameC => 9
  | .diffCC => 9

def OriginalCase.literal : (c : OriginalCase) → Matrix (Fin c.rows) (Fin c.cols) ℤ
  | .sameA => RectH3.Generated.FiveCore_sameA.cotangentInt
  | .diffAA => RectH3.Generated.FiveCore_diffAA.cotangentInt
  | .diffABp => RectH3.Generated.FiveCore_diffABp.cotangentInt
  | .diffBpA => RectH3.Generated.FiveCore_diffBpA.cotangentInt
  | .sameBp => RectH3.Generated.FiveCore_sameBp.cotangentInt
  | .diffBpBp => RectH3.Generated.FiveCore_diffBpBp.cotangentInt
  | .diffBpC => RectH3.Generated.FiveCore_diffBpC.cotangentInt
  | .diffCBp => RectH3.Generated.FiveCore_diffCBp.cotangentInt
  | .sameC => RectH3.Generated.FiveCore_sameC.cotangentInt
  | .diffCC => RectH3.Generated.FiveCore_diffCC.cotangentInt

theorem all_original_cotangents_char_zero (c : OriginalCase) :
    Function.Injective (c.literal.map (Int.castRingHom ℂ)).mulVec := by
  cases c with
  | sameA => exact RectH3.Generated.FiveCore_sameA.cotangentCharZero
  | diffAA => exact RectH3.Generated.FiveCore_diffAA.cotangentCharZero
  | diffABp => exact RectH3.Generated.FiveCore_diffABp.cotangentCharZero
  | diffBpA => exact RectH3.Generated.FiveCore_diffBpA.cotangentCharZero
  | sameBp => exact RectH3.Generated.FiveCore_sameBp.cotangentCharZero
  | diffBpBp => exact RectH3.Generated.FiveCore_diffBpBp.cotangentCharZero
  | diffBpC => exact RectH3.Generated.FiveCore_diffBpC.cotangentCharZero
  | diffCBp => exact RectH3.Generated.FiveCore_diffCBp.cotangentCharZero
  | sameC => exact RectH3.Generated.FiveCore_sameC.cotangentCharZero
  | diffCC => exact RectH3.Generated.FiveCore_diffCC.cotangentCharZero

#print axioms all_original_cotangents_char_zero
end RectangularH3.FiveCorePoles
