import QRFixedKey14CompactInverseRawV3_2039
open Matrix
open scoped BigOperators
namespace RectangularH3.FAOriginalQR2039.FixedKey14Packed
open RectangularH3.FBOriginalV24
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem IMdotPart96 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+96, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+96, by omega⟩ : Fin 112)+1073741824^(⟨i.val+96, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart96
theorem IMdotPart104 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+104, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+104, by omega⟩ : Fin 112)+1073741824^(⟨i.val+104, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart104
end RectangularH3.FAOriginalQR2039.FixedKey14Packed
