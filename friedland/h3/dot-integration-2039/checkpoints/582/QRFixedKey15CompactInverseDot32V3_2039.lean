import QRFixedKey15CompactInverseRawV3_2039
open Matrix
open scoped BigOperators
namespace RectangularH3.FAOriginalQR2039.FixedKey15Packed
open RectangularH3.FBOriginalV24
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem IMdotPart32 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+32, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+32, by omega⟩ : Fin 112)+1073741824^(⟨i.val+32, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart32
theorem IMdotPart40 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+40, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+40, by omega⟩ : Fin 112)+1073741824^(⟨i.val+40, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart40
theorem IMdotPart48 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+48, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+48, by omega⟩ : Fin 112)+1073741824^(⟨i.val+48, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart48
theorem IMdotPart56 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+56, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+56, by omega⟩ : Fin 112)+1073741824^(⟨i.val+56, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart56
end RectangularH3.FAOriginalQR2039.FixedKey15Packed
