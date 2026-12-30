import QRFixedKey15CompactInverseRawV3_2039
open Matrix
open scoped BigOperators
namespace RectangularH3.FAOriginalQR2039.FixedKey15Packed
open RectangularH3.FBOriginalV24
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem IMdotPart64 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+64, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+64, by omega⟩ : Fin 112)+1073741824^(⟨i.val+64, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart64
theorem IMdotPart72 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+72, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+72, by omega⟩ : Fin 112)+1073741824^(⟨i.val+72, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart72
theorem IMdotPart80 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+80, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+80, by omega⟩ : Fin 112)+1073741824^(⟨i.val+80, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart80
theorem IMdotPart88 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+88, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+88, by omega⟩ : Fin 112)+1073741824^(⟨i.val+88, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart88
end RectangularH3.FAOriginalQR2039.FixedKey15Packed
