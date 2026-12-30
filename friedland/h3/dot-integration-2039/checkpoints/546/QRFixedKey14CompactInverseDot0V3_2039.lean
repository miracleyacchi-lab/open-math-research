import QRFixedKey14CompactInverseRawV3_2039
open Matrix
open scoped BigOperators
namespace RectangularH3.FAOriginalQR2039.FixedKey14Packed
open RectangularH3.FBOriginalV24
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem IMdotPart0 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+0, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+0, by omega⟩ : Fin 112)+1073741824^(⟨i.val+0, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart0
theorem IMdotPart8 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+8, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+8, by omega⟩ : Fin 112)+1073741824^(⟨i.val+8, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart8
theorem IMdotPart16 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+16, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+16, by omega⟩ : Fin 112)+1073741824^(⟨i.val+16, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart16
theorem IMdotPart24 : ∀ i : Fin 8, packedRowDot 1024 112 (MnatData[(⟨i.val+24, by omega⟩ : Fin 112).val]!) IMPC=1009*IMPQ (⟨i.val+24, by omega⟩ : Fin 112)+1073741824^(⟨i.val+24, by omega⟩ : Fin 112).val := by decide +kernel
#print axioms IMdotPart24
end RectangularH3.FAOriginalQR2039.FixedKey14Packed
