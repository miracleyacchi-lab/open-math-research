import GF3Wide73940Owner12C1

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner12

theorem owner12_arm_tail (i : Fin 273) (j : Fin 46) (h₀ : 200 ≤ i.val) :
    repr A i j % 3 = armsN x y 7 39 12 i j % 3 := by
  by_cases h : i.val < 240
  · exact checkedOwnerArmWindow relarm200 h₀ h i.isLt
  · exact checkedOwnerArmWindow relarm240 (by omega) (by omega) i.isLt

theorem owner12_flat_prefix (i : Fin 143) (j : Fin 145) (hi : i.val < 120) :
    repr J i j % 3 = flatN G S 46 i j % 3 := by
  by_cases h₀ : i.val < 40
  · exact checkedFlatWindows relflat0 (by omega) h₀ j.isLt
  by_cases h₁ : i.val < 80
  · exact checkedFlatWindows relflat40 (by omega) h₁ j.isLt
  · exact checkedFlatWindows relflat80 (by omega) (by omega) j.isLt

#print axioms owner12_arm_tail
#print axioms owner12_flat_prefix
end RectangularH3.Packed3Fast.GF3Wide73940Owner12
