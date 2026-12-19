import CoreFanCert36W200Prep288HJ0B00

namespace RectangularH3.FortyEight.SmallWide.Certificate36W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 4000000 in
theorem prepHJ0288 : (U * J) = (0 : Matrix (Unselected149 17 9 × Fin 1) (Fin 3) (ZMod 1009)) := by
  apply Matrix.ext
  intro i j
  apply ZMod.val_injective
  obtain ⟨i, rfl⟩ := unselectedRow_surj288 i
  let Q := fun v : Fin 8 => ((U * J) (unselectedRow288 v) j).val = ((0 : Matrix (Unselected149 17 9 × Fin 1) (Fin 3) (ZMod 1009)) (unselectedRow288 v) j).val
  change Q i
  have hs (b : Fin 1) : i.val / 8 = b.val → Q i := by
    fin_cases b
    · intro h
      change i.val / 8 = 0 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-0,by omega⟩
      have hk : (⟨0+k.val,by have ht := k.isLt; omega⟩ : Fin 8) = i := by
        apply Fin.ext
        dsimp [k]
        omega
      have hb := prepHJ0288_0 k j
      have hb' : Q ⟨0+k.val,by have ht := k.isLt; omega⟩ := hb
      rw [hk] at hb'
      exact hb'
  exact hs ⟨i.val/8,by have hi := i.isLt; omega⟩ rfl
#print axioms prepHJ0288

end RectangularH3.FortyEight.SmallWide.Certificate36W200
