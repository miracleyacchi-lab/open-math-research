import CoreFanCert42W200Prep288HJ1B00

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 4000000 in
theorem prepHJ1288 : (JL * J) = (1 : Matrix (Fin 5) (Fin 5) (ZMod 1009)) := by
  apply Matrix.ext
  intro i j
  apply ZMod.val_injective
  let Q := fun v : Fin 5 => ((JL * J) v j).val = ((1 : Matrix (Fin 5) (Fin 5) (ZMod 1009)) v j).val
  change Q i
  have hs (b : Fin 1) : i.val / 8 = b.val → Q i := by
    fin_cases b
    · intro h
      change i.val / 8 = 0 at h
      have hlt := i.isLt
      let k : Fin 5 := ⟨i.val-0,by omega⟩
      have hk : (⟨0+k.val,by have ht := k.isLt; omega⟩ : Fin 5) = i := by
        apply Fin.ext
        dsimp [k]
        omega
      have hb := prepHJ1288_0 k j
      have hb' : Q ⟨0+k.val,by have ht := k.isLt; omega⟩ := hb
      rw [hk] at hb'
      exact hb'
  exact hs ⟨i.val/8,by have hi := i.isLt; omega⟩ rfl
#print axioms prepHJ1288

end RectangularH3.FortyEight.SmallWide.Certificate42W200
