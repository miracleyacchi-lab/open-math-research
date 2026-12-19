import CoreFanCert42W200Prep288HFLB00
import CoreFanCert42W200Prep288HFLB01
import CoreFanCert42W200Prep288HFLB02
import CoreFanCert42W200Prep288HFLB03

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 4000000 in
theorem prepHFL288 : (FL * F) = (1 : Matrix (Fin 13) (Fin 13) (ZMod 1009)) := by
  apply Matrix.ext
  intro i j
  apply ZMod.val_injective
  let Q := fun v : Fin 13 => ((FL * F) v j).val = ((1 : Matrix (Fin 13) (Fin 13) (ZMod 1009)) v j).val
  change Q i
  have hs (b : Fin 4) : i.val / 4 = b.val → Q i := by
    fin_cases b
    · intro h
      change i.val / 4 = 0 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-0,by omega⟩
      have hk : (⟨0+k.val,by have ht := k.isLt; omega⟩ : Fin 13) = i := by
        apply Fin.ext
        dsimp [k]
        omega
      have hb := prepHFL288_0 k j
      have hb' : Q ⟨0+k.val,by have ht := k.isLt; omega⟩ := hb
      rw [hk] at hb'
      exact hb'
    · intro h
      change i.val / 4 = 1 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-4,by omega⟩
      have hk : (⟨4+k.val,by have ht := k.isLt; omega⟩ : Fin 13) = i := by
        apply Fin.ext
        dsimp [k]
        omega
      have hb := prepHFL288_1 k j
      have hb' : Q ⟨4+k.val,by have ht := k.isLt; omega⟩ := hb
      rw [hk] at hb'
      exact hb'
    · intro h
      change i.val / 4 = 2 at h
      have hlt := i.isLt
      let k : Fin 4 := ⟨i.val-8,by omega⟩
      have hk : (⟨8+k.val,by have ht := k.isLt; omega⟩ : Fin 13) = i := by
        apply Fin.ext
        dsimp [k]
        omega
      have hb := prepHFL288_2 k j
      have hb' : Q ⟨8+k.val,by have ht := k.isLt; omega⟩ := hb
      rw [hk] at hb'
      exact hb'
    · intro h
      change i.val / 4 = 3 at h
      have hlt := i.isLt
      let k : Fin 1 := ⟨i.val-12,by omega⟩
      have hk : (⟨12+k.val,by have ht := k.isLt; omega⟩ : Fin 13) = i := by
        apply Fin.ext
        dsimp [k]
        omega
      have hb := prepHFL288_3 k j
      have hb' : Q ⟨12+k.val,by have ht := k.isLt; omega⟩ := hb
      rw [hk] at hb'
      exact hb'
  exact hs ⟨i.val/4,by have hi := i.isLt; omega⟩ rfl
#print axioms prepHFL288

end RectangularH3.FortyEight.SmallWide.Certificate42W200
