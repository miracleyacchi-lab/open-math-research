import CoreFanCert39W200Inverse286B00
import CoreFanCert39W200Inverse286B01
import CoreFanCert39W200Inverse286B02
import CoreFanCert39W200Inverse286B03
import CoreFanCert39W200Inverse286B04
import CoreFanCert39W200Inverse286B05
import CoreFanCert39W200Inverse286B06
import CoreFanCert39W200Inverse286B07
import CoreFanCert39W200Inverse286B08
import CoreFanCert39W200Inverse286B09
import CoreFanCert39W200Inverse286B10
import CoreFanCert39W200Inverse286B11
import CoreFanCert39W200Inverse286B12
import CoreFanCert39W200Inverse286B13
import CoreFanCert39W200Inverse286B14
import CoreFanCert39W200Inverse286B15
import CoreFanCert39W200Inverse286B16
import CoreFanCert39W200Inverse286B17
import CoreFanCert39W200Inverse286B18

namespace RectangularH3.FortyEight.SmallWide.Certificate39W200

set_option maxHeartbeats 4000000 in
theorem wholeInverse286 (i j : Fin 152) :
    corePackedRowsDot233 152 inverseRows236 pivotCols236 i.val j.val =
      if i=j then 1 else 0 := by
  have hv : (i.val = j.val) ↔ i=j := Fin.val_inj
  have heq : (if i = j then (1:ℕ) else 0) = (if i.val = j.val then 1 else 0) := by
    by_cases h : i=j <;> simp [hv,h]
  rw [heq]
  let Q := fun v : ℕ => corePackedRowsDot233 152 inverseRows236 pivotCols236 v j.val =
      if v=j.val then 1 else 0
  change Q i.val
  have hs (b : Fin 19) : i.val / 8 = b.val → Q i.val := by
    fin_cases b
    · intro h
      change i.val / 8 = 0 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-0,by omega⟩
      have hk : 0+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_0 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 1 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-8,by omega⟩
      have hk : 8+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_1 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 2 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-16,by omega⟩
      have hk : 16+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_2 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 3 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-24,by omega⟩
      have hk : 24+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_3 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 4 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-32,by omega⟩
      have hk : 32+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_4 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 5 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-40,by omega⟩
      have hk : 40+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_5 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 6 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-48,by omega⟩
      have hk : 48+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_6 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 7 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-56,by omega⟩
      have hk : 56+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_7 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 8 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-64,by omega⟩
      have hk : 64+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_8 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 9 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-72,by omega⟩
      have hk : 72+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_9 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 10 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-80,by omega⟩
      have hk : 80+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_10 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 11 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-88,by omega⟩
      have hk : 88+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_11 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 12 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-96,by omega⟩
      have hk : 96+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_12 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 13 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-104,by omega⟩
      have hk : 104+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_13 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 14 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-112,by omega⟩
      have hk : 112+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_14 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 15 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-120,by omega⟩
      have hk : 120+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_15 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 16 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-128,by omega⟩
      have hk : 128+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_16 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 17 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-136,by omega⟩
      have hk : 136+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_17 k j
      rw [hk] at hb
      exact hb
    · intro h
      change i.val / 8 = 18 at h
      have hlt := i.isLt
      let k : Fin 8 := ⟨i.val-144,by omega⟩
      have hk : 144+k.val = i.val := by dsimp [k]; omega
      have hb := blockSound286_18 k j
      rw [hk] at hb
      exact hb
  exact hs ⟨i.val/8, by have h := i.isLt; omega⟩ rfl
#print axioms wholeInverse286

end RectangularH3.FortyEight.SmallWide.Certificate39W200
