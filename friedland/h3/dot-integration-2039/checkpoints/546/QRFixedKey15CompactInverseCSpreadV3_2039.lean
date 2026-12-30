import QRFixedKey15CompactInverseRawV3_2039
open Matrix
open scoped BigOperators
namespace RectangularH3.FAOriginalQR2039.FixedKey15Packed
open RectangularH3.FBOriginalV24
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem IMCSpreadPart0 : ∀ i : Fin 16, IMPC (⟨i.val+0, by omega⟩ : Fin 112)=spreadDigits 1024 1073741824 112 (IMCRow (⟨i.val+0, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMCSpreadPart16 : ∀ i : Fin 16, IMPC (⟨i.val+16, by omega⟩ : Fin 112)=spreadDigits 1024 1073741824 112 (IMCRow (⟨i.val+16, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMCSpreadPart32 : ∀ i : Fin 16, IMPC (⟨i.val+32, by omega⟩ : Fin 112)=spreadDigits 1024 1073741824 112 (IMCRow (⟨i.val+32, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMCSpreadPart48 : ∀ i : Fin 16, IMPC (⟨i.val+48, by omega⟩ : Fin 112)=spreadDigits 1024 1073741824 112 (IMCRow (⟨i.val+48, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMCSpreadPart64 : ∀ i : Fin 16, IMPC (⟨i.val+64, by omega⟩ : Fin 112)=spreadDigits 1024 1073741824 112 (IMCRow (⟨i.val+64, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMCSpreadPart80 : ∀ i : Fin 16, IMPC (⟨i.val+80, by omega⟩ : Fin 112)=spreadDigits 1024 1073741824 112 (IMCRow (⟨i.val+80, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMCSpreadPart96 : ∀ i : Fin 16, IMPC (⟨i.val+96, by omega⟩ : Fin 112)=spreadDigits 1024 1073741824 112 (IMCRow (⟨i.val+96, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMCSpread : ∀ i : Fin 112, IMPC i = spreadDigits 1024 1073741824 112 (IMCRow i) := by
  intro i
  by_cases hi0 : i.val < 16
  · let t : Fin 16 := ⟨i.val-0,by omega⟩
    have eq : (⟨t.val+0,by omega⟩ : Fin 112)=i := by
      apply Fin.ext
      dsimp [t]
      omega
    have h := IMCSpreadPart0 t
    rw [eq] at h
    exact h
  ·
    by_cases hi16 : i.val < 32
    · let t : Fin 16 := ⟨i.val-16,by omega⟩
      have eq : (⟨t.val+16,by omega⟩ : Fin 112)=i := by
        apply Fin.ext
        dsimp [t]
        omega
      have h := IMCSpreadPart16 t
      rw [eq] at h
      exact h
    ·
      by_cases hi32 : i.val < 48
      · let t : Fin 16 := ⟨i.val-32,by omega⟩
        have eq : (⟨t.val+32,by omega⟩ : Fin 112)=i := by
          apply Fin.ext
          dsimp [t]
          omega
        have h := IMCSpreadPart32 t
        rw [eq] at h
        exact h
      ·
        by_cases hi48 : i.val < 64
        · let t : Fin 16 := ⟨i.val-48,by omega⟩
          have eq : (⟨t.val+48,by omega⟩ : Fin 112)=i := by
            apply Fin.ext
            dsimp [t]
            omega
          have h := IMCSpreadPart48 t
          rw [eq] at h
          exact h
        ·
          by_cases hi64 : i.val < 80
          · let t : Fin 16 := ⟨i.val-64,by omega⟩
            have eq : (⟨t.val+64,by omega⟩ : Fin 112)=i := by
              apply Fin.ext
              dsimp [t]
              omega
            have h := IMCSpreadPart64 t
            rw [eq] at h
            exact h
          ·
            by_cases hi80 : i.val < 96
            · let t : Fin 16 := ⟨i.val-80,by omega⟩
              have eq : (⟨t.val+80,by omega⟩ : Fin 112)=i := by
                apply Fin.ext
                dsimp [t]
                omega
              have h := IMCSpreadPart80 t
              rw [eq] at h
              exact h
            ·
              let t : Fin 16 := ⟨i.val-96,by omega⟩
              have eq : (⟨t.val+96,by omega⟩ : Fin 112)=i := by
                apply Fin.ext
                dsimp [t]
                omega
              have h := IMCSpreadPart96 t
              rw [eq] at h
              exact h
#print axioms IMCSpread
end RectangularH3.FAOriginalQR2039.FixedKey15Packed
