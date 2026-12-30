import QRFixedKey14CompactInverseRawV3_2039
open Matrix
open scoped BigOperators
namespace RectangularH3.FAOriginalQR2039.FixedKey14Packed
open RectangularH3.FBOriginalV24
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem IMQSpreadPart0 : ∀ i : Fin 16, IMPQ (⟨i.val+0, by omega⟩ : Fin 112)=spreadDigits 131072 1073741824 112 (IMQRow (⟨i.val+0, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMQSpreadPart16 : ∀ i : Fin 16, IMPQ (⟨i.val+16, by omega⟩ : Fin 112)=spreadDigits 131072 1073741824 112 (IMQRow (⟨i.val+16, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMQSpreadPart32 : ∀ i : Fin 16, IMPQ (⟨i.val+32, by omega⟩ : Fin 112)=spreadDigits 131072 1073741824 112 (IMQRow (⟨i.val+32, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMQSpreadPart48 : ∀ i : Fin 16, IMPQ (⟨i.val+48, by omega⟩ : Fin 112)=spreadDigits 131072 1073741824 112 (IMQRow (⟨i.val+48, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMQSpreadPart64 : ∀ i : Fin 16, IMPQ (⟨i.val+64, by omega⟩ : Fin 112)=spreadDigits 131072 1073741824 112 (IMQRow (⟨i.val+64, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMQSpreadPart80 : ∀ i : Fin 16, IMPQ (⟨i.val+80, by omega⟩ : Fin 112)=spreadDigits 131072 1073741824 112 (IMQRow (⟨i.val+80, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMQSpreadPart96 : ∀ i : Fin 16, IMPQ (⟨i.val+96, by omega⟩ : Fin 112)=spreadDigits 131072 1073741824 112 (IMQRow (⟨i.val+96, by omega⟩ : Fin 112)) := by decide +kernel
theorem IMQSpread : ∀ i : Fin 112, IMPQ i = spreadDigits 131072 1073741824 112 (IMQRow i) := by
  intro i
  by_cases hi0 : i.val < 16
  · let t : Fin 16 := ⟨i.val-0,by omega⟩
    have eq : (⟨t.val+0,by omega⟩ : Fin 112)=i := by
      apply Fin.ext
      dsimp [t]
      omega
    have h := IMQSpreadPart0 t
    rw [eq] at h
    exact h
  ·
    by_cases hi16 : i.val < 32
    · let t : Fin 16 := ⟨i.val-16,by omega⟩
      have eq : (⟨t.val+16,by omega⟩ : Fin 112)=i := by
        apply Fin.ext
        dsimp [t]
        omega
      have h := IMQSpreadPart16 t
      rw [eq] at h
      exact h
    ·
      by_cases hi32 : i.val < 48
      · let t : Fin 16 := ⟨i.val-32,by omega⟩
        have eq : (⟨t.val+32,by omega⟩ : Fin 112)=i := by
          apply Fin.ext
          dsimp [t]
          omega
        have h := IMQSpreadPart32 t
        rw [eq] at h
        exact h
      ·
        by_cases hi48 : i.val < 64
        · let t : Fin 16 := ⟨i.val-48,by omega⟩
          have eq : (⟨t.val+48,by omega⟩ : Fin 112)=i := by
            apply Fin.ext
            dsimp [t]
            omega
          have h := IMQSpreadPart48 t
          rw [eq] at h
          exact h
        ·
          by_cases hi64 : i.val < 80
          · let t : Fin 16 := ⟨i.val-64,by omega⟩
            have eq : (⟨t.val+64,by omega⟩ : Fin 112)=i := by
              apply Fin.ext
              dsimp [t]
              omega
            have h := IMQSpreadPart64 t
            rw [eq] at h
            exact h
          ·
            by_cases hi80 : i.val < 96
            · let t : Fin 16 := ⟨i.val-80,by omega⟩
              have eq : (⟨t.val+80,by omega⟩ : Fin 112)=i := by
                apply Fin.ext
                dsimp [t]
                omega
              have h := IMQSpreadPart80 t
              rw [eq] at h
              exact h
            ·
              let t : Fin 16 := ⟨i.val-96,by omega⟩
              have eq : (⟨t.val+96,by omega⟩ : Fin 112)=i := by
                apply Fin.ext
                dsimp [t]
                omega
              have h := IMQSpreadPart96 t
              rw [eq] at h
              exact h
#print axioms IMQSpread
end RectangularH3.FAOriginalQR2039.FixedKey14Packed
