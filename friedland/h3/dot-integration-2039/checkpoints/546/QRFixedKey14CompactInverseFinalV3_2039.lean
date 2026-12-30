import QRFixedKey14CompactInverseCSpreadV3_2039
import QRFixedKey14CompactInverseQSpreadV3_2039
import QRFixedKey14CompactInverseDot0V3_2039
import QRFixedKey14CompactInverseDot32V3_2039
import QRFixedKey14CompactInverseDot64V3_2039
import QRFixedKey14CompactInverseDot96V3_2039
open Matrix
open scoped BigOperators
namespace RectangularH3.FAOriginalQR2039.FixedKey14Packed
open RectangularH3.FBOriginalV24
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem IMtest : ∀ i : Fin 112, packedRowDot 1024 112 (MnatData[i.val]!) IMPC = 1009*IMPQ i+1073741824^i.val := by
  intro i
  by_cases hi0 : i.val < 8
  · let t : Fin 8 := ⟨i.val-0,by omega⟩
    have eq : (⟨t.val+0,by omega⟩ : Fin 112)=i := by
      apply Fin.ext
      dsimp [t]
      omega
    have h := IMdotPart0 t
    rw [eq] at h
    exact h
  ·
    by_cases hi8 : i.val < 16
    · let t : Fin 8 := ⟨i.val-8,by omega⟩
      have eq : (⟨t.val+8,by omega⟩ : Fin 112)=i := by
        apply Fin.ext
        dsimp [t]
        omega
      have h := IMdotPart8 t
      rw [eq] at h
      exact h
    ·
      by_cases hi16 : i.val < 24
      · let t : Fin 8 := ⟨i.val-16,by omega⟩
        have eq : (⟨t.val+16,by omega⟩ : Fin 112)=i := by
          apply Fin.ext
          dsimp [t]
          omega
        have h := IMdotPart16 t
        rw [eq] at h
        exact h
      ·
        by_cases hi24 : i.val < 32
        · let t : Fin 8 := ⟨i.val-24,by omega⟩
          have eq : (⟨t.val+24,by omega⟩ : Fin 112)=i := by
            apply Fin.ext
            dsimp [t]
            omega
          have h := IMdotPart24 t
          rw [eq] at h
          exact h
        ·
          by_cases hi32 : i.val < 40
          · let t : Fin 8 := ⟨i.val-32,by omega⟩
            have eq : (⟨t.val+32,by omega⟩ : Fin 112)=i := by
              apply Fin.ext
              dsimp [t]
              omega
            have h := IMdotPart32 t
            rw [eq] at h
            exact h
          ·
            by_cases hi40 : i.val < 48
            · let t : Fin 8 := ⟨i.val-40,by omega⟩
              have eq : (⟨t.val+40,by omega⟩ : Fin 112)=i := by
                apply Fin.ext
                dsimp [t]
                omega
              have h := IMdotPart40 t
              rw [eq] at h
              exact h
            ·
              by_cases hi48 : i.val < 56
              · let t : Fin 8 := ⟨i.val-48,by omega⟩
                have eq : (⟨t.val+48,by omega⟩ : Fin 112)=i := by
                  apply Fin.ext
                  dsimp [t]
                  omega
                have h := IMdotPart48 t
                rw [eq] at h
                exact h
              ·
                by_cases hi56 : i.val < 64
                · let t : Fin 8 := ⟨i.val-56,by omega⟩
                  have eq : (⟨t.val+56,by omega⟩ : Fin 112)=i := by
                    apply Fin.ext
                    dsimp [t]
                    omega
                  have h := IMdotPart56 t
                  rw [eq] at h
                  exact h
                ·
                  by_cases hi64 : i.val < 72
                  · let t : Fin 8 := ⟨i.val-64,by omega⟩
                    have eq : (⟨t.val+64,by omega⟩ : Fin 112)=i := by
                      apply Fin.ext
                      dsimp [t]
                      omega
                    have h := IMdotPart64 t
                    rw [eq] at h
                    exact h
                  ·
                    by_cases hi72 : i.val < 80
                    · let t : Fin 8 := ⟨i.val-72,by omega⟩
                      have eq : (⟨t.val+72,by omega⟩ : Fin 112)=i := by
                        apply Fin.ext
                        dsimp [t]
                        omega
                      have h := IMdotPart72 t
                      rw [eq] at h
                      exact h
                    ·
                      by_cases hi80 : i.val < 88
                      · let t : Fin 8 := ⟨i.val-80,by omega⟩
                        have eq : (⟨t.val+80,by omega⟩ : Fin 112)=i := by
                          apply Fin.ext
                          dsimp [t]
                          omega
                        have h := IMdotPart80 t
                        rw [eq] at h
                        exact h
                      ·
                        by_cases hi88 : i.val < 96
                        · let t : Fin 8 := ⟨i.val-88,by omega⟩
                          have eq : (⟨t.val+88,by omega⟩ : Fin 112)=i := by
                            apply Fin.ext
                            dsimp [t]
                            omega
                          have h := IMdotPart88 t
                          rw [eq] at h
                          exact h
                        ·
                          by_cases hi96 : i.val < 104
                          · let t : Fin 8 := ⟨i.val-96,by omega⟩
                            have eq : (⟨t.val+96,by omega⟩ : Fin 112)=i := by
                              apply Fin.ext
                              dsimp [t]
                              omega
                            have h := IMdotPart96 t
                            rw [eq] at h
                            exact h
                          ·
                            let t : Fin 8 := ⟨i.val-104,by omega⟩
                            have eq : (⟨t.val+104,by omega⟩ : Fin 112)=i := by
                              apply Fin.ext
                              dsimp [t]
                              omega
                            have h := IMdotPart104 t
                            rw [eq] at h
                            exact h
theorem inverseOriginal : natZMatrix 1009 Mnat * IMInv = 1 :=
  compact_fixed_inverse_rows (p:=1009) 1073741824 1024 1024 131072
    (fun i => MnatData[i.val]!) IMCRow IMQRow IMPC IMPQ
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) IMCSpread IMQSpread IMtest
#print axioms inverseOriginal
end RectangularH3.FAOriginalQR2039.FixedKey14Packed
