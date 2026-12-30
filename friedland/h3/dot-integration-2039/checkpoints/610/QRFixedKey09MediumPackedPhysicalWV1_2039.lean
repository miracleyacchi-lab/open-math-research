import QRFixedKey09MediumPackedRawV1_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey09
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem WphysPart0:∀(i:Fin 8)(j:Fin 39),(Wmed j (⟨i.val+0,by omega⟩:Fin 28):ℤ)=qrIntegerW factors (pick (⟨i.val+0,by omega⟩:Fin 28)) j := intEqAllSound (fun i j=>(Wmed j (⟨i.val+0,by omega⟩:Fin 28):ℤ)) (fun i j=>qrIntegerW factors (pick (⟨i.val+0,by omega⟩:Fin 28)) j) (by decide +kernel)
theorem WphysPart8:∀(i:Fin 8)(j:Fin 39),(Wmed j (⟨i.val+8,by omega⟩:Fin 28):ℤ)=qrIntegerW factors (pick (⟨i.val+8,by omega⟩:Fin 28)) j := intEqAllSound (fun i j=>(Wmed j (⟨i.val+8,by omega⟩:Fin 28):ℤ)) (fun i j=>qrIntegerW factors (pick (⟨i.val+8,by omega⟩:Fin 28)) j) (by decide +kernel)
theorem WphysPart16:∀(i:Fin 8)(j:Fin 39),(Wmed j (⟨i.val+16,by omega⟩:Fin 28):ℤ)=qrIntegerW factors (pick (⟨i.val+16,by omega⟩:Fin 28)) j := intEqAllSound (fun i j=>(Wmed j (⟨i.val+16,by omega⟩:Fin 28):ℤ)) (fun i j=>qrIntegerW factors (pick (⟨i.val+16,by omega⟩:Fin 28)) j) (by decide +kernel)
theorem WphysPart24:∀(i:Fin 4)(j:Fin 39),(Wmed j (⟨i.val+24,by omega⟩:Fin 28):ℤ)=qrIntegerW factors (pick (⟨i.val+24,by omega⟩:Fin 28)) j := intEqAllSound (fun i j=>(Wmed j (⟨i.val+24,by omega⟩:Fin 28):ℤ)) (fun i j=>qrIntegerW factors (pick (⟨i.val+24,by omega⟩:Fin 28)) j) (by decide +kernel)
theorem WphysRead (i:Fin 28)(j:Fin 39): (Wmed j i:ℤ)=qrIntegerW factors (pick i) j := by
  by_cases hi0:i.val<8
  · let t:Fin 8:=⟨i.val-0,by omega⟩
    have eq:(⟨t.val+0,by omega⟩:Fin 28)=i := by
      apply Fin.ext
      dsimp [t]
    have h:=WphysPart0 t j
    rw [eq] at h
    exact h
  ·
    by_cases hi8:i.val<16
    · let t:Fin 8:=⟨i.val-8,by omega⟩
      have eq:(⟨t.val+8,by omega⟩:Fin 28)=i := by
        apply Fin.ext
        dsimp [t]
        omega
      have h:=WphysPart8 t j
      rw [eq] at h
      exact h
    ·
      by_cases hi16:i.val<24
      · let t:Fin 8:=⟨i.val-16,by omega⟩
        have eq:(⟨t.val+16,by omega⟩:Fin 28)=i := by
          apply Fin.ext
          dsimp [t]
          omega
        have h:=WphysPart16 t j
        rw [eq] at h
        exact h
      ·
        let t:Fin 4:=⟨i.val-24,by omega⟩
        have eq:(⟨t.val+24,by omega⟩:Fin 28)=i := by
          apply Fin.ext
          dsimp [t]
          omega
        have h:=WphysPart24 t j
        rw [eq] at h
        exact h
#print axioms WphysRead
end
end RectangularH3.FAOriginalQR2039.FixedKey09
