import G29FullPair1011Arms
import G29FullPair1011MaskRead

namespace RectangularH3.External.G29.FullPair1011
open RectangularH3.Packet Matrix
noncomputable section
set_option maxHeartbeats 1200000

def readBit (m j : Nat) : ℂ := if m.testBit j then 1 else 0
def witnessX (i : Fin 608) : Coords 25 := fun p => readBit (xMask (roleOf i)) p.val
def witnessY (i : Fin 608) : Coords 47 := fun p => readBit (yMask (roleOf i)) p.val

def keep (s : Fin 2) (u : Nat) : Prop :=
  u < 9*s.val ∨ 9*s.val+9 ≤ u

private theorem two_cases (s : Fin 2) : s=0 ∨ s=1 := by
  by_cases h : s.val=0
  · exact Or.inl (Fin.ext h)
  · have := s.isLt
    exact Or.inr (Fin.ext (by omega))

theorem ordinarySupport (s : Fin 2) (i : Fin 607) : work s i := by
  rcases two_cases s with h|h
  · exact h.symm ▸ ordinarySupport0 i
  · exact h.symm ▸ ordinarySupport1 i

theorem ordinaryX_factor (s : Fin 2) (i : Fin 607) (p : Fin 25) (hp : keep s p.val) :
    witnessX (firstOfOrdinary s i) p =
      if (ordinaryRead s i).2.2.1=p.val then 1 else 0 := by
  have h := (ordinarySupport s i).2.2.1
  have hp' : (retainedX s).testBit p.val = true := by rw [retainedX_test]; exact decide_eq_true hp
  have hh := test_eq_of_and_eq_pow h hp'
  unfold witnessX firstOfOrdinary readBit
  rw [role_roundtrip]
  have hbit : (xMask ⟨(ordinaryRead s i).1%608,Nat.mod_lt _ (by decide)⟩).testBit p.val =
      decide ((ordinaryRead s i).2.2.1=p.val) := hh
  simp only [hbit,decide_eq_true_eq]

theorem ordinaryY_factor (s : Fin 2) (i : Fin 607) (p : Fin 47) (hp : keep s p.val) :
    witnessY (secondOfOrdinary s i) p =
      if (ordinaryRead s i).2.2.2=p.val then 1 else 0 := by
  have h := (ordinarySupport s i).2.2.2
  have hp' : (retainedY s).testBit p.val = true := by rw [retainedY_test]; exact decide_eq_true hp
  have hh := test_eq_of_and_eq_pow h hp'
  unfold witnessY secondOfOrdinary readBit
  rw [role_roundtrip]
  have hbit : (yMask ⟨(ordinaryRead s i).2.1%608,Nat.mod_lt _ (by decide)⟩).testBit p.val =
      decide ((ordinaryRead s i).2.2.2=p.val) := hh
  simp only [hbit,decide_eq_true_eq]

theorem ownerX_factor (s : Fin 2) (i : Fin 9) :
    witnessX (originalOwnerLabel s i) =
      axis (⟨(ownerRole s i).val,by have := (ownerRole s i).isLt; omega⟩ : Fin 25) := by
  funext p
  unfold witnessX originalOwnerLabel readBit
  rw [role_roundtrip, (axesOfOwner (ownerRole s i)).1]
  simp [Nat.testBit_two_pow,axis,Fin.ext_iff]

theorem ownerY_factor (s : Fin 2) (i : Fin 9) :
    witnessY (originalOwnerLabel s i) =
      axis (⟨(ownerRole s i).val,by have := (ownerRole s i).isLt; omega⟩ : Fin 47) := by
  funext p
  unfold witnessY originalOwnerLabel readBit
  rw [role_roundtrip, (axesOfOwner (ownerRole s i)).2]
  simp [Nat.testBit_two_pow,axis,Fin.ext_iff]


theorem sharedX66On0 (p : Fin 25) (hp : keep 0 p.val) :
    witnessX 66 p = if 9=p.val then 1 else 0 := by
  have hRole : roleOf 66=23 := by decide +kernel
  have hp' : (retainedX 0).testBit p.val = true := by rw [retainedX_test]; exact decide_eq_true hp
  have hh := test_eq_of_and_eq_pow (sharedSupport.1) hp'
  unfold witnessX readBit
  rw [hRole]
  simp only [hh,decide_eq_true_eq]

theorem sharedX66On1 (p : Fin 25) (hp : keep 1 p.val) :
    witnessX 66 p = if 0=p.val then 1 else 0 := by
  have hRole : roleOf 66=23 := by decide +kernel
  have hp' : (retainedX 1).testBit p.val = true := by rw [retainedX_test]; exact decide_eq_true hp
  have hh := test_eq_of_and_eq_pow (sharedSupport.2.2.2.2.1) hp'
  unfold witnessX readBit
  rw [hRole]
  simp only [hh,decide_eq_true_eq]


theorem sharedX67On0 (p : Fin 25) (hp : keep 0 p.val) :
    witnessX 67 p = if 10=p.val then 1 else 0 := by
  have hRole : roleOf 67=24 := by decide +kernel
  have hp' : (retainedX 0).testBit p.val = true := by rw [retainedX_test]; exact decide_eq_true hp
  have hh := test_eq_of_and_eq_pow (sharedSupport.2.2.1) hp'
  unfold witnessX readBit
  rw [hRole]
  simp only [hh,decide_eq_true_eq]

theorem sharedX67On1 (p : Fin 25) (hp : keep 1 p.val) :
    witnessX 67 p = if 1=p.val then 1 else 0 := by
  have hRole : roleOf 67=24 := by decide +kernel
  have hp' : (retainedX 1).testBit p.val = true := by rw [retainedX_test]; exact decide_eq_true hp
  have hh := test_eq_of_and_eq_pow (sharedSupport.2.2.2.2.2.2.1) hp'
  unfold witnessX readBit
  rw [hRole]
  simp only [hh,decide_eq_true_eq]


theorem sharedY66On0 (p : Fin 47) (hp : keep 0 p.val) :
    witnessY 66 p = if 11=p.val then 1 else 0 := by
  have hRole : roleOf 66=23 := by decide +kernel
  have hp' : (retainedY 0).testBit p.val = true := by rw [retainedY_test]; exact decide_eq_true hp
  have hh := test_eq_of_and_eq_pow (sharedSupport.2.1) hp'
  unfold witnessY readBit
  rw [hRole]
  simp only [hh,decide_eq_true_eq]

theorem sharedY66On1 (p : Fin 47) (hp : keep 1 p.val) :
    witnessY 66 p = if 2=p.val then 1 else 0 := by
  have hRole : roleOf 66=23 := by decide +kernel
  have hp' : (retainedY 1).testBit p.val = true := by rw [retainedY_test]; exact decide_eq_true hp
  have hh := test_eq_of_and_eq_pow (sharedSupport.2.2.2.2.2.1) hp'
  unfold witnessY readBit
  rw [hRole]
  simp only [hh,decide_eq_true_eq]


theorem sharedY67On0 (p : Fin 47) (hp : keep 0 p.val) :
    witnessY 67 p = if 12=p.val then 1 else 0 := by
  have hRole : roleOf 67=24 := by decide +kernel
  have hp' : (retainedY 0).testBit p.val = true := by rw [retainedY_test]; exact decide_eq_true hp
  have hh := test_eq_of_and_eq_pow (sharedSupport.2.2.2.1) hp'
  unfold witnessY readBit
  rw [hRole]
  simp only [hh,decide_eq_true_eq]

theorem sharedY67On1 (p : Fin 47) (hp : keep 1 p.val) :
    witnessY 67 p = if 3=p.val then 1 else 0 := by
  have hRole : roleOf 67=24 := by decide +kernel
  have hp' : (retainedY 1).testBit p.val = true := by rw [retainedY_test]; exact decide_eq_true hp
  have hh := test_eq_of_and_eq_pow (sharedSupport.2.2.2.2.2.2.2) hp'
  unfold witnessY readBit
  rw [hRole]
  simp only [hh,decide_eq_true_eq]

#print axioms ordinaryX_factor
#print axioms ordinaryY_factor
#print axioms ownerX_factor
#print axioms ownerY_factor
end
end RectangularH3.External.G29.FullPair1011
