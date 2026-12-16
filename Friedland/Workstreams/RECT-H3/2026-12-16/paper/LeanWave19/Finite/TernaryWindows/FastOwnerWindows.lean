import FastDonorWindows

namespace RectangularH3.Packed3Fast
open Packed3Big (verifyRange verifyRange_at)

private def ownerArmPlane (i : Nat) (y x : Bool) : Nat :=
  (if y then 2^(i/39) else 0) ||| (if x then 2^(i%39+7) else 0)

private theorem bit_ownerArmPlane (i j : Nat) (x y : Bool) (hi : i<273) :
    (ownerArmPlane i y x).testBit j = if j<7 then decide (j=i/39) && y
        else decide (j-7=i%39) && x := by
  by_cases hj : j<7
  · rw [if_pos hj]
    have hn : ¬i%39+7=j := by omega
    cases y <;> cases x <;> simp [ownerArmPlane,Nat.testBit_two_pow,hn,eq_comm]
  · rw [if_neg hj]
    have hn : ¬i/39=j := by omega
    have hr : i%39+7=j ↔ j-7=i%39 := by omega
    cases y <;> cases x <;> simp [ownerArmPlane,Nat.testBit_two_pow,hn,hr]

def ownerArmWindow (X Y : P) (t i : Nat) : Ternary.W :=
  let wx := row X t
  let wy := row Y t
  (ownerArmPlane i (wy.1.testBit (i%39)) (wx.1.testBit (i/39)),
   ownerArmPlane i (wy.2.testBit (i%39)) (wx.2.testBit (i/39)))

theorem ownerArmWindow_value (X Y : P) (t i j : Nat) (hi : i<273) :
    planeValue (ownerArmWindow X Y t i) j = armsN X Y 7 39 t i j := by
  simp only [planeValue,ownerArmWindow,bit_ownerArmPlane _ _ _ _ hi,armsN]
  by_cases hj : j<7
  · rw [if_pos hj,if_pos hj,if_pos hj]
    by_cases h : j=i/39 <;> simp [h,repr]
  · rw [if_neg hj,if_neg hj,if_neg hj]
    by_cases h : j-7=i%39 <;> simp [h,repr]

def verifyOwnerArmWindow (A X Y : P) (t start count : Nat) : Bool :=
  verifyRange (fun z => let i:=start+z; row A i == ownerArmWindow X Y t i) count

theorem checkedOwnerArmWindow {A X Y : P} {t start count i j : Nat}
    (p : verifyOwnerArmWindow A X Y t start count = true) (h₀ : start ≤ i)
    (h₁ : i < start+count) (hi : i<273) :
    repr A i j % 3 = armsN X Y 7 39 t i j % 3 := by
  have hp := verifyRange_at
    (P:=fun z => let u:=start+z; row A u == ownerArmWindow X Y t u)
    p (i:=i-start) (by omega)
  rw [Nat.add_sub_of_le h₀] at hp
  have hh := congrArg (fun w => planeValue w j % 3) (eq_of_beq hp)
  rw [ownerArmWindow_value _ _ _ _ _ hi] at hh
  exact hh

def checkFlatWindows (J A B : P) (q r start count : Nat) : Bool :=
  verifyRange (fun z => let i:=start+z;
     (window 0 q (row J i) == window 0 q (row A i)) &&
     (window q r (row J i) == window 0 r (row B i))) count

theorem checkedFlatWindows {J A B : P} {q r start count i j : Nat}
    (p : checkFlatWindows J A B q r start count = true)
    (h₀ : start ≤ i) (h₁ : i<start+count) (hj : j<q+r) :
    repr J i j % 3 = flatN A B q i j % 3 := by
  have hp := verifyRange_at
    (P:=fun z => let u:=start+z;
      (window 0 q (row J u) == window 0 q (row A u)) &&
      (window q r (row J u) == window 0 r (row B u)))
    p (i:=i-start) (by omega)
  rw [Nat.add_sub_of_le h₀,Bool.and_eq_true] at hp
  unfold flatN
  split
  · rename_i hl
    have h := congrArg (fun w => planeValue w j % 3) (eq_of_beq hp.1)
    rw [window_value _ _ _ _ hl, window_value _ _ _ _ hl] at h
    simp only [Nat.zero_add] at h
    exact h
  · rename_i hr
    have h := congrArg (fun w => planeValue w (j-q) % 3) (eq_of_beq hp.2)
    have hlt : j-q<r := by omega
    rw [window_value _ _ _ _ hlt,window_value _ _ _ _ hlt] at h
    simp only [Nat.add_sub_of_le (by omega : q≤j),Nat.zero_add] at h
    exact h

#print axioms checkedOwnerArmWindow
#print axioms checkedFlatWindows
end RectangularH3.Packed3Fast
