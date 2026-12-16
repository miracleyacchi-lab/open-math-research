import FastDonorWindows

namespace RectangularH3.Packed3Fast
open Packed3Big (verifyRange verifyRange_at)

private theorem decide_eq_of_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hq : Q
  · rw [decide_eq_true (h.mpr hq),decide_eq_true hq]
  · rw [decide_eq_false (fun hp => hq (h.mp hp)),decide_eq_false hq]

private def maskBit (x p : Nat) (b : Bool) : Nat :=
  if x=0 then 0 else if b then 2^p else 0

private theorem bit_maskBit (x p j : Nat) (b : Bool) :
    (maskBit x p b).testBit j = (decide (x≠0) && decide (p=j) && b) := by
  by_cases hx : x=0 <;> cases b <;> simp [maskBit,hx,Nat.testBit_two_pow]

def armWindowPlane (i : Nat) (y x : Bool) : Nat :=
  maskBit (i/39) (i/39-1) y ||| maskBit (i%39) (i%39+5) x

theorem armWindowPlane_left (i j : Nat) (x y : Bool) (hj : j<6) :
    (armWindowPlane i y x).testBit j = (decide (j+1=i/39) && y) := by
  unfold armWindowPlane
  have hL : (i/39 ≠ 0 ∧ i/39-1=j) ↔ j+1=i/39 := by omega
  have hR : ¬(i%39 ≠ 0 ∧ i%39+5=j) := by omega
  rw [Nat.testBit_or,bit_maskBit,bit_maskBit,← Bool.decide_and,← Bool.decide_and]
  rw [decide_eq_of_iff hL,decide_eq_false hR]
  simp

theorem armWindowPlane_right (i j : Nat) (x y : Bool) (hi : i<273) (hl : 6≤j) :
    (armWindowPlane i y x).testBit j = (decide (j+2-7=i%39) && x) := by
  unfold armWindowPlane
  have hL : ¬(i/39 ≠ 0 ∧ i/39-1=j) := by omega
  have hR : (i%39 ≠ 0 ∧ i%39+5=j) ↔ j+2-7=i%39 := by omega
  rw [Nat.testBit_or,bit_maskBit,bit_maskBit,← Bool.decide_and,← Bool.decide_and]
  rw [decide_eq_of_iff hR,decide_eq_false hL]
  rfl

def armWindow (X Y : P) (t i : Nat) : Ternary.W :=
  let wy := row Y t
  let wx := row X t
  (armWindowPlane i (wy.1.testBit (i%39)) (wx.1.testBit (i/39)),
   armWindowPlane i (wy.2.testBit (i%39)) (wx.2.testBit (i/39)))

theorem armWindow_value (X Y : P) (t i j : Nat) (hi : i<273) (hj : j<44) :
    planeValue (armWindow X Y t i) j = armsN X Y 7 39 t i (donorArmIndex 7 44 j) := by
  have hj' : j % 44 = j := Nat.mod_eq_of_lt hj
  have he : donorArmIndex 7 44 j = if j<6 then j+1 else j+2 := by
    unfold donorArmIndex
    rw [hj']
  rw [he]
  by_cases hl : j<6
  · have hl' : j+1<7 := by omega
    rw [if_pos hl]
    simp only [armWindow,planeValue,armWindowPlane_left _ _ _ _ hl,armsN,if_pos hl']
    by_cases h : j+1=i/39 <;> simp [h,repr]
  · have hn : ¬ j+2<7 := by omega
    have h6 : 6≤j := by omega
    rw [if_neg hl]
    simp only [armWindow,planeValue,armWindowPlane_right _ _ _ _ hi h6,armsN,if_neg hn]
    have hr : j+2-7=j-5 := by omega
    rw [hr]
    by_cases h : j-5=i%39 <;> simp [h,repr]

def verifyDonorArmsWindow (J X Y : P) (d t start count : Nat) : Bool :=
  verifyRange (fun z => let i:=start+z; verifyRange (fun g =>
    window (g*44) 44 (row J i) == armWindow X Y (t+g) i) d) count

theorem checkedDonorArmsWindow {J X Y : P} {d t start count i j : Nat}
    (p : verifyDonorArmsWindow J X Y d t start count = true) (h₀ : start ≤ i)
    (h₁ : i < start+count) (hi : i<273) (hj : j < d*44) :
    repr J i j % 3 = donorArmsN X Y 7 39 t i j % 3 := by
  have hh : j/44<d := by omega
  have hp := verifyRange_at
    (P:=fun z => let u:=start+z; verifyRange (fun g =>
      window (g*44) 44 (row J u) == armWindow X Y (t+g) u) d)
    p (i:=i-start) (by omega)
  rw [Nat.add_sub_of_le h₀] at hp
  have hw := eq_of_beq (verifyRange_at
    (P:=fun g => window (g*44) 44 (row J i) == armWindow X Y (t+g) i) hp hh)
  have hEq := congrArg (fun z => planeValue z (j%44)%3) hw
  rw [window_value _ _ _ _ (by omega), Nat.div_add_mod', armWindow_value _ _ _ _ _ hi (by omega)] at hEq
  change repr J i j%3 = armsN X Y 7 39 (t+j/44) i (donorArmIndex 7 44 j)%3
  have h : donorArmIndex 7 44 (j%44) = donorArmIndex 7 44 j := by
    simp [donorArmIndex]
  rw [← h]
  exact hEq

#print axioms checkedDonorArmsWindow
end RectangularH3.Packed3Fast
