import GF3WidePackedWeightedCore

namespace RectangularH3.Packed3Fast
open Packed3Big (verifyRange verifyRange_at)

/-- A contiguous set of columns from the two trit bit planes. -/
def window (s n : Nat) (w : Ternary.W) : Ternary.W :=
  ((w.1 >>> s) &&& (2^n-1), (w.2 >>> s) &&& (2^n-1))

def planeValue (w : Ternary.W) (j : Nat) : Nat :=
  (w.1.testBit j).toNat + 2*(w.2.testBit j).toNat

theorem window_value (w : Ternary.W) (s n j : Nat) (hj : j<n) :
    planeValue (window s n w) j = planeValue w (s+j) := by
  have ht : (2^n-1).testBit j = true := (Nat.testBit_two_pow_sub_one n j).trans (decide_eq_true hj)
  simp only [planeValue,window,Nat.testBit_and,Nat.testBit_shiftRight,ht,Bool.and_true]

def modscale (k : Nat) (w : Ternary.W) : Ternary.W :=
  if k%3=0 then (0,0) else if k%3=1 then w else (w.2,w.1)

theorem modscale_value (w : Ternary.W) (j k : Nat) :
    planeValue (modscale k w) j % 3 = (k * planeValue w j) % 3 := by
  have hk : k%3 < 3 := Nat.mod_lt _ (by decide)
  rw [Nat.mul_mod k]
  by_cases h0 : k%3=0
  · simp [modscale,h0,planeValue]
  by_cases h1 : k%3=1
  · simp [modscale,h1]
  have h2 : k%3=2 := by omega
  simp [modscale,h2,planeValue]
  revert hk
  cases hA : w.1.testBit j <;> cases hB : w.2.testBit j <;> simp_all

def verifyWeightWindow (A Z W : P) (h l d s t start count : Nat) : Bool :=
  verifyRange (fun z => let i := start+z; verifyRange (fun g =>
    window (g*l) l (row A i) ==
      modscale (repr Z (t+g) (s+i/h)) (window (g*l) l (row W i))) d) count

/-- Testing one packed equality for each donor's local block suffices. -/
theorem checkedWeightWindow {A Z W : P} {h l d s t start count i j : Nat}
    (p : verifyWeightWindow A Z W h l d s t start count = true) (h₀ : start ≤ i)
    (h₁ : i < start+count) (hj : j < d*l) :
    repr A i j % 3 = donorWeightN Z W h l s t i j % 3 := by
  have hl : 0<l := by
    cases l with
    | zero => simp at hj
    | succ l => exact Nat.succ_pos _
  have hh : j/l < d := (Nat.div_lt_iff_lt_mul hl).mpr (by simpa [Nat.mul_comm] using hj)
  have hp := verifyRange_at
    (P:=fun z => let u:=start+z; verifyRange (fun g =>
      window (g*l) l (row A u) == modscale (repr Z (t+g) (s+u/h))
        (window (g*l) l (row W u))) d)
    p (i:=i-start) (by omega)
  rw [Nat.add_sub_of_le h₀] at hp
  have hw := eq_of_beq (verifyRange_at
    (P:=fun g => window (g*l) l (row A i) == modscale (repr Z (t+g) (s+i/h))
        (window (g*l) l (row W i))) hp hh)
  have hEq := congrArg (fun z => planeValue z (j%l)%3) hw
  simp only [window_value _ _ _ _ (Nat.mod_lt _ hl),modscale_value,Nat.div_add_mod'] at hEq
  exact hEq

#print axioms checkedWeightWindow
end RectangularH3.Packed3Fast
