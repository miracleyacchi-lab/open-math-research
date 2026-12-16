import Paired4_13_26Data
namespace RectangularH3.Ternary.Paired4_13_26
open Binary (slot checkRange)
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
set_option exponentiation.threshold 8192

def row3 (j : Nat) := checkRange (fun k =>
    accum (block D 4 13 26 3 j k) 33 == (2^(slot 13 26 3 j k), 0)) 26
theorem row3_0 : row3 0=true := by rfl
theorem row3_1 : row3 1=true := by rfl
theorem row3_2 : row3 2=true := by rfl
theorem row3_3 : row3 3=true := by rfl
theorem row3_4 : row3 4=true := by rfl
theorem row3_5 : row3 5=true := by rfl
theorem row3_6 : row3 6=true := by rfl
theorem row3_7 : row3 7=true := by rfl
theorem row3_8 : row3 8=true := by rfl
theorem row3_9 : row3 9=true := by rfl
theorem row3_10 : row3 10=true := by rfl
theorem row3_11 : row3 11=true := by rfl
theorem row3_12 : row3 12=true := by rfl

theorem plane3 : checkRange row3 13=true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(rfl : checkRange row3 0=true),row3_0⟩),row3_1⟩),row3_2⟩),row3_3⟩),row3_4⟩),row3_5⟩),row3_6⟩),row3_7⟩),row3_8⟩),row3_9⟩),row3_10⟩),row3_11⟩),row3_12⟩)

#print axioms plane3
end RectangularH3.Ternary.Paired4_13_26
