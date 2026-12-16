import Paired4_13_26Data
namespace RectangularH3.Ternary.Paired4_13_26
open Binary (slot checkRange)
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
set_option exponentiation.threshold 8192

def row1 (j : Nat) := checkRange (fun k =>
    accum (block D 4 13 26 1 j k) 33 == (2^(slot 13 26 1 j k), 0)) 26
theorem row1_0 : row1 0=true := by rfl
theorem row1_1 : row1 1=true := by rfl
theorem row1_2 : row1 2=true := by rfl
theorem row1_3 : row1 3=true := by rfl
theorem row1_4 : row1 4=true := by rfl
theorem row1_5 : row1 5=true := by rfl
theorem row1_6 : row1 6=true := by rfl
theorem row1_7 : row1 7=true := by rfl
theorem row1_8 : row1 8=true := by rfl
theorem row1_9 : row1 9=true := by rfl
theorem row1_10 : row1 10=true := by rfl
theorem row1_11 : row1 11=true := by rfl
theorem row1_12 : row1 12=true := by rfl

theorem plane1 : checkRange row1 13=true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(rfl : checkRange row1 0=true),row1_0⟩),row1_1⟩),row1_2⟩),row1_3⟩),row1_4⟩),row1_5⟩),row1_6⟩),row1_7⟩),row1_8⟩),row1_9⟩),row1_10⟩),row1_11⟩),row1_12⟩)

#print axioms plane1
end RectangularH3.Ternary.Paired4_13_26
