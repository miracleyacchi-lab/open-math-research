import Paired4_13_26Data
namespace RectangularH3.Ternary.Paired4_13_26
open Binary (slot checkRange)
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
set_option exponentiation.threshold 8192

def row2 (j : Nat) := checkRange (fun k =>
    accum (block D 4 13 26 2 j k) 33 == (2^(slot 13 26 2 j k), 0)) 26
theorem row2_0 : row2 0=true := by rfl
theorem row2_1 : row2 1=true := by rfl
theorem row2_2 : row2 2=true := by rfl
theorem row2_3 : row2 3=true := by rfl
theorem row2_4 : row2 4=true := by rfl
theorem row2_5 : row2 5=true := by rfl
theorem row2_6 : row2 6=true := by rfl
theorem row2_7 : row2 7=true := by rfl
theorem row2_8 : row2 8=true := by rfl
theorem row2_9 : row2 9=true := by rfl
theorem row2_10 : row2 10=true := by rfl
theorem row2_11 : row2 11=true := by rfl
theorem row2_12 : row2 12=true := by rfl

theorem plane2 : checkRange row2 13=true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(rfl : checkRange row2 0=true),row2_0⟩),row2_1⟩),row2_2⟩),row2_3⟩),row2_4⟩),row2_5⟩),row2_6⟩),row2_7⟩),row2_8⟩),row2_9⟩),row2_10⟩),row2_11⟩),row2_12⟩)

#print axioms plane2
end RectangularH3.Ternary.Paired4_13_26
