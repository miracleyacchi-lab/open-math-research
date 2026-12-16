import Paired4_13_26Data
namespace RectangularH3.Ternary.Paired4_13_26
open Binary (slot checkRange)
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
set_option exponentiation.threshold 8192

def row0 (j : Nat) := checkRange (fun k =>
    accum (block D 4 13 26 0 j k) 33 == (2^(slot 13 26 0 j k), 0)) 26
theorem row0_0 : row0 0=true := by rfl
theorem row0_1 : row0 1=true := by rfl
theorem row0_2 : row0 2=true := by rfl
theorem row0_3 : row0 3=true := by rfl
theorem row0_4 : row0 4=true := by rfl
theorem row0_5 : row0 5=true := by rfl
theorem row0_6 : row0 6=true := by rfl
theorem row0_7 : row0 7=true := by rfl
theorem row0_8 : row0 8=true := by rfl
theorem row0_9 : row0 9=true := by rfl
theorem row0_10 : row0 10=true := by rfl
theorem row0_11 : row0 11=true := by rfl
theorem row0_12 : row0 12=true := by rfl

theorem plane0 : checkRange row0 13=true :=
  (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(rfl : checkRange row0 0=true),row0_0⟩),row0_1⟩),row0_2⟩),row0_3⟩),row0_4⟩),row0_5⟩),row0_6⟩),row0_7⟩),row0_8⟩),row0_9⟩),row0_10⟩),row0_11⟩),row0_12⟩)

#print axioms plane0
end RectangularH3.Ternary.Paired4_13_26
