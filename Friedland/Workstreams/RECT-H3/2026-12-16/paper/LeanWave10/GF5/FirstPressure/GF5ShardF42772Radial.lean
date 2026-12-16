import GF5ShardF42772RadialCheck
import Packed5FactoredSound
namespace RectangularH3.Packed5.GF5ShardF42772
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem mulQR : matrix proj 31 108 * matrix rad 108 77 = matrix zeroTree 31 77 := by
  apply mul_of_wide (W := mulQR__wide) (T := mulQR__carry)
  · decide
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideInput mulQR__w0 (by omega) h0
    by_cases h16 : i.val < 32
    · exact checkedWideInput mulQR__w16 (by omega) h16
    by_cases h32 : i.val < 48
    · exact checkedWideInput mulQR__w32 (by omega) h32
    by_cases h48 : i.val < 64
    · exact checkedWideInput mulQR__w48 (by omega) h48
    by_cases h64 : i.val < 80
    · exact checkedWideInput mulQR__w64 (by omega) h64
    by_cases h80 : i.val < 96
    · exact checkedWideInput mulQR__w80 (by omega) h80
    exact checkedWideInput mulQR__w96 (by omega) (by omega)
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideBlock mulQR__r0 (by omega) h0
    exact checkedWideBlock mulQR__r16 (by omega) (by omega)

theorem mulQS : matrix proj 31 108 * matrix sectionP 108 31 = matrix id31 31 31 := by
  apply mul_of_wide (W := mulQS__wide) (T := mulQS__carry)
  · decide
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideInput mulQS__w0 (by omega) h0
    by_cases h16 : i.val < 32
    · exact checkedWideInput mulQS__w16 (by omega) h16
    by_cases h32 : i.val < 48
    · exact checkedWideInput mulQS__w32 (by omega) h32
    by_cases h48 : i.val < 64
    · exact checkedWideInput mulQS__w48 (by omega) h48
    by_cases h64 : i.val < 80
    · exact checkedWideInput mulQS__w64 (by omega) h64
    by_cases h80 : i.val < 96
    · exact checkedWideInput mulQS__w80 (by omega) h80
    exact checkedWideInput mulQS__w96 (by omega) (by omega)
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideBlock mulQS__r0 (by omega) h0
    exact checkedWideBlock mulQS__r16 (by omega) (by omega)

theorem mulRad : matrix joined 108 108 * matrix invRad 108 108 = matrix id108 108 108 := by
  apply mul_of_wide (W := mulRad__wide) (T := mulRad__carry)
  · decide
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideInput mulRad__w0 (by omega) h0
    by_cases h16 : i.val < 32
    · exact checkedWideInput mulRad__w16 (by omega) h16
    by_cases h32 : i.val < 48
    · exact checkedWideInput mulRad__w32 (by omega) h32
    by_cases h48 : i.val < 64
    · exact checkedWideInput mulRad__w48 (by omega) h48
    by_cases h64 : i.val < 80
    · exact checkedWideInput mulRad__w64 (by omega) h64
    by_cases h80 : i.val < 96
    · exact checkedWideInput mulRad__w80 (by omega) h80
    exact checkedWideInput mulRad__w96 (by omega) (by omega)
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideBlock mulRad__r0 (by omega) h0
    by_cases h16 : i.val < 32
    · exact checkedWideBlock mulRad__r16 (by omega) h16
    by_cases h32 : i.val < 48
    · exact checkedWideBlock mulRad__r32 (by omega) h32
    by_cases h48 : i.val < 64
    · exact checkedWideBlock mulRad__r48 (by omega) h48
    by_cases h64 : i.val < 80
    · exact checkedWideBlock mulRad__r64 (by omega) h64
    by_cases h80 : i.val < 96
    · exact checkedWideBlock mulRad__r80 (by omega) h80
    exact checkedWideBlock mulRad__r96 (by omega) (by omega)

theorem Id31 : matrix id31 31 31 = 1 := by
  apply matrix_delta
  intro i j
  have hi := i.isLt
  by_cases h0 : i.val < 16
  · exact checkedDelta iddelta31_0 (by omega) h0 j.isLt
  exact checkedDelta iddelta31_16 (by omega) (by omega) j.isLt

theorem Id108 : matrix id108 108 108 = 1 := by
  apply matrix_delta
  intro i j
  have hi := i.isLt
  by_cases h0 : i.val < 16
  · exact checkedDelta iddelta108_0 (by omega) h0 j.isLt
  by_cases h16 : i.val < 32
  · exact checkedDelta iddelta108_16 (by omega) h16 j.isLt
  by_cases h32 : i.val < 48
  · exact checkedDelta iddelta108_32 (by omega) h32 j.isLt
  by_cases h48 : i.val < 64
  · exact checkedDelta iddelta108_48 (by omega) h48 j.isLt
  by_cases h64 : i.val < 80
  · exact checkedDelta iddelta108_64 (by omega) h64 j.isLt
  by_cases h80 : i.val < 96
  · exact checkedDelta iddelta108_80 (by omega) h80 j.isLt
  exact checkedDelta iddelta108_96 (by omega) (by omega) j.isLt

theorem link_rad : matrix rad 108 77 = GF5.radial (matrix x 77 4) (matrix y 77 27) := by
  apply radial_eq (X := x) (Y := y) (R := rad) (a := 4) (b := 27) (r := 77)
  intro ii jj
  have hi := ii.isLt
  by_cases h0 : ii.val < 16
  · exact checkedRel rad__0 (by omega) h0 jj.isLt
  by_cases h16 : ii.val < 32
  · exact checkedRel rad__16 (by omega) h16 jj.isLt
  by_cases h32 : ii.val < 48
  · exact checkedRel rad__32 (by omega) h32 jj.isLt
  by_cases h48 : ii.val < 64
  · exact checkedRel rad__48 (by omega) h48 jj.isLt
  by_cases h64 : ii.val < 80
  · exact checkedRel rad__64 (by omega) h64 jj.isLt
  by_cases h80 : ii.val < 96
  · exact checkedRel rad__80 (by omega) h80 jj.isLt
  exact checkedRel rad__96 (by omega) (by omega) jj.isLt

theorem link_joined : matrix joined 108 108 = GF5.flatCols (matrix rad 108 77) (matrix sectionP 108 31) := by
  apply flat_eq (A := rad) (B := sectionP) (C := joined) (m := 108) (n := 77) (k := 31)
  intro ii jj
  have hi := ii.isLt
  by_cases h0 : ii.val < 16
  · exact checkedRel joined__0 (by omega) h0 jj.isLt
  by_cases h16 : ii.val < 32
  · exact checkedRel joined__16 (by omega) h16 jj.isLt
  by_cases h32 : ii.val < 48
  · exact checkedRel joined__32 (by omega) h32 jj.isLt
  by_cases h48 : ii.val < 64
  · exact checkedRel joined__48 (by omega) h48 jj.isLt
  by_cases h64 : ii.val < 80
  · exact checkedRel joined__64 (by omega) h64 jj.isLt
  by_cases h80 : ii.val < 96
  · exact checkedRel joined__80 (by omega) h80 jj.isLt
  exact checkedRel joined__96 (by omega) (by omega) jj.isLt
theorem exactRadialKernel :
    matrix proj 31 108 * GF5.radial (matrix x 77 4) (matrix y 77 27) = 0 := by
  rw [← link_rad,mulQR,zeroTree,matrix_zero]

theorem exactRadialSection :
    matrix proj 31 108 * matrix sectionP 108 31 = 1 := mulQS.trans Id31

theorem exactRadialFull :
    GF5.flatCols (GF5.radial (matrix x 77 4) (matrix y 77 27))
      (matrix sectionP 108 31) * matrix invRad 108 108 = 1 := by
  rw [← link_rad,← link_joined,mulRad,Id108]

#print axioms exactRadialKernel
#print axioms exactRadialSection
#print axioms exactRadialFull
end RectangularH3.Packed5.GF5ShardF42772
