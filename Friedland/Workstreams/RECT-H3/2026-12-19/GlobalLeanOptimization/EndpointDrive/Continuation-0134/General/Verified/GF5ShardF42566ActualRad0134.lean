import GF5ShardF42566Config
import GF5ShardF42566Math0Part0v0005
import Packed5FactoredSound
import GF5ShardF42566C38Part0v0113
import GF5ShardF42566C38Part1v0113
import GF5ShardF42566C38Part2v0113
import GF5ShardF42566C38Part3v0113
import GF5ShardF42566C38Part4v0113


namespace RectangularH3.Packed5.GF5ShardF42566
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

theorem link_rad : matrix rad 100 71 = GF5.radial (matrix x 71 4) (matrix y 71 25) := by
  apply radial_eq (X := x) (Y := y) (R := rad) (a := 4) (b := 25) (r := 71)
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


theorem link_joined : matrix joined 100 100 = GF5.flatCols (matrix rad 100 71) (matrix sectionP 100 29) := by
  apply flat_eq (A := rad) (B := sectionP) (C := joined) (m := 100) (n := 71) (k := 29)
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


theorem check_hQR : D.Q * GF5.radial D.X D.Y = 0 := by
    change matrix proj 29 100 * GF5.radial (matrix x 71 4) (matrix y 71 25) = 0
    rw [← link_rad, mulQR, zeroTree, matrix_zero]


theorem check_hRad : GF5.flatCols (GF5.radial D.X D.Y) D.S * D.B = 1 := by
    change GF5.flatCols (GF5.radial (matrix x 71 4) (matrix y 71 25)) (matrix sectionP 100 29) * matrix invRad 100 100 = 1
    rw [← link_rad, ← link_joined, mulRad, Id100]

#print axioms check_hQR
#print axioms check_hRad
end RectangularH3.Packed5.GF5ShardF42566
