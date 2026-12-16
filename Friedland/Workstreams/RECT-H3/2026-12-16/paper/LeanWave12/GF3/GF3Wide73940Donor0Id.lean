import GF3Wide73940Donor0IdChecks
import GF3Wide73940Donor0Products
namespace RectangularH3.Packed3Big.GF3Wide73940Donor0
theorem packed_id : matrix I 396 396 = 1 := by
  apply matrix_delta
  intro ii jj
  have hi := ii.isLt
  by_cases h0 : ii.val < 32
  · exact checkedDelta idRange0 (by omega) h0 jj.isLt
  by_cases h32 : ii.val < 64
  · exact checkedDelta idRange32 (by omega) h32 jj.isLt
  by_cases h64 : ii.val < 96
  · exact checkedDelta idRange64 (by omega) h64 jj.isLt
  by_cases h96 : ii.val < 128
  · exact checkedDelta idRange96 (by omega) h96 jj.isLt
  by_cases h128 : ii.val < 160
  · exact checkedDelta idRange128 (by omega) h128 jj.isLt
  by_cases h160 : ii.val < 192
  · exact checkedDelta idRange160 (by omega) h160 jj.isLt
  by_cases h192 : ii.val < 224
  · exact checkedDelta idRange192 (by omega) h192 jj.isLt
  by_cases h224 : ii.val < 256
  · exact checkedDelta idRange224 (by omega) h224 jj.isLt
  by_cases h256 : ii.val < 288
  · exact checkedDelta idRange256 (by omega) h256 jj.isLt
  by_cases h288 : ii.val < 320
  · exact checkedDelta idRange288 (by omega) h288 jj.isLt
  by_cases h320 : ii.val < 352
  · exact checkedDelta idRange320 (by omega) h320 jj.isLt
  by_cases h352 : ii.val < 384
  · exact checkedDelta idRange352 (by omega) h352 jj.isLt
  exact checkedDelta idRange384 (by omega) (by omega) jj.isLt
theorem donor_block_right_inverse : matrix A 396 396 * matrix B 396 396 = 1 :=
  rawDonor0.trans packed_id
#print axioms donor_block_right_inverse
end RectangularH3.Packed3Big.GF3Wide73940Donor0
