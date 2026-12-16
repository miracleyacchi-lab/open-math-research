import Packed3BigRadialSound
import GF3Wide73940RadialC0
import GF3Wide73940RadialC1
import GF3Wide73940RadialC2
import GF3Wide73940RadialC3
import GF3Wide73940RadialC4
import GF3Wide73940RadialC5
import GF3Wide73940RadialC6
import GF3Wide73940RadialC7
import GF3Wide73940RadialC8
import GF3Wide73940RadialC9
namespace RectangularH3.Packed3Big.GF3Wide73940Radial
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

theorem id_idE : matrix idE 143 143 = 1 := by
  apply matrix_delta
  intro ii jj
  have hi := ii.isLt
  by_cases h0 : ii.val < 16
  · exact checkedDelta idEDelta0 (by omega) h0 jj.isLt
  by_cases h16 : ii.val < 32
  · exact checkedDelta idEDelta16 (by omega) h16 jj.isLt
  by_cases h32 : ii.val < 48
  · exact checkedDelta idEDelta32 (by omega) h32 jj.isLt
  by_cases h48 : ii.val < 64
  · exact checkedDelta idEDelta48 (by omega) h48 jj.isLt
  by_cases h64 : ii.val < 80
  · exact checkedDelta idEDelta64 (by omega) h64 jj.isLt
  by_cases h80 : ii.val < 96
  · exact checkedDelta idEDelta80 (by omega) h80 jj.isLt
  by_cases h96 : ii.val < 112
  · exact checkedDelta idEDelta96 (by omega) h96 jj.isLt
  by_cases h112 : ii.val < 128
  · exact checkedDelta idEDelta112 (by omega) h112 jj.isLt
  exact checkedDelta idEDelta128 (by omega) (by omega) jj.isLt

theorem id_idN : matrix idN 273 273 = 1 := by
  apply matrix_delta
  intro ii jj
  have hi := ii.isLt
  by_cases h0 : ii.val < 16
  · exact checkedDelta idNDelta0 (by omega) h0 jj.isLt
  by_cases h16 : ii.val < 32
  · exact checkedDelta idNDelta16 (by omega) h16 jj.isLt
  by_cases h32 : ii.val < 48
  · exact checkedDelta idNDelta32 (by omega) h32 jj.isLt
  by_cases h48 : ii.val < 64
  · exact checkedDelta idNDelta48 (by omega) h48 jj.isLt
  by_cases h64 : ii.val < 80
  · exact checkedDelta idNDelta64 (by omega) h64 jj.isLt
  by_cases h80 : ii.val < 96
  · exact checkedDelta idNDelta80 (by omega) h80 jj.isLt
  by_cases h96 : ii.val < 112
  · exact checkedDelta idNDelta96 (by omega) h96 jj.isLt
  by_cases h112 : ii.val < 128
  · exact checkedDelta idNDelta112 (by omega) h112 jj.isLt
  by_cases h128 : ii.val < 144
  · exact checkedDelta idNDelta128 (by omega) h128 jj.isLt
  by_cases h144 : ii.val < 160
  · exact checkedDelta idNDelta144 (by omega) h144 jj.isLt
  by_cases h160 : ii.val < 176
  · exact checkedDelta idNDelta160 (by omega) h160 jj.isLt
  by_cases h176 : ii.val < 192
  · exact checkedDelta idNDelta176 (by omega) h176 jj.isLt
  by_cases h192 : ii.val < 208
  · exact checkedDelta idNDelta192 (by omega) h192 jj.isLt
  by_cases h208 : ii.val < 224
  · exact checkedDelta idNDelta208 (by omega) h208 jj.isLt
  by_cases h224 : ii.val < 240
  · exact checkedDelta idNDelta224 (by omega) h224 jj.isLt
  by_cases h240 : ii.val < 256
  · exact checkedDelta idNDelta240 (by omega) h240 jj.isLt
  by_cases h256 : ii.val < 272
  · exact checkedDelta idNDelta256 (by omega) h256 jj.isLt
  exact checkedDelta idNDelta272 (by omega) (by omega) jj.isLt

theorem rawQR : matrix q 143 273 * matrix rad 273 130 = matrix zero 143 130 := by
  apply mul_of_wide (W := rawQR__wide) (T := rawQR__carry)
  · decide
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideInput rawQR__w0 (by omega) h0
    by_cases h16 : i.val < 32
    · exact checkedWideInput rawQR__w16 (by omega) h16
    by_cases h32 : i.val < 48
    · exact checkedWideInput rawQR__w32 (by omega) h32
    by_cases h48 : i.val < 64
    · exact checkedWideInput rawQR__w48 (by omega) h48
    by_cases h64 : i.val < 80
    · exact checkedWideInput rawQR__w64 (by omega) h64
    by_cases h80 : i.val < 96
    · exact checkedWideInput rawQR__w80 (by omega) h80
    by_cases h96 : i.val < 112
    · exact checkedWideInput rawQR__w96 (by omega) h96
    by_cases h112 : i.val < 128
    · exact checkedWideInput rawQR__w112 (by omega) h112
    by_cases h128 : i.val < 144
    · exact checkedWideInput rawQR__w128 (by omega) h128
    by_cases h144 : i.val < 160
    · exact checkedWideInput rawQR__w144 (by omega) h144
    by_cases h160 : i.val < 176
    · exact checkedWideInput rawQR__w160 (by omega) h160
    by_cases h176 : i.val < 192
    · exact checkedWideInput rawQR__w176 (by omega) h176
    by_cases h192 : i.val < 208
    · exact checkedWideInput rawQR__w192 (by omega) h192
    by_cases h208 : i.val < 224
    · exact checkedWideInput rawQR__w208 (by omega) h208
    by_cases h224 : i.val < 240
    · exact checkedWideInput rawQR__w224 (by omega) h224
    by_cases h240 : i.val < 256
    · exact checkedWideInput rawQR__w240 (by omega) h240
    by_cases h256 : i.val < 272
    · exact checkedWideInput rawQR__w256 (by omega) h256
    exact checkedWideInput rawQR__w272 (by omega) (by omega)
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideBlock rawQR__r0 (by omega) h0
    by_cases h16 : i.val < 32
    · exact checkedWideBlock rawQR__r16 (by omega) h16
    by_cases h32 : i.val < 48
    · exact checkedWideBlock rawQR__r32 (by omega) h32
    by_cases h48 : i.val < 64
    · exact checkedWideBlock rawQR__r48 (by omega) h48
    by_cases h64 : i.val < 80
    · exact checkedWideBlock rawQR__r64 (by omega) h64
    by_cases h80 : i.val < 96
    · exact checkedWideBlock rawQR__r80 (by omega) h80
    by_cases h96 : i.val < 112
    · exact checkedWideBlock rawQR__r96 (by omega) h96
    by_cases h112 : i.val < 128
    · exact checkedWideBlock rawQR__r112 (by omega) h112
    exact checkedWideBlock rawQR__r128 (by omega) (by omega)

theorem rawQS : matrix q 143 273 * matrix sec 273 143 = matrix idE 143 143 := by
  apply mul_of_wide (W := rawQS__wide) (T := rawQS__carry)
  · decide
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideInput rawQS__w0 (by omega) h0
    by_cases h16 : i.val < 32
    · exact checkedWideInput rawQS__w16 (by omega) h16
    by_cases h32 : i.val < 48
    · exact checkedWideInput rawQS__w32 (by omega) h32
    by_cases h48 : i.val < 64
    · exact checkedWideInput rawQS__w48 (by omega) h48
    by_cases h64 : i.val < 80
    · exact checkedWideInput rawQS__w64 (by omega) h64
    by_cases h80 : i.val < 96
    · exact checkedWideInput rawQS__w80 (by omega) h80
    by_cases h96 : i.val < 112
    · exact checkedWideInput rawQS__w96 (by omega) h96
    by_cases h112 : i.val < 128
    · exact checkedWideInput rawQS__w112 (by omega) h112
    by_cases h128 : i.val < 144
    · exact checkedWideInput rawQS__w128 (by omega) h128
    by_cases h144 : i.val < 160
    · exact checkedWideInput rawQS__w144 (by omega) h144
    by_cases h160 : i.val < 176
    · exact checkedWideInput rawQS__w160 (by omega) h160
    by_cases h176 : i.val < 192
    · exact checkedWideInput rawQS__w176 (by omega) h176
    by_cases h192 : i.val < 208
    · exact checkedWideInput rawQS__w192 (by omega) h192
    by_cases h208 : i.val < 224
    · exact checkedWideInput rawQS__w208 (by omega) h208
    by_cases h224 : i.val < 240
    · exact checkedWideInput rawQS__w224 (by omega) h224
    by_cases h240 : i.val < 256
    · exact checkedWideInput rawQS__w240 (by omega) h240
    by_cases h256 : i.val < 272
    · exact checkedWideInput rawQS__w256 (by omega) h256
    exact checkedWideInput rawQS__w272 (by omega) (by omega)
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideBlock rawQS__r0 (by omega) h0
    by_cases h16 : i.val < 32
    · exact checkedWideBlock rawQS__r16 (by omega) h16
    by_cases h32 : i.val < 48
    · exact checkedWideBlock rawQS__r32 (by omega) h32
    by_cases h48 : i.val < 64
    · exact checkedWideBlock rawQS__r48 (by omega) h48
    by_cases h64 : i.val < 80
    · exact checkedWideBlock rawQS__r64 (by omega) h64
    by_cases h80 : i.val < 96
    · exact checkedWideBlock rawQS__r80 (by omega) h80
    by_cases h96 : i.val < 112
    · exact checkedWideBlock rawQS__r96 (by omega) h96
    by_cases h112 : i.val < 128
    · exact checkedWideBlock rawQS__r112 (by omega) h112
    exact checkedWideBlock rawQS__r128 (by omega) (by omega)

theorem rawRad : matrix joined 273 273 * matrix inv 273 273 = matrix idN 273 273 := by
  apply mul_of_wide (W := rawRad__wide) (T := rawRad__carry)
  · decide
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideInput rawRad__w0 (by omega) h0
    by_cases h16 : i.val < 32
    · exact checkedWideInput rawRad__w16 (by omega) h16
    by_cases h32 : i.val < 48
    · exact checkedWideInput rawRad__w32 (by omega) h32
    by_cases h48 : i.val < 64
    · exact checkedWideInput rawRad__w48 (by omega) h48
    by_cases h64 : i.val < 80
    · exact checkedWideInput rawRad__w64 (by omega) h64
    by_cases h80 : i.val < 96
    · exact checkedWideInput rawRad__w80 (by omega) h80
    by_cases h96 : i.val < 112
    · exact checkedWideInput rawRad__w96 (by omega) h96
    by_cases h112 : i.val < 128
    · exact checkedWideInput rawRad__w112 (by omega) h112
    by_cases h128 : i.val < 144
    · exact checkedWideInput rawRad__w128 (by omega) h128
    by_cases h144 : i.val < 160
    · exact checkedWideInput rawRad__w144 (by omega) h144
    by_cases h160 : i.val < 176
    · exact checkedWideInput rawRad__w160 (by omega) h160
    by_cases h176 : i.val < 192
    · exact checkedWideInput rawRad__w176 (by omega) h176
    by_cases h192 : i.val < 208
    · exact checkedWideInput rawRad__w192 (by omega) h192
    by_cases h208 : i.val < 224
    · exact checkedWideInput rawRad__w208 (by omega) h208
    by_cases h224 : i.val < 240
    · exact checkedWideInput rawRad__w224 (by omega) h224
    by_cases h240 : i.val < 256
    · exact checkedWideInput rawRad__w240 (by omega) h240
    by_cases h256 : i.val < 272
    · exact checkedWideInput rawRad__w256 (by omega) h256
    exact checkedWideInput rawRad__w272 (by omega) (by omega)
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val < 16
    · exact checkedWideBlock rawRad__r0 (by omega) h0
    by_cases h16 : i.val < 32
    · exact checkedWideBlock rawRad__r16 (by omega) h16
    by_cases h32 : i.val < 48
    · exact checkedWideBlock rawRad__r32 (by omega) h32
    by_cases h48 : i.val < 64
    · exact checkedWideBlock rawRad__r48 (by omega) h48
    by_cases h64 : i.val < 80
    · exact checkedWideBlock rawRad__r64 (by omega) h64
    by_cases h80 : i.val < 96
    · exact checkedWideBlock rawRad__r80 (by omega) h80
    by_cases h96 : i.val < 112
    · exact checkedWideBlock rawRad__r96 (by omega) h96
    by_cases h112 : i.val < 128
    · exact checkedWideBlock rawRad__r112 (by omega) h112
    by_cases h128 : i.val < 144
    · exact checkedWideBlock rawRad__r128 (by omega) h128
    by_cases h144 : i.val < 160
    · exact checkedWideBlock rawRad__r144 (by omega) h144
    by_cases h160 : i.val < 176
    · exact checkedWideBlock rawRad__r160 (by omega) h160
    by_cases h176 : i.val < 192
    · exact checkedWideBlock rawRad__r176 (by omega) h176
    by_cases h192 : i.val < 208
    · exact checkedWideBlock rawRad__r192 (by omega) h192
    by_cases h208 : i.val < 224
    · exact checkedWideBlock rawRad__r208 (by omega) h208
    by_cases h224 : i.val < 240
    · exact checkedWideBlock rawRad__r224 (by omega) h224
    by_cases h240 : i.val < 256
    · exact checkedWideBlock rawRad__r240 (by omega) h240
    by_cases h256 : i.val < 272
    · exact checkedWideBlock rawRad__r256 (by omega) h256
    exact checkedWideBlock rawRad__r272 (by omega) (by omega)

theorem linkRad : matrix rad 273 130 = GF3Wide.radial (matrix x 130 7) (matrix y 130 39) := by
  apply radial_eq (X:=x) (Y:=y) (R:=rad) (a:=7) (b:=39) (r:=130)
  intro ii jj
  have hi := ii.isLt
  by_cases h0 : ii.val < 16
  · exact checkedRel rel_rad__0 (by omega) h0 jj.isLt
  by_cases h16 : ii.val < 32
  · exact checkedRel rel_rad__16 (by omega) h16 jj.isLt
  by_cases h32 : ii.val < 48
  · exact checkedRel rel_rad__32 (by omega) h32 jj.isLt
  by_cases h48 : ii.val < 64
  · exact checkedRel rel_rad__48 (by omega) h48 jj.isLt
  by_cases h64 : ii.val < 80
  · exact checkedRel rel_rad__64 (by omega) h64 jj.isLt
  by_cases h80 : ii.val < 96
  · exact checkedRel rel_rad__80 (by omega) h80 jj.isLt
  by_cases h96 : ii.val < 112
  · exact checkedRel rel_rad__96 (by omega) h96 jj.isLt
  by_cases h112 : ii.val < 128
  · exact checkedRel rel_rad__112 (by omega) h112 jj.isLt
  by_cases h128 : ii.val < 144
  · exact checkedRel rel_rad__128 (by omega) h128 jj.isLt
  by_cases h144 : ii.val < 160
  · exact checkedRel rel_rad__144 (by omega) h144 jj.isLt
  by_cases h160 : ii.val < 176
  · exact checkedRel rel_rad__160 (by omega) h160 jj.isLt
  by_cases h176 : ii.val < 192
  · exact checkedRel rel_rad__176 (by omega) h176 jj.isLt
  by_cases h192 : ii.val < 208
  · exact checkedRel rel_rad__192 (by omega) h192 jj.isLt
  by_cases h208 : ii.val < 224
  · exact checkedRel rel_rad__208 (by omega) h208 jj.isLt
  by_cases h224 : ii.val < 240
  · exact checkedRel rel_rad__224 (by omega) h224 jj.isLt
  by_cases h240 : ii.val < 256
  · exact checkedRel rel_rad__240 (by omega) h240 jj.isLt
  by_cases h256 : ii.val < 272
  · exact checkedRel rel_rad__256 (by omega) h256 jj.isLt
  exact checkedRel rel_rad__272 (by omega) (by omega) jj.isLt

theorem linkJoin : matrix joined 273 273 = GF3Wide.flatCols (matrix rad 273 130) (matrix sec 273 143) := by
  apply flat_eq (A:=rad) (B:=sec) (C:=joined) (m:=273) (n:=130) (k:=143)
  intro ii jj
  have hi := ii.isLt
  by_cases h0 : ii.val < 16
  · exact checkedRel rel_joined__0 (by omega) h0 jj.isLt
  by_cases h16 : ii.val < 32
  · exact checkedRel rel_joined__16 (by omega) h16 jj.isLt
  by_cases h32 : ii.val < 48
  · exact checkedRel rel_joined__32 (by omega) h32 jj.isLt
  by_cases h48 : ii.val < 64
  · exact checkedRel rel_joined__48 (by omega) h48 jj.isLt
  by_cases h64 : ii.val < 80
  · exact checkedRel rel_joined__64 (by omega) h64 jj.isLt
  by_cases h80 : ii.val < 96
  · exact checkedRel rel_joined__80 (by omega) h80 jj.isLt
  by_cases h96 : ii.val < 112
  · exact checkedRel rel_joined__96 (by omega) h96 jj.isLt
  by_cases h112 : ii.val < 128
  · exact checkedRel rel_joined__112 (by omega) h112 jj.isLt
  by_cases h128 : ii.val < 144
  · exact checkedRel rel_joined__128 (by omega) h128 jj.isLt
  by_cases h144 : ii.val < 160
  · exact checkedRel rel_joined__144 (by omega) h144 jj.isLt
  by_cases h160 : ii.val < 176
  · exact checkedRel rel_joined__160 (by omega) h160 jj.isLt
  by_cases h176 : ii.val < 192
  · exact checkedRel rel_joined__176 (by omega) h176 jj.isLt
  by_cases h192 : ii.val < 208
  · exact checkedRel rel_joined__192 (by omega) h192 jj.isLt
  by_cases h208 : ii.val < 224
  · exact checkedRel rel_joined__208 (by omega) h208 jj.isLt
  by_cases h224 : ii.val < 240
  · exact checkedRel rel_joined__224 (by omega) h224 jj.isLt
  by_cases h240 : ii.val < 256
  · exact checkedRel rel_joined__240 (by omega) h240 jj.isLt
  by_cases h256 : ii.val < 272
  · exact checkedRel rel_joined__256 (by omega) h256 jj.isLt
  exact checkedRel rel_joined__272 (by omega) (by omega) jj.isLt

theorem radial_zero : matrix q 143 273 * GF3Wide.radial (matrix x 130 7) (matrix y 130 39) = 0 := by
  rw [← linkRad, rawQR, zero, matrix_zero]

theorem radial_section : matrix q 143 273 * matrix sec 273 143 = 1 :=
  rawQS.trans id_idE

theorem radial_full :
    GF3Wide.flatCols (GF3Wide.radial (matrix x 130 7) (matrix y 130 39))
      (matrix sec 273 143) * matrix inv 273 273 = 1 := by
  rw [← linkRad, ← linkJoin, rawRad, id_idN]

#print axioms radial_zero
#print axioms radial_section
#print axioms radial_full

end RectangularH3.Packed3Big.GF3Wide73940Radial
