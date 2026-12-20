import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.FiveCore_sameA
open Matrix

def sourceX : Matrix (Fin 4) (Fin 6) ℤ :=
  !![848,1,2,868,898,185;
  677,741,889,88,970,163;
  740,511,84,1000,270,701;
  201,746,932,288,506,263]

def sourceY : Matrix (Fin 4) (Fin 1) ℤ :=
  !![828;
  942;
  393;
  69]

def sourceRadial : Matrix (Fin 4) (Fin 6) ℤ :=
  fun i j => sourceX i ⟨j.val / 1, by omega⟩ * sourceY i ⟨j.val % 1, by omega⟩

def sourceF : Matrix (Fin 2) (Fin 6) ℤ :=
  !![5562552753659693565504,-6262477372946785137984,6653184262161525326016,-73946010025673325216,-5189202104178743833824,0;
  -601466132227368786336,5178622157108628626592,-3074760207133775659872,1694719547994280256640,0,-5189202104178743833824]

def sourcePivot : Fin 4 → Fin 6 := ![0,1,2,3]

def sourceFree : Fin 2 → Fin 6 := ![4,5]

def sourceDet : ℤ := -5189202104178743833824

theorem sourceAnnihilate : sourceRadial * sourceF.transpose = 0 := by
  decide +kernel

theorem sourceFreeCheck : sourceF.submatrix id sourceFree = sourceDet • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide +kernel

theorem sourceDetCheck : (sourceDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def sourceRankRows : Fin 4 → Fin 4 := ![0,1,2,3]

def sourceRankCols : Fin 4 → Fin 6 := ![0,1,2,3]

def sourceRankInv : Matrix (Fin 4) (Fin 4) (ZMod 1009) :=
  !![245,34,668,182;
  528,657,73,776;
  885,480,271,78;
  758,631,773,221]

theorem sourceRankCheck : sourceRankInv * (sourceRadial.map (Int.castRingHom (ZMod 1009))).submatrix sourceRankRows sourceRankCols = 1 := by
  decide +kernel

def targetX : Matrix (Fin 4) (Fin 6) ℤ :=
  !![848,1,2,868,898,185;
  677,741,889,88,970,163;
  740,511,84,1000,270,701;
  201,746,932,288,506,263]

def targetY : Matrix (Fin 4) (Fin 1) ℤ :=
  !![828;
  942;
  393;
  69]

def targetRadial : Matrix (Fin 4) (Fin 6) ℤ :=
  fun i j => targetX i ⟨j.val / 1, by omega⟩ * targetY i ⟨j.val % 1, by omega⟩

def targetF : Matrix (Fin 2) (Fin 6) ℤ :=
  !![5562552753659693565504,-6262477372946785137984,6653184262161525326016,-73946010025673325216,-5189202104178743833824,0;
  -601466132227368786336,5178622157108628626592,-3074760207133775659872,1694719547994280256640,0,-5189202104178743833824]

def targetPivot : Fin 4 → Fin 6 := ![0,1,2,3]

def targetFree : Fin 2 → Fin 6 := ![4,5]

def targetDet : ℤ := -5189202104178743833824

theorem targetAnnihilate : targetRadial * targetF.transpose = 0 := by
  decide +kernel

theorem targetFreeCheck : targetF.submatrix id targetFree = targetDet • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide +kernel

theorem targetDetCheck : (targetDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def targetRankRows : Fin 4 → Fin 4 := ![0,1,2,3]

def targetRankCols : Fin 4 → Fin 6 := ![0,1,2,3]

def targetRankInv : Matrix (Fin 4) (Fin 4) (ZMod 1009) :=
  !![245,34,668,182;
  528,657,73,776;
  885,480,271,78;
  758,631,773,221]

theorem targetRankCheck : targetRankInv * (targetRadial.map (Int.castRingHom (ZMod 1009))).submatrix targetRankRows targetRankCols = 1 := by
  decide +kernel

def cotangentMod : Matrix (Fin 35) (Fin 8) (ZMod 1009) :=
  !![0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0;
  55,682,0,0,0,0,0,0;
  1002,657,0,0,0,0,0,0;
  20,377,0,0,0,0,0,0;
  118,643,0,0,0,0,0,0;
  716,0,0,0,0,0,0,0;
  0,716,0,0,0,0,0,0;
  0,0,143,966,0,0,0,0;
  0,0,789,901,0,0,0,0;
  0,0,52,173,0,0,0,0;
  0,0,105,461,0,0,0,0;
  0,0,449,0,0,0,0,0;
  0,0,0,449,0,0,0,0;
  0,0,0,0,622,448,0,0;
  0,0,0,0,673,257,0,0;
  0,0,0,0,960,943,0,0;
  0,0,0,0,619,594,0,0;
  0,0,0,0,62,0,0,0;
  0,0,0,0,0,62,0,0;
  0,0,0,0,0,0,425,225;
  0,0,0,0,0,0,588,307;
  0,0,0,0,0,0,338,620;
  0,0,0,0,0,0,178,474;
  0,0,0,0,0,0,396,0;
  0,0,0,0,0,0,0,396;
  821,0,178,0,36,0,994,0;
  0,821,0,178,0,36,0,994;
  226,179,956,150,176,568,669,829;
  1002,657,438,692,843,157,742,988;
  40,754,823,429,929,510,208,692;
  515,147,159,208,483,708,814,297;
  235,0,651,0,596,0,594,0]

def cotangentInt : Matrix (Fin 35) (Fin 8) ℤ :=
  ![fun j => if j.val / 2 = 0 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 1 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 2 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 3 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 0 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) else 0,
    fun j => if j.val / 2 = 0 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 1) else 0,
    fun j => if j.val / 2 = 0 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 2) else 0,
    fun j => if j.val / 2 = 0 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 3) else 0,
    fun j => if j.val / 2 = 0 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 4) else 0,
    fun j => if j.val / 2 = 0 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 1 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) else 0,
    fun j => if j.val / 2 = 1 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 1) else 0,
    fun j => if j.val / 2 = 1 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 2) else 0,
    fun j => if j.val / 2 = 1 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 3) else 0,
    fun j => if j.val / 2 = 1 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 4) else 0,
    fun j => if j.val / 2 = 1 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 2 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) else 0,
    fun j => if j.val / 2 = 2 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 1) else 0,
    fun j => if j.val / 2 = 2 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 2) else 0,
    fun j => if j.val / 2 = 2 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 3) else 0,
    fun j => if j.val / 2 = 2 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 4) else 0,
    fun j => if j.val / 2 = 2 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 3 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) else 0,
    fun j => if j.val / 2 = 3 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 1) else 0,
    fun j => if j.val / 2 = 3 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 2) else 0,
    fun j => if j.val / 2 = 3 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 3) else 0,
    fun j => if j.val / 2 = 3 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 4) else 0,
    fun j => if j.val / 2 = 3 then (sourceY ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val % 2 = 0 then sourceX ⟨j.val / 2, by omega⟩ 5 * (sourceY ⟨j.val / 2, by omega⟩ 0) else 0,
    fun j => if j.val % 2 = 1 then sourceX ⟨j.val / 2, by omega⟩ 5 * (sourceY ⟨j.val / 2, by omega⟩ 0) else 0,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 0 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 0,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 1 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 1,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 2 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 2,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 3 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 3,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 4 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 4]

theorem cotangentReadback : cotangentInt.map (Int.castRingHom (ZMod 1009)) = cotangentMod := by
  decide +kernel

def cotangentRows : Fin 8 → Fin 35 := ![4,5,10,11,16,17,22,23]

def cotangentCols : Fin 8 → Fin 8 := ![0,1,2,3,4,5,6,7]

def cotangentInv : Matrix (Fin 8) (Fin 8) (ZMod 1009) :=
  !![729,971,0,0,0,0,0,0;
  533,296,0,0,0,0,0,0;
  0,0,358,63,0,0,0,0;
  0,0,205,890,0,0,0,0;
  0,0,0,0,835,798,0,0;
  0,0,0,0,915,847,0,0;
  0,0,0,0,0,0,676,553;
  0,0,0,0,0,0,342,525]

theorem cotangentCheck : cotangentInv * (cotangentMod).submatrix cotangentRows cotangentCols = 1 := by
  decide +kernel

def rowMap0 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨0+v.val, by omega⟩ : ZMod 1009)

def rowMap0CertRows : Fin 1 → Fin 2 := ![0]

def rowMap0CertCols : Fin 1 → Fin 1 := ![0]

def rowMap0CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![437]

theorem rowMap0CertCheck : rowMap0CertInv * (rowMap0).submatrix rowMap0CertRows rowMap0CertCols = 1 := by
  decide +kernel

def rowMap1 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨1+v.val, by omega⟩ : ZMod 1009)

def rowMap1CertRows : Fin 1 → Fin 2 := ![0]

def rowMap1CertCols : Fin 1 → Fin 1 := ![0]

def rowMap1CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![170]

theorem rowMap1CertCheck : rowMap1CertInv * (rowMap1).submatrix rowMap1CertRows rowMap1CertCols = 1 := by
  decide +kernel

def rowMap2 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨2+v.val, by omega⟩ : ZMod 1009)

def rowMap2CertRows : Fin 1 → Fin 2 := ![0]

def rowMap2CertCols : Fin 1 → Fin 1 := ![0]

def rowMap2CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![445]

theorem rowMap2CertCheck : rowMap2CertInv * (rowMap2).submatrix rowMap2CertRows rowMap2CertCols = 1 := by
  decide +kernel

def rowMap3 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨3+v.val, by omega⟩ : ZMod 1009)

def rowMap3CertRows : Fin 1 → Fin 2 := ![0]

def rowMap3CertCols : Fin 1 → Fin 1 := ![0]

def rowMap3CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![845]

theorem rowMap3CertCheck : rowMap3CertInv * (rowMap3).submatrix rowMap3CertRows rowMap3CertCols = 1 := by
  decide +kernel

def rowMap4 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨4+v.val, by omega⟩ : ZMod 1009)

def rowMap4CertRows : Fin 1 → Fin 2 := ![0]

def rowMap4CertCols : Fin 1 → Fin 1 := ![0]

def rowMap4CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![283]

theorem rowMap4CertCheck : rowMap4CertInv * (rowMap4).submatrix rowMap4CertRows rowMap4CertCols = 1 := by
  decide +kernel

end RectH3.Generated.FiveCore_sameA
