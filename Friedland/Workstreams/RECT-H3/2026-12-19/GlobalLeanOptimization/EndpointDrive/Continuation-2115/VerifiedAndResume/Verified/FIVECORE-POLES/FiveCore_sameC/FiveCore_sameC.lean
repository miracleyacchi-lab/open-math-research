import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.FiveCore_sameC
open Matrix

def sourceX : Matrix (Fin 3) (Fin 6) ℤ :=
  !![848,1,2,868,898,185;
  677,741,889,88,970,163;
  740,511,84,1000,270,701]

def sourceY : Matrix (Fin 3) (Fin 1) ℤ :=
  !![828;
  942;
  393]

def sourceRadial : Matrix (Fin 3) (Fin 6) ℤ :=
  fun i j => sourceX i ⟨j.val / 1, by omega⟩ * sourceY i ⟨j.val % 1, by omega⟩

def sourceF : Matrix (Fin 3) (Fin 6) ℤ :=
  !![104464647711682848,68883171595300224,-126887142963362976,-101844619982921232,0,0;
  107683477387482240,-123890581054664928,132385250566495872,0,-101844619982921232,0;
  22312137503527632,124133238622088496,-101785572386546256,0,0,-101844619982921232]

def sourcePivot : Fin 3 → Fin 6 := ![0,1,2]

def sourceFree : Fin 3 → Fin 6 := ![3,4,5]

def sourceDet : ℤ := -101844619982921232

theorem sourceAnnihilate : sourceRadial * sourceF.transpose = 0 := by
  decide +kernel

theorem sourceFreeCheck : sourceF.submatrix id sourceFree = sourceDet • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  decide +kernel

theorem sourceDetCheck : (sourceDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def sourceRankRows : Fin 3 → Fin 3 := ![0,1,2]

def sourceRankCols : Fin 3 → Fin 6 := ![0,1,2]

def sourceRankInv : Matrix (Fin 3) (Fin 3) (ZMod 1009) :=
  !![333,464,803;
  1003,295,194;
  202,376,473]

theorem sourceRankCheck : sourceRankInv * (sourceRadial.map (Int.castRingHom (ZMod 1009))).submatrix sourceRankRows sourceRankCols = 1 := by
  decide +kernel

def targetX : Matrix (Fin 3) (Fin 6) ℤ :=
  !![848,1,2,868,898,185;
  677,741,889,88,970,163;
  740,511,84,1000,270,701]

def targetY : Matrix (Fin 3) (Fin 1) ℤ :=
  !![828;
  942;
  393]

def targetRadial : Matrix (Fin 3) (Fin 6) ℤ :=
  fun i j => targetX i ⟨j.val / 1, by omega⟩ * targetY i ⟨j.val % 1, by omega⟩

def targetF : Matrix (Fin 3) (Fin 6) ℤ :=
  !![104464647711682848,68883171595300224,-126887142963362976,-101844619982921232,0,0;
  107683477387482240,-123890581054664928,132385250566495872,0,-101844619982921232,0;
  22312137503527632,124133238622088496,-101785572386546256,0,0,-101844619982921232]

def targetPivot : Fin 3 → Fin 6 := ![0,1,2]

def targetFree : Fin 3 → Fin 6 := ![3,4,5]

def targetDet : ℤ := -101844619982921232

theorem targetAnnihilate : targetRadial * targetF.transpose = 0 := by
  decide +kernel

theorem targetFreeCheck : targetF.submatrix id targetFree = targetDet • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  decide +kernel

theorem targetDetCheck : (targetDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def targetRankRows : Fin 3 → Fin 3 := ![0,1,2]

def targetRankCols : Fin 3 → Fin 6 := ![0,1,2]

def targetRankInv : Matrix (Fin 3) (Fin 3) (ZMod 1009) :=
  !![333,464,803;
  1003,295,194;
  202,376,473]

theorem targetRankCheck : targetRankInv * (targetRadial.map (Int.castRingHom (ZMod 1009))).submatrix targetRankRows targetRankCols = 1 := by
  decide +kernel

def cotangentMod : Matrix (Fin 29) (Fin 9) (ZMod 1009) :=
  !![0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0;
  151,769,399,0,0,0,0,0,0;
  666,722,388,0,0,0,0,0,0;
  353,261,875,0,0,0,0,0,0;
  832,0,0,0,0,0,0,0,0;
  0,832,0,0,0,0,0,0,0;
  0,0,832,0,0,0,0,0,0;
  0,0,0,998,385,432,0,0,0;
  0,0,0,319,61,807,0,0,0;
  0,0,0,716,275,257,0,0,0;
  0,0,0,347,0,0,0,0,0;
  0,0,0,0,347,0,0,0,0;
  0,0,0,0,0,347,0,0,0;
  0,0,0,0,0,0,185,588,990;
  0,0,0,0,0,0,689,350,462;
  0,0,0,0,0,0,800,420,631;
  0,0,0,0,0,0,585,0,0;
  0,0,0,0,0,0,0,585,0;
  0,0,0,0,0,0,0,0,585;
  821,0,0,178,0,0,36,0,0;
  0,821,0,0,178,0,0,36,0;
  0,0,821,0,0,178,0,0,36;
  914,298,337,625,323,863,685,241,66;
  666,722,388,273,805,659,947,257,985;
  706,522,741,854,297,439,606,974,536;
  741,0,0,266,0,0,789,0,0;
  0,476,0,0,593,0,0,546,0]

def cotangentInt : Matrix (Fin 29) (Fin 9) ℤ :=
  ![fun j => if j.val / 3 = 0 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 1 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 2 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 0 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) else 0,
    fun j => if j.val / 3 = 0 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 1) else 0,
    fun j => if j.val / 3 = 0 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 2) else 0,
    fun j => if j.val / 3 = 0 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 3) else 0,
    fun j => if j.val / 3 = 0 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 4) else 0,
    fun j => if j.val / 3 = 0 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 1 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) else 0,
    fun j => if j.val / 3 = 1 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 1) else 0,
    fun j => if j.val / 3 = 1 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 2) else 0,
    fun j => if j.val / 3 = 1 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 3) else 0,
    fun j => if j.val / 3 = 1 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 4) else 0,
    fun j => if j.val / 3 = 1 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 2 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) else 0,
    fun j => if j.val / 3 = 2 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 1) else 0,
    fun j => if j.val / 3 = 2 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 2) else 0,
    fun j => if j.val / 3 = 2 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 3) else 0,
    fun j => if j.val / 3 = 2 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 4) else 0,
    fun j => if j.val / 3 = 2 then (sourceY ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val % 3 = 0 then sourceX ⟨j.val / 3, by omega⟩ 5 * (sourceY ⟨j.val / 3, by omega⟩ 0) else 0,
    fun j => if j.val % 3 = 1 then sourceX ⟨j.val / 3, by omega⟩ 5 * (sourceY ⟨j.val / 3, by omega⟩ 0) else 0,
    fun j => if j.val % 3 = 2 then sourceX ⟨j.val / 3, by omega⟩ 5 * (sourceY ⟨j.val / 3, by omega⟩ 0) else 0,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 0 * (sourceY ⟨j.val / 3, by omega⟩ 0) * targetF ⟨j.val % 3, by omega⟩ 0,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 1 * (sourceY ⟨j.val / 3, by omega⟩ 0) * targetF ⟨j.val % 3, by omega⟩ 1,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 2 * (sourceY ⟨j.val / 3, by omega⟩ 0) * targetF ⟨j.val % 3, by omega⟩ 2,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 3 * (sourceY ⟨j.val / 3, by omega⟩ 0) * targetF ⟨j.val % 3, by omega⟩ 3,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 4 * (sourceY ⟨j.val / 3, by omega⟩ 0) * targetF ⟨j.val % 3, by omega⟩ 4]

theorem cotangentReadback : cotangentInt.map (Int.castRingHom (ZMod 1009)) = cotangentMod := by
  decide +kernel

def cotangentRows : Fin 9 → Fin 29 := ![3,4,5,9,10,11,15,16,17]

def cotangentCols : Fin 9 → Fin 9 := ![0,1,2,3,4,5,6,7,8]

def cotangentInv : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=
  !![152,884,934,0,0,0,0,0,0;
  701,328,379,0,0,0,0,0,0;
  177,543,6,0,0,0,0,0,0;
  0,0,0,757,340,204,0,0,0;
  0,0,0,192,359,301,0,0,0;
  0,0,0,689,985,468,0,0,0;
  0,0,0,0,0,0,844,607,566;
  0,0,0,0,0,0,414,175,113;
  0,0,0,0,0,0,319,705,883]

theorem cotangentCheck : cotangentInv * (cotangentMod).submatrix cotangentRows cotangentCols = 1 := by
  decide +kernel

def rowMap0 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨0+v.val, by omega⟩ : ZMod 1009)

def rowMap0CertRows : Fin 1 → Fin 3 := ![0]

def rowMap0CertCols : Fin 1 → Fin 1 := ![0]

def rowMap0CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![373]

theorem rowMap0CertCheck : rowMap0CertInv * (rowMap0).submatrix rowMap0CertRows rowMap0CertCols = 1 := by
  decide +kernel

def rowMap1 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨1+v.val, by omega⟩ : ZMod 1009)

def rowMap1CertRows : Fin 1 → Fin 3 := ![0]

def rowMap1CertCols : Fin 1 → Fin 1 := ![0]

def rowMap1CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![683]

theorem rowMap1CertCheck : rowMap1CertInv * (rowMap1).submatrix rowMap1CertRows rowMap1CertCols = 1 := by
  decide +kernel

def rowMap2 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨2+v.val, by omega⟩ : ZMod 1009)

def rowMap2CertRows : Fin 1 → Fin 3 := ![0]

def rowMap2CertCols : Fin 1 → Fin 1 := ![0]

def rowMap2CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![534]

theorem rowMap2CertCheck : rowMap2CertInv * (rowMap2).submatrix rowMap2CertRows rowMap2CertCols = 1 := by
  decide +kernel

def rowMap3 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨3+v.val, by omega⟩ : ZMod 1009)

def rowMap3CertRows : Fin 1 → Fin 3 := ![0]

def rowMap3CertCols : Fin 1 → Fin 1 := ![0]

def rowMap3CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![782]

theorem rowMap3CertCheck : rowMap3CertInv * (rowMap3).submatrix rowMap3CertRows rowMap3CertCols = 1 := by
  decide +kernel

def rowMap4 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨4+v.val, by omega⟩ : ZMod 1009)

def rowMap4CertRows : Fin 1 → Fin 3 := ![1]

def rowMap4CertCols : Fin 1 → Fin 1 := ![0]

def rowMap4CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![782]

theorem rowMap4CertCheck : rowMap4CertInv * (rowMap4).submatrix rowMap4CertRows rowMap4CertCols = 1 := by
  decide +kernel

end RectH3.Generated.FiveCore_sameC
