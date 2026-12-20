import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.FiveCore_diffCC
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
  !![201,746,932,288,506,263;
  308,291,107,961,314,345;
  78,405,422,494,230,615]

def targetY : Matrix (Fin 3) (Fin 1) ℤ :=
  !![69;
  500;
  352]

def targetRadial : Matrix (Fin 3) (Fin 6) ℤ :=
  fun i j => targetX i ⟨j.val / 1, by omega⟩ * targetY i ⟨j.val % 1, by omega⟩

def targetF : Matrix (Fin 3) (Fin 6) ℤ :=
  !![139114814784000,-1309182122688000,941576284176000,247009336464000,0,0;
  -192629026656000,-40549471776000,-60105562176000,0,247009336464000,0;
  913125199536000,-1645602047760000,1050555265056000,0,0,247009336464000]

def targetPivot : Fin 3 → Fin 6 := ![0,1,2]

def targetFree : Fin 3 → Fin 6 := ![3,4,5]

def targetDet : ℤ := 247009336464000

theorem targetAnnihilate : targetRadial * targetF.transpose = 0 := by
  decide +kernel

theorem targetFreeCheck : targetF.submatrix id targetFree = targetDet • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  decide +kernel

theorem targetDetCheck : (targetDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def targetRankRows : Fin 3 → Fin 3 := ![0,1,2]

def targetRankCols : Fin 3 → Fin 6 := ![0,1,2]

def targetRankInv : Matrix (Fin 3) (Fin 3) (ZMod 1009) :=
  !![142,555,571;
  287,111,268;
  791,611,51]

theorem targetRankCheck : targetRankInv * (targetRadial.map (Int.castRingHom (ZMod 1009))).submatrix targetRankRows targetRankCols = 1 := by
  decide +kernel

def cotangentMod : Matrix (Fin 11) (Fin 9) (ZMod 1009) :=
  !![262,685,582,0,0,0,0,0,0;
  0,0,0,223,433,629,0,0,0;
  0,0,0,0,0,0,938,884,608;
  821,0,0,178,0,0,36,0,0;
  0,821,0,0,178,0,0,36,0;
  0,0,821,0,0,178,0,0,36;
  100,281,702,298,10,639,819,576,886;
  967,1000,375,610,419,31,13,219,965;
  523,371,3,141,646,541,972,267,1003;
  429,0,0,154,0,0,563,0,0;
  0,488,0,0,184,0,0,263,0]

def cotangentInt : Matrix (Fin 11) (Fin 9) ℤ :=
  ![fun j => if j.val / 3 = 0 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 1 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 2 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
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

def cotangentRows : Fin 9 → Fin 11 := ![0,1,2,3,4,5,6,7,8]

def cotangentCols : Fin 9 → Fin 9 := ![0,1,2,3,4,5,6,7,8]

def cotangentInv : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=
  !![634,862,116,869,538,269,774,667,346;
  696,741,81,551,394,597,149,79,925;
  825,21,298,876,577,610,161,510,751;
  944,893,699,704,802,54,284,265,160;
  652,553,253,132,28,545,446,650,199;
  734,31,502,691,476,273,489,936,472;
  325,927,569,805,750,353,844,211,231;
  523,743,125,431,770,479,703,562,203;
  567,573,980,93,996,70,497,726,467]

theorem cotangentCheck : cotangentInv * (cotangentMod).submatrix cotangentRows cotangentCols = 1 := by
  decide +kernel

def rowMap0 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨0+v.val, by omega⟩ : ZMod 1009)

def rowMap0CertRows : Fin 1 → Fin 3 := ![0]

def rowMap0CertCols : Fin 1 → Fin 1 := ![0]

def rowMap0CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![806]

theorem rowMap0CertCheck : rowMap0CertInv * (rowMap0).submatrix rowMap0CertRows rowMap0CertCols = 1 := by
  decide +kernel

def rowMap1 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨1+v.val, by omega⟩ : ZMod 1009)

def rowMap1CertRows : Fin 1 → Fin 3 := ![0]

def rowMap1CertCols : Fin 1 → Fin 1 := ![0]

def rowMap1CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![701]

theorem rowMap1CertCheck : rowMap1CertInv * (rowMap1).submatrix rowMap1CertRows rowMap1CertCols = 1 := by
  decide +kernel

def rowMap2 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨2+v.val, by omega⟩ : ZMod 1009)

def rowMap2CertRows : Fin 1 → Fin 3 := ![0]

def rowMap2CertCols : Fin 1 → Fin 1 := ![0]

def rowMap2CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![744]

theorem rowMap2CertCheck : rowMap2CertInv * (rowMap2).submatrix rowMap2CertRows rowMap2CertCols = 1 := by
  decide +kernel

def rowMap3 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨3+v.val, by omega⟩ : ZMod 1009)

def rowMap3CertRows : Fin 1 → Fin 3 := ![0]

def rowMap3CertCols : Fin 1 → Fin 1 := ![0]

def rowMap3CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![250]

theorem rowMap3CertCheck : rowMap3CertInv * (rowMap3).submatrix rowMap3CertRows rowMap3CertCols = 1 := by
  decide +kernel

def rowMap4 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨4+v.val, by omega⟩ : ZMod 1009)

def rowMap4CertRows : Fin 1 → Fin 3 := ![1]

def rowMap4CertCols : Fin 1 → Fin 1 := ![0]

def rowMap4CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![250]

theorem rowMap4CertCheck : rowMap4CertInv * (rowMap4).submatrix rowMap4CertRows rowMap4CertCols = 1 := by
  decide +kernel

end RectH3.Generated.FiveCore_diffCC
