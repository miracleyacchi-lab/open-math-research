import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.FiveCore_diffAA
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
  !![308,291,107,961,314,345;
  78,405,422,494,230,615;
  5,310,802,304,91,926;
  976,836,903,848,472,262]

def targetY : Matrix (Fin 4) (Fin 1) ℤ :=
  !![500;
  352;
  262;
  969]

def targetRadial : Matrix (Fin 4) (Fin 6) ℤ :=
  fun i j => targetX i ⟨j.val / 1, by omega⟩ * targetY i ⟨j.val % 1, by omega⟩

def targetF : Matrix (Fin 2) (Fin 6) ℤ :=
  !![179128065541587360000,2161512847339574784000,-639622917043858176000,802458853032986688000,-4416863020393734240000,0;
  -5049174732564948480000,176352546865677600000,4039350892430483520000,2700764227927022400000,0,-4416863020393734240000]

def targetPivot : Fin 4 → Fin 6 := ![0,1,2,3]

def targetFree : Fin 2 → Fin 6 := ![4,5]

def targetDet : ℤ := -4416863020393734240000

theorem targetAnnihilate : targetRadial * targetF.transpose = 0 := by
  decide +kernel

theorem targetFreeCheck : targetF.submatrix id targetFree = targetDet • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide +kernel

theorem targetDetCheck : (targetDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def targetRankRows : Fin 4 → Fin 4 := ![0,1,2,3]

def targetRankCols : Fin 4 → Fin 6 := ![0,1,2,3]

def targetRankInv : Matrix (Fin 4) (Fin 4) (ZMod 1009) :=
  !![937,9,656,657;
  953,319,718,589;
  81,630,936,91;
  993,306,853,506]

theorem targetRankCheck : targetRankInv * (targetRadial.map (Int.castRingHom (ZMod 1009))).submatrix targetRankRows targetRankCols = 1 := by
  decide +kernel

def cotangentMod : Matrix (Fin 11) (Fin 8) (ZMod 1009) :=
  !![825,859,0,0,0,0,0,0;
  0,0,745,115,0,0,0,0;
  0,0,0,0,474,481,0,0;
  0,0,0,0,0,0,207,480;
  821,0,178,0,36,0,994,0;
  0,821,0,178,0,36,0,994;
  417,328,496,816,923,184,212,837;
  237,115,738,588,287,565,103,927;
  748,123,356,992,522,763,459,236;
  101,211,88,24,610,625,863,694;
  522,0,875,0,302,0,538,0]

def cotangentInt : Matrix (Fin 11) (Fin 8) ℤ :=
  ![fun j => if j.val / 2 = 0 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 1 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 2 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 3 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val % 2 = 0 then sourceX ⟨j.val / 2, by omega⟩ 5 * (sourceY ⟨j.val / 2, by omega⟩ 0) else 0,
    fun j => if j.val % 2 = 1 then sourceX ⟨j.val / 2, by omega⟩ 5 * (sourceY ⟨j.val / 2, by omega⟩ 0) else 0,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 0 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 0,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 1 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 1,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 2 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 2,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 3 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 3,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 4 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 4]

theorem cotangentReadback : cotangentInt.map (Int.castRingHom (ZMod 1009)) = cotangentMod := by
  decide +kernel

def cotangentRows : Fin 8 → Fin 11 := ![0,1,2,3,4,5,6,7]

def cotangentCols : Fin 8 → Fin 8 := ![0,1,2,3,4,5,6,7]

def cotangentInv : Matrix (Fin 8) (Fin 8) (ZMod 1009) :=
  !![588,629,928,95,101,727,838,548;
  133,937,59,18,51,467,573,996;
  967,113,496,556,75,892,418,492;
  974,198,77,127,567,407,12,410;
  644,641,28,643,439,372,421,844;
  624,220,715,153,933,655,527,987;
  337,579,847,291,5,819,580,54;
  88,753,814,976,660,145,885,65]

theorem cotangentCheck : cotangentInv * (cotangentMod).submatrix cotangentRows cotangentCols = 1 := by
  decide +kernel

def rowMap0 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨0+v.val, by omega⟩ : ZMod 1009)

def rowMap0CertRows : Fin 1 → Fin 2 := ![0]

def rowMap0CertCols : Fin 1 → Fin 1 := ![0]

def rowMap0CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![232]

theorem rowMap0CertCheck : rowMap0CertInv * (rowMap0).submatrix rowMap0CertRows rowMap0CertCols = 1 := by
  decide +kernel

def rowMap1 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨1+v.val, by omega⟩ : ZMod 1009)

def rowMap1CertRows : Fin 1 → Fin 2 := ![0]

def rowMap1CertCols : Fin 1 → Fin 1 := ![0]

def rowMap1CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![872]

theorem rowMap1CertCheck : rowMap1CertInv * (rowMap1).submatrix rowMap1CertRows rowMap1CertCols = 1 := by
  decide +kernel

def rowMap2 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨2+v.val, by omega⟩ : ZMod 1009)

def rowMap2CertRows : Fin 1 → Fin 2 := ![0]

def rowMap2CertCols : Fin 1 → Fin 1 := ![0]

def rowMap2CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![272]

theorem rowMap2CertCheck : rowMap2CertInv * (rowMap2).submatrix rowMap2CertRows rowMap2CertCols = 1 := by
  decide +kernel

def rowMap3 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨3+v.val, by omega⟩ : ZMod 1009)

def rowMap3CertRows : Fin 1 → Fin 2 := ![0]

def rowMap3CertCols : Fin 1 → Fin 1 := ![0]

def rowMap3CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![942]

theorem rowMap3CertCheck : rowMap3CertInv * (rowMap3).submatrix rowMap3CertRows rowMap3CertCols = 1 := by
  decide +kernel

def rowMap4 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨4+v.val, by omega⟩ : ZMod 1009)

def rowMap4CertRows : Fin 1 → Fin 2 := ![0]

def rowMap4CertCols : Fin 1 → Fin 1 := ![0]

def rowMap4CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![485]

theorem rowMap4CertCheck : rowMap4CertInv * (rowMap4).submatrix rowMap4CertRows rowMap4CertCols = 1 := by
  decide +kernel

end RectH3.Generated.FiveCore_diffAA
