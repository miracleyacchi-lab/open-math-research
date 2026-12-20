import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.FiveCore_diffABp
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

def targetX : Matrix (Fin 7) (Fin 6) ℤ :=
  !![308,291,107,961,314,345;
  405,422,494,230,615,352;
  802,304,91,926,262,976;
  848,472,262,969,97,661;
  982,769,508,965,942,388;
  538,482,251,296,46,370;
  955,271,980,712,700,183]

def targetY : Matrix (Fin 7) (Fin 2) ℤ :=
  !![500,78;
  5,310;
  836,903;
  36,189;
  1000,163;
  387,450;
  529,276]

def targetRadial : Matrix (Fin 7) (Fin 12) ℤ :=
  fun i j => targetX i ⟨j.val / 2, by omega⟩ * targetY i ⟨j.val % 2, by omega⟩

def targetF : Matrix (Fin 5) (Fin 12) ℤ :=
  !![-24959926337411063469137518051203754440,63481606134052755787260836864541795900,38282696011309799891751829806354738840,-70792471737250751019019006541071094040,-10196234018398964724049515291726107520,20352959291914430392391462187587376120,1368635273197296972876216170672429160,-25701522492514640027634759953869052400,0,0,0,0;
  -21869411643915856713082710162488458800,44415616653944325957995573342039064000,80895410747984562692689393829973370800,-119215128963544702441530079374994608000,-18802866636777605739685111747874570400,65455424740541593022255672019332688000,-4721513478544625416692071585760752400,0,-25701522492514640027634759953869052400,0,0,0;
  13705369622188223270070811068701838360,8769015787112970880584332368741149900,16147062559269374279342793465075299640,-51162098273437646193406005910872696840,-39139142152168894280537294846170917120,68761758350798535756848430785041716120,-2830122568195327434409138440544935240,0,0,-25701522492514640027634759953869052400,0,0;
  48070444597706757954556097739491443200,-27807482300221528339995037082008688400,-54999525014459053430349748356663771600,66621870170219812815046625450220712800,-12566645425759745107919822096444659200,-33574300220476569913916420273052016800,10700281866994471290781716583148920800,0,0,0,-25701522492514640027634759953869052400,0;
  21814726782500246769632321077756145880,17878461380528575754615425183635351300,-12174992896489939602548151757335472680,-1335605345112949122353823157094692920,-27122459369463318111373895494383394560,5112120234566904929905525795630238760,234777829165378810519975065855863280,0,0,0,0,-25701522492514640027634759953869052400]

def targetPivot : Fin 7 → Fin 12 := ![0,1,2,3,4,5,6]

def targetFree : Fin 5 → Fin 12 := ![7,8,9,10,11]

def targetDet : ℤ := -25701522492514640027634759953869052400

theorem targetAnnihilate : targetRadial * targetF.transpose = 0 := by
  decide +kernel

theorem targetFreeCheck : targetF.submatrix id targetFree = targetDet • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  decide +kernel

theorem targetDetCheck : (targetDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def targetRankRows : Fin 7 → Fin 7 := ![0,1,2,3,4,5,6]

def targetRankCols : Fin 7 → Fin 12 := ![0,1,2,3,4,5,6]

def targetRankInv : Matrix (Fin 7) (Fin 7) (ZMod 1009) :=
  !![174,299,623,946,758,622,388;
  522,936,261,278,589,180,972;
  457,248,175,550,646,786,117;
  475,988,791,633,579,875,613;
  887,830,52,269,890,564,838;
  433,544,404,37,315,441,764;
  779,927,99,917,607,194,962]

theorem targetRankCheck : targetRankInv * (targetRadial.map (Int.castRingHom (ZMod 1009))).submatrix targetRankRows targetRankCols = 1 := by
  decide +kernel

def cotangentMod : Matrix (Fin 23) (Fin 20) (ZMod 1009) :=
  !![686,541,885,244,437,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  334,185,111,751,75,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,181,794,888,434,353,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,663,780,391,635,512,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,382,445,764,531,38,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,930,573,862,442,271,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,693,13,651,82,527;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,396,387,32,912,644;
  821,0,0,0,0,178,0,0,0,0,36,0,0,0,0,994,0,0,0,0;
  0,821,0,0,0,0,178,0,0,0,0,36,0,0,0,0,994,0,0,0;
  0,0,821,0,0,0,0,178,0,0,0,0,36,0,0,0,0,994,0,0;
  0,0,0,821,0,0,0,0,178,0,0,0,0,36,0,0,0,0,994,0;
  0,0,0,0,821,0,0,0,0,178,0,0,0,0,36,0,0,0,0,994;
  428,686,501,802,59,105,107,262,937,196,1003,311,158,696,796,883,477,291,490,572;
  750,246,281,129,32,217,612,10,1,55,593,138,576,663,141,345,880,997,806,943;
  902,643,661,612,41,497,559,730,769,894,922,834,396,243,684,243,454,564,713,699;
  342,820,227,581,538,222,727,643,979,66,759,563,194,661,362,72,863,154,972,485;
  269,197,488,580,927,414,547,556,330,684,471,615,33,858,164,188,419,116,998,179;
  825,764,636,583,577,452,887,675,871,798,368,490,746,852,864,254,744,482,610,377;
  360,490,614,852,596,983,357,505,73,809,416,342,1001,850,173,89,990,561,177,607;
  187,0,0,0,0,93,0,0,0,0,530,0,0,0,0,419,0,0,0,0;
  0,963,0,0,0,0,727,0,0,0,0,244,0,0,0,0,575,0,0,0;
  0,0,963,0,0,0,0,727,0,0,0,0,244,0,0,0,0,575,0,0]

def cotangentInt : Matrix (Fin 23) (Fin 20) ℤ :=
  ![fun j => if j.val / 5 = 0 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 0 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 1 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 1 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 2 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 2 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 3 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 3 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val % 5 = 0 then sourceX ⟨j.val / 5, by omega⟩ 5 * (sourceY ⟨j.val / 5, by omega⟩ 0) else 0,
    fun j => if j.val % 5 = 1 then sourceX ⟨j.val / 5, by omega⟩ 5 * (sourceY ⟨j.val / 5, by omega⟩ 0) else 0,
    fun j => if j.val % 5 = 2 then sourceX ⟨j.val / 5, by omega⟩ 5 * (sourceY ⟨j.val / 5, by omega⟩ 0) else 0,
    fun j => if j.val % 5 = 3 then sourceX ⟨j.val / 5, by omega⟩ 5 * (sourceY ⟨j.val / 5, by omega⟩ 0) else 0,
    fun j => if j.val % 5 = 4 then sourceX ⟨j.val / 5, by omega⟩ 5 * (sourceY ⟨j.val / 5, by omega⟩ 0) else 0,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 0 * (sourceY ⟨j.val / 5, by omega⟩ 0) * targetF ⟨j.val % 5, by omega⟩ 0,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 0 * (sourceY ⟨j.val / 5, by omega⟩ 0) * targetF ⟨j.val % 5, by omega⟩ 1,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 1 * (sourceY ⟨j.val / 5, by omega⟩ 0) * targetF ⟨j.val % 5, by omega⟩ 2,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 1 * (sourceY ⟨j.val / 5, by omega⟩ 0) * targetF ⟨j.val % 5, by omega⟩ 3,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 2 * (sourceY ⟨j.val / 5, by omega⟩ 0) * targetF ⟨j.val % 5, by omega⟩ 4,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 2 * (sourceY ⟨j.val / 5, by omega⟩ 0) * targetF ⟨j.val % 5, by omega⟩ 5,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 3 * (sourceY ⟨j.val / 5, by omega⟩ 0) * targetF ⟨j.val % 5, by omega⟩ 6,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 3 * (sourceY ⟨j.val / 5, by omega⟩ 0) * targetF ⟨j.val % 5, by omega⟩ 7,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 4 * (sourceY ⟨j.val / 5, by omega⟩ 0) * targetF ⟨j.val % 5, by omega⟩ 8,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 4 * (sourceY ⟨j.val / 5, by omega⟩ 0) * targetF ⟨j.val % 5, by omega⟩ 9]

theorem cotangentReadback : cotangentInt.map (Int.castRingHom (ZMod 1009)) = cotangentMod := by
  decide +kernel

def cotangentRows : Fin 20 → Fin 23 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def cotangentCols : Fin 20 → Fin 20 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

def cotangentInv : Matrix (Fin 20) (Fin 20) (ZMod 1009) :=
  !![639,214,104,610,392,979,159,646,656,351,567,515,310,520,398,518,282,223,54,225;
  718,311,356,161,777,713,635,39,690,378,673,524,342,984,493,670,84,964,320,279;
  202,619,654,652,883,545,390,281,21,183,154,744,228,644,885,285,298,676,946,306;
  99,476,163,250,613,120,230,830,628,309,74,785,455,800,93,360,58,372,480,904;
  860,64,996,925,476,739,415,408,923,920,752,112,914,500,959,59,152,581,607,442;
  658,449,756,759,308,885,916,536,100,112,854,895,775,439,60,690,469,41,582,550;
  161,261,576,259,978,343,869,473,165,544,150,761,693,667,354,974,334,312,432,192;
  567,67,279,395,346,679,469,797,159,375,30,278,203,760,42,343,14,396,265,543;
  602,11,352,200,702,435,886,140,939,496,151,192,933,782,58,830,177,377,820,693;
  484,850,515,487,768,665,0,363,24,996,570,950,162,978,288,54,782,290,185,421;
  589,144,96,560,719,790,676,286,940,878,383,7,399,632,282,751,208,104,459,559;
  297,932,496,102,51,17,699,772,968,478,798,907,334,499,87,96,400,930,312,390;
  881,599,890,463,67,583,824,440,496,496,838,260,859,303,509,566,75,457,754,464;
  597,299,1003,687,13,658,695,492,127,59,561,900,931,686,30,635,389,613,992,887;
  392,917,801,50,869,815,959,84,579,509,8,261,7,457,602,892,62,447,97,139;
  944,570,297,822,602,666,544,363,333,786,180,954,484,478,302,942,445,161,470,945;
  82,898,604,695,577,18,735,183,880,847,238,133,501,345,585,566,171,848,721,323;
  997,394,277,452,330,608,368,467,796,118,437,114,873,60,718,175,849,485,228,695;
  340,869,169,687,6,394,420,646,886,473,1000,990,204,25,940,471,20,139,176,973;
  547,50,461,427,861,787,60,1,667,972,856,406,910,449,175,495,595,192,269,866]

theorem cotangentCheck : cotangentInv * (cotangentMod).submatrix cotangentRows cotangentCols = 1 := by
  decide +kernel

def rowMap0 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨0+v.val, by omega⟩ : ZMod 1009)

def rowMap0CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap0CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap0CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![997,578;
  378,176]

theorem rowMap0CertCheck : rowMap0CertInv * (rowMap0).submatrix rowMap0CertRows rowMap0CertCols = 1 := by
  decide +kernel

def rowMap1 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨2+v.val, by omega⟩ : ZMod 1009)

def rowMap1CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap1CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap1CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![529,717;
  401,481]

theorem rowMap1CertCheck : rowMap1CertInv * (rowMap1).submatrix rowMap1CertRows rowMap1CertCols = 1 := by
  decide +kernel

def rowMap2 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨4+v.val, by omega⟩ : ZMod 1009)

def rowMap2CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap2CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap2CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![199,423;
  90,251]

theorem rowMap2CertCheck : rowMap2CertInv * (rowMap2).submatrix rowMap2CertRows rowMap2CertCols = 1 := by
  decide +kernel

def rowMap3 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨6+v.val, by omega⟩ : ZMod 1009)

def rowMap3CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap3CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap3CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![0,919;
  989,756]

theorem rowMap3CertCheck : rowMap3CertInv * (rowMap3).submatrix rowMap3CertRows rowMap3CertCols = 1 := by
  decide +kernel

def rowMap4 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨8+v.val, by omega⟩ : ZMod 1009)

def rowMap4CertRows : Fin 2 → Fin 5 := ![1,2]

def rowMap4CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap4CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![989,0;
  0,989]

theorem rowMap4CertCheck : rowMap4CertInv * (rowMap4).submatrix rowMap4CertRows rowMap4CertCols = 1 := by
  decide +kernel

end RectH3.Generated.FiveCore_diffABp
