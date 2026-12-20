import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.FiveCore_diffBpA
open Matrix

def sourceX : Matrix (Fin 7) (Fin 6) ℤ :=
  !![848,1,2,868,898,185;
  741,889,88,970,163,942;
  84,1000,270,701,393,201;
  288,506,263,69,308,291;
  314,345,500,78,405,422;
  615,352,5,310,802,304;
  262,976,836,903,848,472]

def sourceY : Matrix (Fin 7) (Fin 2) ℤ :=
  !![828,677;
  740,511;
  746,932;
  107,961;
  494,230;
  91,926;
  262,969]

def sourceRadial : Matrix (Fin 7) (Fin 12) ℤ :=
  fun i j => sourceX i ⟨j.val / 2, by omega⟩ * sourceY i ⟨j.val % 2, by omega⟩

def sourceF : Matrix (Fin 5) (Fin 12) ℤ :=
  !![-5207353083984084967661757564065316538620,2796526898618639407292082884142648329560,1066191532421253971287974953128410222400,-2867561433445504819119943744408530307400,620934664769176767205862490506110570540,3156819930810827738934781607126105576980,4383370076033195245490931868193085629560,-1878293466028943799156052477581489644480,0,0,0,0;
  -174109260071437495157595881337620832280,-500064034770956713571587730345025724560,-3229883440833004825790407127021908153280,1444242007541690395058975869245630586160,3983497747682089832365450754306973582200,-1789846498953445152826696763892517138360,2509310846821246284711156201918737664240,0,-1878293466028943799156052477581489644480,0,0,0;
  -4992886018045470924062024697932978797784,3620016346063207313714019732968764670768,-955012021057773631288512559675671810496,-1426453244019646879907382295824172952144,2699464274311229762714106363130555657272,1388515233736063052288756285129182218696,3568639038990109209211189205137371093552,0,0,-1878293466028943799156052477581489644480,0,0;
  1776951667056537320135777941166533522760,646716765956910636084125068140157841200,3245436397735007131827746361675637086080,-1455330737842693263510277599912624719120,-1987791014546894226219948021580854753640,1686771571927574424694165613646758505960,-1853239352880094808135499448583784676560,0,0,0,-1878293466028943799156052477581489644480,0;
  1098065732772435942215799584330731133928,1070395008858006940507791795645082587184,2035641905828795660502571958308361457472,-517997830032083013602638137906896000272,-1998850646449999538820450090790228098824,1602087814780612928113654552638400064328,-1600738065910453847312242864898932904784,0,0,0,0,-1878293466028943799156052477581489644480]

def sourcePivot : Fin 7 → Fin 12 := ![0,1,2,3,4,5,6]

def sourceFree : Fin 5 → Fin 12 := ![7,8,9,10,11]

def sourceDet : ℤ := -1878293466028943799156052477581489644480

theorem sourceAnnihilate : sourceRadial * sourceF.transpose = 0 := by
  decide +kernel

theorem sourceFreeCheck : sourceF.submatrix id sourceFree = sourceDet • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  decide +kernel

theorem sourceDetCheck : (sourceDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def sourceRankRows : Fin 7 → Fin 7 := ![0,1,2,3,4,5,6]

def sourceRankCols : Fin 7 → Fin 12 := ![0,1,2,3,4,5,6]

def sourceRankInv : Matrix (Fin 7) (Fin 7) (ZMod 1009) :=
  !![218,202,948,983,986,588,21;
  34,5,305,340,159,222,817;
  278,698,197,832,486,735,708;
  621,164,957,286,176,866,83;
  662,55,508,73,777,794,575;
  263,326,495,555,875,132,796;
  745,2,70,89,470,910,696]

theorem sourceRankCheck : sourceRankInv * (sourceRadial.map (Int.castRingHom (ZMod 1009))).submatrix sourceRankRows sourceRankCols = 1 := by
  decide +kernel

def targetX : Matrix (Fin 4) (Fin 6) ℤ :=
  !![97,661,36,189,982,769;
  965,942,388,1000,163,538;
  251,296,46,370,387,450;
  271,980,712,700,183,529]

def targetY : Matrix (Fin 4) (Fin 1) ℤ :=
  !![508;
  482;
  955;
  276]

def targetRadial : Matrix (Fin 4) (Fin 6) ℤ :=
  fun i j => targetX i ⟨j.val / 1, by omega⟩ * targetY i ⟨j.val % 1, by omega⟩

def targetF : Matrix (Fin 2) (Fin 6) ℤ :=
  !![4455493751915658460800,-4159077589515049142400,6685993618010515353600,-3428045195073414739200,2774106073680372144000,0;
  3770747881104403578240,-2814506829083541309120,4552281202729395722880,-4246260446568099293760,0,2774106073680372144000]

def targetPivot : Fin 4 → Fin 6 := ![0,1,2,3]

def targetFree : Fin 2 → Fin 6 := ![4,5]

def targetDet : ℤ := 2774106073680372144000

theorem targetAnnihilate : targetRadial * targetF.transpose = 0 := by
  decide +kernel

theorem targetFreeCheck : targetF.submatrix id targetFree = targetDet • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide +kernel

theorem targetDetCheck : (targetDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def targetRankRows : Fin 4 → Fin 4 := ![0,1,2,3]

def targetRankCols : Fin 4 → Fin 6 := ![0,1,2,3]

def targetRankInv : Matrix (Fin 4) (Fin 4) (ZMod 1009) :=
  !![638,650,664,723;
  1,778,568,961;
  643,718,398,109;
  490,140,42,737]

theorem targetRankCheck : targetRankInv * (targetRadial.map (Int.castRingHom (ZMod 1009))).submatrix targetRankRows targetRankCols = 1 := by
  decide +kernel

def cotangentMod : Matrix (Fin 21) (Fin 14) (ZMod 1009) :=
  !![571,945,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,516,464,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,849,705,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,905,505,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,583,965,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,398,463,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,913,268;
  821,0,870,0,614,0,867,0,614,0,421,0,566,0;
  0,821,0,870,0,614,0,867,0,614,0,421,0,566;
  803,797,929,94,821,120,231,561,41,532,975,494,324,931;
  786,559,241,794,207,929,273,845,345,203,649,183,391,970;
  536,514,800,978,925,311,549,598,114,659,313,703,591,947;
  133,184,654,222,823,122,771,308,174,309,397,792,652,462;
  336,0,841,0,962,0,165,0,772,0,587,0,133,0;
  129,0,69,0,667,0,158,0,196,0,1002,0,291,0;
  0,129,0,69,0,667,0,158,0,196,0,1002,0,291;
  882,124,272,84,601,883,283,399,207,791,408,126,844,320;
  416,663,795,731,943,84,151,83,659,262,284,831,595,160;
  448,23,307,509,290,632,725,571,674,940,280,645,680,125;
  322,711,198,456,498,780,748,41,657,871,281,586,378,45;
  70,0,773,0,907,0,58,0,723,0,19,0,334,0]

def cotangentInt : Matrix (Fin 21) (Fin 14) ℤ :=
  ![fun j => if j.val / 2 = 0 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 1 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 2 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 3 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 4 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 5 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val / 2 = 6 then (sourceX ⟨j.val / 2, by omega⟩ 0 * targetF ⟨j.val % 2, by omega⟩ 0) + (sourceX ⟨j.val / 2, by omega⟩ 1 * targetF ⟨j.val % 2, by omega⟩ 1) + (sourceX ⟨j.val / 2, by omega⟩ 2 * targetF ⟨j.val % 2, by omega⟩ 2) + (sourceX ⟨j.val / 2, by omega⟩ 3 * targetF ⟨j.val % 2, by omega⟩ 3) + (sourceX ⟨j.val / 2, by omega⟩ 4 * targetF ⟨j.val % 2, by omega⟩ 4) + (sourceX ⟨j.val / 2, by omega⟩ 5 * targetF ⟨j.val % 2, by omega⟩ 5) else 0,
    fun j => if j.val % 2 = 0 then sourceX ⟨j.val / 2, by omega⟩ 5 * (sourceY ⟨j.val / 2, by omega⟩ 0) else 0,
    fun j => if j.val % 2 = 1 then sourceX ⟨j.val / 2, by omega⟩ 5 * (sourceY ⟨j.val / 2, by omega⟩ 0) else 0,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 0 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 0,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 1 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 1,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 2 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 2,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 3 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 3,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 4 * (sourceY ⟨j.val / 2, by omega⟩ 0) * targetF ⟨j.val % 2, by omega⟩ 4,
    fun j => if j.val % 2 = 0 then sourceX ⟨j.val / 2, by omega⟩ 5 * (sourceY ⟨j.val / 2, by omega⟩ 1) else 0,
    fun j => if j.val % 2 = 1 then sourceX ⟨j.val / 2, by omega⟩ 5 * (sourceY ⟨j.val / 2, by omega⟩ 1) else 0,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 0 * (sourceY ⟨j.val / 2, by omega⟩ 1) * targetF ⟨j.val % 2, by omega⟩ 0,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 1 * (sourceY ⟨j.val / 2, by omega⟩ 1) * targetF ⟨j.val % 2, by omega⟩ 1,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 2 * (sourceY ⟨j.val / 2, by omega⟩ 1) * targetF ⟨j.val % 2, by omega⟩ 2,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 3 * (sourceY ⟨j.val / 2, by omega⟩ 1) * targetF ⟨j.val % 2, by omega⟩ 3,
    fun j => sourceX ⟨j.val / 2, by omega⟩ 4 * (sourceY ⟨j.val / 2, by omega⟩ 1) * targetF ⟨j.val % 2, by omega⟩ 4]

theorem cotangentReadback : cotangentInt.map (Int.castRingHom (ZMod 1009)) = cotangentMod := by
  decide +kernel

def cotangentRows : Fin 14 → Fin 21 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,14]

def cotangentCols : Fin 14 → Fin 14 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13]

def cotangentInv : Matrix (Fin 14) (Fin 14) (ZMod 1009) :=
  !![710,637,223,829,359,679,309,887,825,853,788,949,965,160;
  517,654,145,349,980,808,124,898,1007,437,535,789,175,923;
  708,674,654,841,195,564,68,471,555,661,406,1007,29,94;
  500,727,821,326,18,347,829,59,905,387,53,124,220,226;
  125,537,550,63,949,39,4,115,114,164,556,991,70,926;
  837,36,298,551,244,245,51,205,949,73,26,275,388,203;
  420,348,319,452,257,792,392,824,176,50,112,59,701,243;
  586,745,767,181,988,269,816,871,284,310,89,164,512,94;
  776,891,460,813,937,440,478,585,210,311,539,789,615,229;
  192,959,41,430,720,785,784,436,260,337,331,112,329,764;
  961,760,463,706,508,327,769,552,445,138,67,287,332,491;
  342,639,611,267,921,340,701,103,487,278,910,856,157,916;
  126,122,406,177,259,283,483,834,617,548,701,975,428,849;
  768,119,793,214,906,764,862,615,974,121,477,33,831,274]

theorem cotangentCheck : cotangentInv * (cotangentMod).submatrix cotangentRows cotangentCols = 1 := by
  decide +kernel

def rowMap0 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨0+v.val, by omega⟩ : ZMod 1009)

def rowMap0CertRows : Fin 1 → Fin 2 := ![0]

def rowMap0CertCols : Fin 1 → Fin 1 := ![0]

def rowMap0CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![461]

theorem rowMap0CertCheck : rowMap0CertInv * (rowMap0).submatrix rowMap0CertRows rowMap0CertCols = 1 := by
  decide +kernel

def rowMap1 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨1+v.val, by omega⟩ : ZMod 1009)

def rowMap1CertRows : Fin 1 → Fin 2 := ![0]

def rowMap1CertCols : Fin 1 → Fin 1 := ![0]

def rowMap1CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![494]

theorem rowMap1CertCheck : rowMap1CertInv * (rowMap1).submatrix rowMap1CertRows rowMap1CertCols = 1 := by
  decide +kernel

def rowMap2 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨2+v.val, by omega⟩ : ZMod 1009)

def rowMap2CertRows : Fin 1 → Fin 2 := ![0]

def rowMap2CertCols : Fin 1 → Fin 1 := ![0]

def rowMap2CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![485]

theorem rowMap2CertCheck : rowMap2CertInv * (rowMap2).submatrix rowMap2CertRows rowMap2CertCols = 1 := by
  decide +kernel

def rowMap3 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨3+v.val, by omega⟩ : ZMod 1009)

def rowMap3CertRows : Fin 1 → Fin 2 := ![0]

def rowMap3CertCols : Fin 1 → Fin 1 := ![0]

def rowMap3CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![465]

theorem rowMap3CertCheck : rowMap3CertInv * (rowMap3).submatrix rowMap3CertRows rowMap3CertCols = 1 := by
  decide +kernel

def rowMap4 : Matrix (Fin 2) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨4+v.val, by omega⟩ : ZMod 1009)

def rowMap4CertRows : Fin 1 → Fin 2 := ![0]

def rowMap4CertCols : Fin 1 → Fin 1 := ![0]

def rowMap4CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![267]

theorem rowMap4CertCheck : rowMap4CertInv * (rowMap4).submatrix rowMap4CertRows rowMap4CertCols = 1 := by
  decide +kernel

end RectH3.Generated.FiveCore_diffBpA
