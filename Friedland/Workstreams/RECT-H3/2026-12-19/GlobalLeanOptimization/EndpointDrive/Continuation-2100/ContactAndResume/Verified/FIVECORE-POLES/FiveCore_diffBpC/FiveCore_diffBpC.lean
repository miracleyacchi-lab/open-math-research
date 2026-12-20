import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.FiveCore_diffBpC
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

def targetX : Matrix (Fin 3) (Fin 6) ℤ :=
  !![97,661,36,189,982,769;
  965,942,388,1000,163,538;
  251,296,46,370,387,450]

def targetY : Matrix (Fin 3) (Fin 1) ℤ :=
  !![508;
  482;
  955]

def targetRadial : Matrix (Fin 3) (Fin 6) ℤ :=
  fun i j => targetX i ⟨j.val / 1, by omega⟩ * targetY i ⟨j.val % 1, by omega⟩

def targetF : Matrix (Fin 3) (Fin 6) ℤ :=
  !![-11476555513066080,-1022127476502960,13025740977615040,6983732653659920,0,0;
  -2965342189750800,-11733432064620560,32928092256277120,0,6983732653659920,0;
  -8074150027822080,-8649987449546000,31398440171782480,0,0,6983732653659920]

def targetPivot : Fin 3 → Fin 6 := ![0,1,2]

def targetFree : Fin 3 → Fin 6 := ![3,4,5]

def targetDet : ℤ := 6983732653659920

theorem targetAnnihilate : targetRadial * targetF.transpose = 0 := by
  decide +kernel

theorem targetFreeCheck : targetF.submatrix id targetFree = targetDet • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  decide +kernel

theorem targetDetCheck : (targetDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def targetRankRows : Fin 3 → Fin 3 := ![0,1,2]

def targetRankCols : Fin 3 → Fin 6 := ![0,1,2]

def targetRankInv : Matrix (Fin 3) (Fin 3) (ZMod 1009) :=
  !![286,117,605;
  330,872,798;
  1,967,170]

theorem targetRankCheck : targetRankInv * (targetRadial.map (Int.castRingHom (ZMod 1009))).submatrix targetRankRows targetRankCols = 1 := by
  decide +kernel

def cotangentMod : Matrix (Fin 23) (Fin 21) (ZMod 1009) :=
  !![449,363,890,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,150,236,846,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,774,984,748,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,469,639,152,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,860,222,74,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,404,803,848,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,492,943,95;
  821,0,0,870,0,0,614,0,0,867,0,0,614,0,0,421,0,0,566,0,0;
  0,821,0,0,870,0,0,614,0,0,867,0,0,614,0,0,421,0,0,566,0;
  0,0,821,0,0,870,0,0,614,0,0,867,0,0,614,0,0,421,0,0,566;
  514,333,415,229,433,73,185,59,222,991,856,382,652,497,177,173,966,813,132,113,562;
  418,221,828,693,924,1001,164,555,349,538,381,665,946,925,918,987,307,753,534,712,435;
  540,919,155,309,453,397,578,240,932,907,17,251,657,395,609,609,403,371,618,906,794;
  1006,0,0,797,0,0,338,0,0,324,0,0,823,0,0,689,0,0,486,0,0;
  0,427,0,0,291,0,0,676,0,0,525,0,0,897,0,0,767,0,0,148,0;
  129,0,0,69,0,0,667,0,0,158,0,0,196,0,0,1002,0,0,291,0,0;
  0,129,0,0,69,0,0,667,0,0,158,0,0,196,0,0,1002,0,0,291,0;
  0,0,129,0,0,69,0,0,667,0,0,158,0,0,196,0,0,1002,0,0,291;
  23,700,633,634,344,559,58,493,675,489,625,385,757,885,303,951,516,334,157,830,592;
  3,4,677,469,289,229,635,174,693,183,244,937,371,831,648,264,352,45,681,908,311;
  617,738,747,362,276,870,503,757,434,753,379,76,167,813,786,764,209,593,414,940,287;
  630,0,0,519,0,0,755,0,0,279,0,0,759,0,0,813,0,0,257,0,0;
  0,131,0,0,625,0,0,501,0,0,368,0,0,99,0,0,886,0,0,971,0]

def cotangentInt : Matrix (Fin 23) (Fin 21) ℤ :=
  ![fun j => if j.val / 3 = 0 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 1 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 2 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 3 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 4 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 5 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val / 3 = 6 then (sourceX ⟨j.val / 3, by omega⟩ 0 * targetF ⟨j.val % 3, by omega⟩ 0) + (sourceX ⟨j.val / 3, by omega⟩ 1 * targetF ⟨j.val % 3, by omega⟩ 1) + (sourceX ⟨j.val / 3, by omega⟩ 2 * targetF ⟨j.val % 3, by omega⟩ 2) + (sourceX ⟨j.val / 3, by omega⟩ 3 * targetF ⟨j.val % 3, by omega⟩ 3) + (sourceX ⟨j.val / 3, by omega⟩ 4 * targetF ⟨j.val % 3, by omega⟩ 4) + (sourceX ⟨j.val / 3, by omega⟩ 5 * targetF ⟨j.val % 3, by omega⟩ 5) else 0,
    fun j => if j.val % 3 = 0 then sourceX ⟨j.val / 3, by omega⟩ 5 * (sourceY ⟨j.val / 3, by omega⟩ 0) else 0,
    fun j => if j.val % 3 = 1 then sourceX ⟨j.val / 3, by omega⟩ 5 * (sourceY ⟨j.val / 3, by omega⟩ 0) else 0,
    fun j => if j.val % 3 = 2 then sourceX ⟨j.val / 3, by omega⟩ 5 * (sourceY ⟨j.val / 3, by omega⟩ 0) else 0,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 0 * (sourceY ⟨j.val / 3, by omega⟩ 0) * targetF ⟨j.val % 3, by omega⟩ 0,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 1 * (sourceY ⟨j.val / 3, by omega⟩ 0) * targetF ⟨j.val % 3, by omega⟩ 1,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 2 * (sourceY ⟨j.val / 3, by omega⟩ 0) * targetF ⟨j.val % 3, by omega⟩ 2,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 3 * (sourceY ⟨j.val / 3, by omega⟩ 0) * targetF ⟨j.val % 3, by omega⟩ 3,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 4 * (sourceY ⟨j.val / 3, by omega⟩ 0) * targetF ⟨j.val % 3, by omega⟩ 4,
    fun j => if j.val % 3 = 0 then sourceX ⟨j.val / 3, by omega⟩ 5 * (sourceY ⟨j.val / 3, by omega⟩ 1) else 0,
    fun j => if j.val % 3 = 1 then sourceX ⟨j.val / 3, by omega⟩ 5 * (sourceY ⟨j.val / 3, by omega⟩ 1) else 0,
    fun j => if j.val % 3 = 2 then sourceX ⟨j.val / 3, by omega⟩ 5 * (sourceY ⟨j.val / 3, by omega⟩ 1) else 0,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 0 * (sourceY ⟨j.val / 3, by omega⟩ 1) * targetF ⟨j.val % 3, by omega⟩ 0,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 1 * (sourceY ⟨j.val / 3, by omega⟩ 1) * targetF ⟨j.val % 3, by omega⟩ 1,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 2 * (sourceY ⟨j.val / 3, by omega⟩ 1) * targetF ⟨j.val % 3, by omega⟩ 2,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 3 * (sourceY ⟨j.val / 3, by omega⟩ 1) * targetF ⟨j.val % 3, by omega⟩ 3,
    fun j => sourceX ⟨j.val / 3, by omega⟩ 4 * (sourceY ⟨j.val / 3, by omega⟩ 1) * targetF ⟨j.val % 3, by omega⟩ 4]

theorem cotangentReadback : cotangentInt.map (Int.castRingHom (ZMod 1009)) = cotangentMod := by
  decide +kernel

def cotangentRows : Fin 21 → Fin 23 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21]

def cotangentCols : Fin 21 → Fin 21 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]

def cotangentInv : Matrix (Fin 21) (Fin 21) (ZMod 1009) :=
  !![258,740,638,333,763,864,778,857,105,960,216,83,868,654,130,935,118,875,418,903,11;
  19,602,680,716,520,285,797,102,735,356,381,297,493,124,87,407,774,58,629,281,320;
  794,372,861,634,268,229,186,1001,917,121,646,66,709,370,510,886,890,409,418,949,670;
  788,832,141,340,125,681,823,111,373,292,163,770,926,74,73,345,468,3,346,977,557;
  543,593,364,213,797,192,849,8,674,448,395,407,685,93,947,797,97,469,534,501,8;
  589,120,892,417,619,69,340,448,502,255,660,456,284,927,615,351,14,558,813,145,877;
  181,495,682,906,993,933,283,968,934,95,521,317,273,189,787,932,874,762,499,223,267;
  173,881,179,529,909,739,875,834,379,748,448,710,657,350,941,47,953,938,472,108,39;
  122,765,660,390,283,218,566,448,499,933,439,845,16,987,535,204,38,206,673,477,69;
  656,716,647,977,105,799,761,394,77,305,602,113,743,985,594,714,164,964,248,275,225;
  578,452,887,561,792,448,429,901,595,608,469,952,999,393,751,651,456,130,983,341,659;
  206,139,196,223,575,610,681,712,381,519,718,37,969,805,606,842,365,369,685,652,266;
  826,713,945,1001,515,952,554,68,61,78,398,135,589,310,427,653,563,787,279,431,665;
  921,322,749,764,52,19,237,142,312,137,341,52,948,557,821,525,75,816,852,965,848;
  700,456,133,528,581,360,759,829,264,346,951,184,919,44,892,817,595,132,501,59,663;
  385,757,750,695,64,851,623,837,390,829,389,470,705,729,801,155,605,320,559,340,646;
  534,562,125,945,750,987,853,237,210,285,812,466,108,922,113,599,696,480,581,500,948;
  803,90,970,867,680,578,146,951,641,224,426,627,390,800,167,807,590,897,910,978,665;
  468,284,580,401,5,822,585,1005,272,178,884,300,667,260,540,337,60,328,62,69,718;
  667,89,809,26,819,714,972,822,614,626,295,603,1002,666,287,127,743,551,82,333,421;
  440,301,256,108,798,806,970,698,80,1000,693,862,991,242,451,499,78,649,405,883,610]

theorem cotangentCheck : cotangentInv * (cotangentMod).submatrix cotangentRows cotangentCols = 1 := by
  decide +kernel

def rowMap0 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨0+v.val, by omega⟩ : ZMod 1009)

def rowMap0CertRows : Fin 1 → Fin 3 := ![0]

def rowMap0CertCols : Fin 1 → Fin 1 := ![0]

def rowMap0CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![306]

theorem rowMap0CertCheck : rowMap0CertInv * (rowMap0).submatrix rowMap0CertRows rowMap0CertCols = 1 := by
  decide +kernel

def rowMap1 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨1+v.val, by omega⟩ : ZMod 1009)

def rowMap1CertRows : Fin 1 → Fin 3 := ![0]

def rowMap1CertCols : Fin 1 → Fin 1 := ![0]

def rowMap1CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![562]

theorem rowMap1CertCheck : rowMap1CertInv * (rowMap1).submatrix rowMap1CertRows rowMap1CertCols = 1 := by
  decide +kernel

def rowMap2 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨2+v.val, by omega⟩ : ZMod 1009)

def rowMap2CertRows : Fin 1 → Fin 3 := ![0]

def rowMap2CertCols : Fin 1 → Fin 1 := ![0]

def rowMap2CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![743]

theorem rowMap2CertCheck : rowMap2CertInv * (rowMap2).submatrix rowMap2CertRows rowMap2CertCols = 1 := by
  decide +kernel

def rowMap3 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨3+v.val, by omega⟩ : ZMod 1009)

def rowMap3CertRows : Fin 1 → Fin 3 := ![0]

def rowMap3CertCols : Fin 1 → Fin 1 := ![0]

def rowMap3CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![574]

theorem rowMap3CertCheck : rowMap3CertInv * (rowMap3).submatrix rowMap3CertRows rowMap3CertCols = 1 := by
  decide +kernel

def rowMap4 : Matrix (Fin 3) (Fin 1) (ZMod 1009) :=
  fun z v => (targetF z ⟨4+v.val, by omega⟩ : ZMod 1009)

def rowMap4CertRows : Fin 1 → Fin 3 := ![1]

def rowMap4CertCols : Fin 1 → Fin 1 := ![0]

def rowMap4CertInv : Matrix (Fin 1) (Fin 1) (ZMod 1009) :=
  !![574]

theorem rowMap4CertCheck : rowMap4CertInv * (rowMap4).submatrix rowMap4CertRows rowMap4CertCols = 1 := by
  decide +kernel

end RectH3.Generated.FiveCore_diffBpC
