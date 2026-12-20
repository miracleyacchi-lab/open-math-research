import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.FiveCore_diffCBp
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

def targetX : Matrix (Fin 7) (Fin 6) ℤ :=
  !![201,746,932,288,506,263;
  291,107,961,314,345,500;
  422,494,230,615,352,5;
  304,91,926,262,976,836;
  472,262,969,97,661,36;
  769,508,965,942,388,1000;
  482,251,296,46,370,387]

def targetY : Matrix (Fin 7) (Fin 2) ℤ :=
  !![69,308;
  78,405;
  310,802;
  903,848;
  189,982;
  163,538;
  450,955]

def targetRadial : Matrix (Fin 7) (Fin 12) ℤ :=
  fun i j => targetX i ⟨j.val / 2, by omega⟩ * targetY i ⟨j.val % 2, by omega⟩

def targetF : Matrix (Fin 5) (Fin 12) ℤ :=
  !![20552845045010393192463130660606825320,-5566379105980716583015599256730231910,-25902597059499074297411093539494016200,5680048776269680315249999925815535580,-8620646028302368877549328678333280320,2338190901683691287293576096586367030,15674613577085033607898288067389968900,-3838928572679363202318070507077278340,0,0,0,0;
  -13033532138350123095201547247026851120,3350362270970698648394156488608095790,21451211185910028372693886760238580560,-4710104452991554481551340748574103220,7878924564564832601577671321681632560,-1187267082130811895622795768179142710,-4047600848249350525514208874096974840,0,-3838928572679363202318070507077278340,0,0,0;
  -41685884052867299260033849383333145440,12345496884894041253180122401333071000,55569779810369964460778527549245747840,-11300384605301672009498598694476471480,14535291196244336679131645816546738760,-1881824667871506577400729111251780620,-12395967964042719583559430041551074600,0,0,-3838928572679363202318070507077278340,0,0;
  23383590480201644666276771396588573340,-5769330667222231005101900948709418500,-28461613103214267514762241863381552320,5987748299443833159121360765197618000,-2323647988586831283443166435902244900,864701356553646002943701357484924300,4678809744178178297315458664901972300,0,0,0,-3838928572679363202318070507077278340,0;
  95651340672576811958431947565318503960,-24874392244816297793007699900031002870,-112817625680030217556837594652658362760,23677915813034332864577501405763565560,-24527110212989580182089937157122298120,7050080804347299723181780278578912010,22371805220121627086513010828649912620,0,0,0,0,-3838928572679363202318070507077278340]

def targetPivot : Fin 7 → Fin 12 := ![0,1,2,3,4,5,6]

def targetFree : Fin 5 → Fin 12 := ![7,8,9,10,11]

def targetDet : ℤ := -3838928572679363202318070507077278340

theorem targetAnnihilate : targetRadial * targetF.transpose = 0 := by
  decide +kernel

theorem targetFreeCheck : targetF.submatrix id targetFree = targetDet • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  decide +kernel

theorem targetDetCheck : (targetDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def targetRankRows : Fin 7 → Fin 7 := ![0,1,2,3,4,5,6]

def targetRankCols : Fin 7 → Fin 12 := ![0,1,2,3,4,5,6]

def targetRankInv : Matrix (Fin 7) (Fin 7) (ZMod 1009) :=
  !![124,644,819,478,351,51,437;
  225,167,464,508,839,268,86;
  0,256,874,881,930,680,942;
  652,70,959,184,640,59,29;
  442,493,844,229,337,534,942;
  71,181,256,334,445,326,637;
  959,502,692,131,648,205,169]

theorem targetRankCheck : targetRankInv * (targetRadial.map (Int.castRingHom (ZMod 1009))).submatrix targetRankRows targetRankCols = 1 := by
  decide +kernel

def cotangentMod : Matrix (Fin 21) (Fin 15) (ZMod 1009) :=
  !![520,501,200,526,802,0,0,0,0,0,0,0,0,0,0;
  979,36,601,240,30,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,640,493,447,409,975,0,0,0,0,0;
  0,0,0,0,0,122,74,415,704,3,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,772,416,257,149,395;
  0,0,0,0,0,0,0,0,0,0,542,518,992,975,992;
  821,0,0,0,0,178,0,0,0,0,36,0,0,0,0;
  0,821,0,0,0,0,178,0,0,0,0,36,0,0,0;
  0,0,821,0,0,0,0,178,0,0,0,0,36,0,0;
  0,0,0,821,0,0,0,0,178,0,0,0,0,36,0;
  0,0,0,0,821,0,0,0,0,178,0,0,0,0,36;
  342,596,425,556,324,777,646,762,325,683,561,482,706,558,797;
  173,18,703,864,106,455,94,420,476,1002,983,773,985,780,404;
  847,136,33,275,175,479,283,818,90,149,915,54,206,35,114;
  739,209,996,881,610,462,472,381,802,750,516,632,989,424,628;
  35,562,895,188,345,594,111,631,942,666,939,894,228,633,319;
  575,320,390,220,108,101,530,709,995,305,868,369,229,569,793;
  511,733,789,839,299,675,289,128,741,780,299,421,979,252,637;
  916,0,0,0,0,898,0,0,0,0,767,0,0,0,0;
  0,120,0,0,0,0,955,0,0,0,0,197,0,0,0;
  0,0,120,0,0,0,0,955,0,0,0,0,197,0,0]

def cotangentInt : Matrix (Fin 21) (Fin 15) ℤ :=
  ![fun j => if j.val / 5 = 0 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 0 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 1 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 1 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 2 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 2 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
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

def cotangentRows : Fin 15 → Fin 21 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def cotangentCols : Fin 15 → Fin 15 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def cotangentInv : Matrix (Fin 15) (Fin 15) (ZMod 1009) :=
  !![375,217,650,685,967,482,215,309,984,554,881,149,480,909,944;
  40,522,619,399,176,245,353,54,60,73,1002,183,170,341,881;
  418,783,201,430,502,335,666,908,634,598,512,88,348,538,251;
  129,493,75,185,501,454,45,938,63,783,530,925,950,876,438;
  742,6,830,740,548,103,417,44,353,519,182,991,234,405,200;
  597,606,422,237,187,277,929,642,228,345,536,574,442,120,36;
  985,220,517,909,144,502,224,141,155,207,538,20,222,217,745;
  504,316,870,664,612,228,365,900,158,902,649,927,521,263,989;
  734,300,119,574,560,795,262,554,738,128,339,740,981,687,569;
  52,103,740,365,804,749,107,783,727,607,765,519,513,360,78;
  520,267,411,1004,818,643,145,121,648,907,381,967,97,454,940;
  776,405,396,448,95,479,848,734,612,647,1003,72,687,876,749;
  812,957,784,532,44,510,384,516,820,681,642,865,979,332,737;
  632,867,532,146,408,402,397,926,716,289,475,499,503,337,539;
  815,475,115,322,456,366,23,114,435,662,223,535,199,335,883]

theorem cotangentCheck : cotangentInv * (cotangentMod).submatrix cotangentRows cotangentCols = 1 := by
  decide +kernel

def rowMap0 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨0+v.val, by omega⟩ : ZMod 1009)

def rowMap0CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap0CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap0CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![208,131;
  288,925]

theorem rowMap0CertCheck : rowMap0CertInv * (rowMap0).submatrix rowMap0CertRows rowMap0CertCols = 1 := by
  decide +kernel

def rowMap1 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨2+v.val, by omega⟩ : ZMod 1009)

def rowMap1CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap1CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap1CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![162,21;
  976,391]

theorem rowMap1CertCheck : rowMap1CertInv * (rowMap1).submatrix rowMap1CertRows rowMap1CertCols = 1 := by
  decide +kernel

def rowMap2 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨4+v.val, by omega⟩ : ZMod 1009)

def rowMap2CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap2CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap2CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![775,452;
  247,69]

theorem rowMap2CertCheck : rowMap2CertInv * (rowMap2).submatrix rowMap2CertRows rowMap2CertCols = 1 := by
  decide +kernel

def rowMap3 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨6+v.val, by omega⟩ : ZMod 1009)

def rowMap3CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap3CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap3CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![0,423;
  344,827]

theorem rowMap3CertCheck : rowMap3CertInv * (rowMap3).submatrix rowMap3CertRows rowMap3CertCols = 1 := by
  decide +kernel

def rowMap4 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨8+v.val, by omega⟩ : ZMod 1009)

def rowMap4CertRows : Fin 2 → Fin 5 := ![1,2]

def rowMap4CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap4CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![344,0;
  0,344]

theorem rowMap4CertCheck : rowMap4CertInv * (rowMap4).submatrix rowMap4CertRows rowMap4CertCols = 1 := by
  decide +kernel

end RectH3.Generated.FiveCore_diffCBp
