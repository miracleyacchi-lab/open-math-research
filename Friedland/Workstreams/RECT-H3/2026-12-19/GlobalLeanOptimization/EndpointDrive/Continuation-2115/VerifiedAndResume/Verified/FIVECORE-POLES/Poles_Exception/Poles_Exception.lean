import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.Poles_Exception
open Matrix

def sourceX : Matrix (Fin 5) (Fin 7) ℤ :=
  !![848,1,2,868,898,185,828;
  677,741,889,88,970,163,942;
  740,511,84,1000,270,701,393;
  201,746,932,288,506,263,69;
  308,291,107,961,314,345,500]

def sourceRankRows : Fin 5 → Fin 5 := ![0,1,2,3,4]

def sourceRankCols : Fin 5 → Fin 7 := ![0,1,2,3,4]

def sourceRankInv : Matrix (Fin 5) (Fin 5) (ZMod 1009) :=
  !![275,736,515,283,167;
  20,397,83,712,364;
  144,215,128,368,978;
  635,917,570,196,927;
  788,693,750,908,101]

theorem sourceRankCheck : sourceRankInv * (sourceX.map (Int.castRingHom (ZMod 1009))).submatrix sourceRankRows sourceRankCols = 1 := by
  decide +kernel

def targetX : Matrix (Fin 9) (Fin 7) ℤ :=
  !![78,405,422,494,230,615,352;
  802,304,91,926,262,976,836;
  472,262,969,97,661,36,189;
  508,965,942,388,1000,163,538;
  296,46,370,387,450,955,271;
  700,183,529,276,422,851,543;
  416,174,639,431,557,819,833;
  442,724,638,221,114,234,210;
  160,758,695,756,292,312,273]

def targetY : Matrix (Fin 9) (Fin 2) ℤ :=
  !![5,310;
  903,848;
  982,769;
  482,251;
  980,712;
  304,911;
  101,59;
  865,810;
  182,430]

def targetRadial : Matrix (Fin 9) (Fin 14) ℤ :=
  fun i j => targetX i ⟨j.val / 2, by omega⟩ * targetY i ⟨j.val % 2, by omega⟩

def targetF : Matrix (Fin 5) (Fin 14) ℤ :=
  !![6205525784747073105362966864796718859370936000,-12293147896203388946351972747693687313099084000,49081556276415281471592230667270797550954912000,-81294608850787224688998158790038710841100528000,-34192732823154063959995507006277047334471760000,72524681702807147980132297754529732271219056000,-10283669689997023690560352869820361395513104000,32682904344662065139567670607902909131630136000,16914596207650165122423060531225268802557584000,-56278641460304179799696612684865916645216488000,0,0,0,0;
  218387287582238559493019020081999246556649059200,299971626272006044280572412198078267214866888400,-1420566269545909808965822956354889898880725648000,2096566030970904286712677648829196538990235940800,-348106696738961937056770083065226979343372060800,-527475200558575259926175582774982988049917728000,535041398231833172306048668838923135215338241600,-1305937985644900763043935132137398542057553001600,779091391068861250470453871928220061823779747200,0,-56278641460304179799696612684865916645216488000,0,0,0;
  228659098009900312421846145479317419537536017600,559910993480848128244060977075343480915781947200,-2024184445782575531839761720898457647616056640000,3011414105253163221821635242082935245488406590400,-327734170230898912936873566693434533801184166400,-974463388822567983957570013285463543823463248000,486879200851245423184513277354237711243716492800,-1640266408718117349016959594086710628620832444800,1109788297336305190533056029877557131416178897600,0,0,-56278641460304179799696612684865916645216488000,0,0;
  -209938298369240374906197262265403502501350196000,1001516131369403416285394837200262973913808328000,-2365072520418874902242247111325195337198568856000,3466996272541920935907782092836594335969062000000,491105227590566864612935698822263824827054232000,-1931101559566586340814365261850746905164512432000,202949579574461884848760063193197873679840568000,-1336619374775041288428418413884971540286355824000,1088031051145777170480062807793644123170736232000,0,0,0,-56278641460304179799696612684865916645216488000,0;
  -106680575975979602221712309067238518062079088000,779152365882124460387054455762029172559097732000,-1885623747068417952911759101505775270266362960000,2773615960593820865596240501768860927089045680000,281052967200825507436713930541276332197968384000,-1452878371016643876127400048968451801363938152000,158916533330615898876284972039117153521586160000,-1103696438235793969137898822154698346864622512000,898961964100059642901836848953294820255304480000,0,0,0,0,-56278641460304179799696612684865916645216488000]

def targetPivot : Fin 9 → Fin 14 := ![0,1,2,3,4,5,6,7,8]

def targetFree : Fin 5 → Fin 14 := ![9,10,11,12,13]

def targetDet : ℤ := -56278641460304179799696612684865916645216488000

theorem targetAnnihilate : targetRadial * targetF.transpose = 0 := by
  decide +kernel

theorem targetFreeCheck : targetF.submatrix id targetFree = targetDet • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  decide +kernel

theorem targetDetCheck : (targetDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def targetRankRows : Fin 9 → Fin 9 := ![0,1,2,3,4,5,6,7,8]

def targetRankCols : Fin 9 → Fin 14 := ![0,1,2,3,4,5,6,7,8]

def targetRankInv : Matrix (Fin 9) (Fin 9) (ZMod 1009) :=
  !![533,172,115,704,857,258,235,589,452;
  65,118,900,848,304,839,997,397,691;
  871,549,115,624,58,735,37,138,231;
  717,1007,427,427,16,894,330,915,957;
  944,810,801,1004,848,228,735,413,820;
  574,49,509,936,704,560,127,737,484;
  467,796,161,1008,944,993,819,150,115;
  962,55,859,209,726,902,110,803,308;
  573,671,828,701,525,816,283,753,257]

theorem targetRankCheck : targetRankInv * (targetRadial.map (Int.castRingHom (ZMod 1009))).submatrix targetRankRows targetRankCols = 1 := by
  decide +kernel

def cotangentMod : Matrix (Fin 27) (Fin 25) (ZMod 1009) :=
  !![714,44,146,517,560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  757,190,228,847,227,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,438,321,937,123,737,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,346,742,411,33,262,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,581,617,239,537,317,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,7,438,456,782,676,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,854,706,74,720,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,340,893,235,148,439,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,124,549,479,771;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,711,148,783,993,520;
  828,0,0,0,0,942,0,0,0,0,393,0,0,0,0,69,0,0,0,0,500,0,0,0,0;
  0,828,0,0,0,0,942,0,0,0,0,393,0,0,0,0,69,0,0,0,0,500,0,0,0;
  0,0,828,0,0,0,0,942,0,0,0,0,393,0,0,0,0,69,0,0,0,0,500,0,0;
  0,0,0,828,0,0,0,0,942,0,0,0,0,393,0,0,0,0,69,0,0,0,0,500,0;
  0,0,0,0,828,0,0,0,0,942,0,0,0,0,393,0,0,0,0,69,0,0,0,0,500;
  489,468,345,759,253,413,940,279,412,810,441,713,144,115,711,762,525,290,638,549,249,684,349,566,525;
  261,564,705,85,882,369,693,614,990,64,223,911,382,869,684,351,167,461,671,873,71,281,99,978,901;
  352,457,471,521,367,510,622,906,623,526,270,448,539,864,872,252,889,234,201,343,523,808,846,261,852;
  135,281,209,771,248,144,367,492,217,130,373,313,854,471,603,819,763,528,36,361,943,42,279,363,529;
  287,212,882,818,172,942,397,557,361,779,955,832,720,50,161,554,919,349,795,441,724,243,773,376,121;
  625,873,224,171,266,842,88,686,839,184,16,342,327,119,73,658,191,457,984,858,645,796,885,572,105;
  577,615,683,985,33,12,67,962,337,924,595,211,108,986,410,131,311,580,736,1006,819,789,576,550,505;
  101,490,836,829,417,810,603,201,5,577,307,890,633,332,778,266,781,933,475,329,292,38,349,89,786;
  18,38,792,29,744,579,886,251,92,725,338,153,746,993,181,327,354,262,695,399,849,447,23,527,786;
  644,0,0,0,0,199,0,0,0,0,97,0,0,0,0,264,0,0,0,0,778,0,0,0,0;
  0,272,0,0,0,0,436,0,0,0,0,278,0,0,0,0,883,0,0,0,0,180,0,0,0;
  0,0,272,0,0,0,0,436,0,0,0,0,278,0,0,0,0,883,0,0,0,0,180,0,0]

def cotangentInt : Matrix (Fin 27) (Fin 25) ℤ :=
  ![fun j => if j.val / 5 = 0 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceX ⟨j.val / 5, by omega⟩ 6 * targetF ⟨j.val % 5, by omega⟩ 12) else 0,
    fun j => if j.val / 5 = 0 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) + (sourceX ⟨j.val / 5, by omega⟩ 6 * targetF ⟨j.val % 5, by omega⟩ 13) else 0,
    fun j => if j.val / 5 = 1 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceX ⟨j.val / 5, by omega⟩ 6 * targetF ⟨j.val % 5, by omega⟩ 12) else 0,
    fun j => if j.val / 5 = 1 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) + (sourceX ⟨j.val / 5, by omega⟩ 6 * targetF ⟨j.val % 5, by omega⟩ 13) else 0,
    fun j => if j.val / 5 = 2 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceX ⟨j.val / 5, by omega⟩ 6 * targetF ⟨j.val % 5, by omega⟩ 12) else 0,
    fun j => if j.val / 5 = 2 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) + (sourceX ⟨j.val / 5, by omega⟩ 6 * targetF ⟨j.val % 5, by omega⟩ 13) else 0,
    fun j => if j.val / 5 = 3 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceX ⟨j.val / 5, by omega⟩ 6 * targetF ⟨j.val % 5, by omega⟩ 12) else 0,
    fun j => if j.val / 5 = 3 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) + (sourceX ⟨j.val / 5, by omega⟩ 6 * targetF ⟨j.val % 5, by omega⟩ 13) else 0,
    fun j => if j.val / 5 = 4 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceX ⟨j.val / 5, by omega⟩ 6 * targetF ⟨j.val % 5, by omega⟩ 12) else 0,
    fun j => if j.val / 5 = 4 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) + (sourceX ⟨j.val / 5, by omega⟩ 6 * targetF ⟨j.val % 5, by omega⟩ 13) else 0,
    fun j => if j.val % 5 = 0 then sourceX ⟨j.val / 5, by omega⟩ 6 * (1) else 0,
    fun j => if j.val % 5 = 1 then sourceX ⟨j.val / 5, by omega⟩ 6 * (1) else 0,
    fun j => if j.val % 5 = 2 then sourceX ⟨j.val / 5, by omega⟩ 6 * (1) else 0,
    fun j => if j.val % 5 = 3 then sourceX ⟨j.val / 5, by omega⟩ 6 * (1) else 0,
    fun j => if j.val % 5 = 4 then sourceX ⟨j.val / 5, by omega⟩ 6 * (1) else 0,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 0 * (1) * targetF ⟨j.val % 5, by omega⟩ 0,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 0 * (1) * targetF ⟨j.val % 5, by omega⟩ 1,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 1 * (1) * targetF ⟨j.val % 5, by omega⟩ 2,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 1 * (1) * targetF ⟨j.val % 5, by omega⟩ 3,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 2 * (1) * targetF ⟨j.val % 5, by omega⟩ 4,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 2 * (1) * targetF ⟨j.val % 5, by omega⟩ 5,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 3 * (1) * targetF ⟨j.val % 5, by omega⟩ 6,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 3 * (1) * targetF ⟨j.val % 5, by omega⟩ 7,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 4 * (1) * targetF ⟨j.val % 5, by omega⟩ 8,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 4 * (1) * targetF ⟨j.val % 5, by omega⟩ 9,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 5 * (1) * targetF ⟨j.val % 5, by omega⟩ 10,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 5 * (1) * targetF ⟨j.val % 5, by omega⟩ 11]

theorem cotangentReadback : cotangentInt.map (Int.castRingHom (ZMod 1009)) = cotangentMod := by
  decide +kernel

def cotangentRows : Fin 25 → Fin 27 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]

def cotangentCols : Fin 25 → Fin 25 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]

def cotangentInv : Matrix (Fin 25) (Fin 25) (ZMod 1009) :=
  !![796,806,931,860,166,959,168,207,375,157,649,311,173,1006,148,282,590,886,395,707,801,790,70,460,282;
  804,948,773,237,315,164,966,274,992,765,297,543,336,289,408,115,824,720,600,90,463,977,60,15,21;
  857,833,985,837,147,587,519,217,144,581,996,748,534,707,395,805,302,67,127,202,321,133,341,510,807;
  182,604,850,847,978,36,327,959,25,890,61,771,552,409,644,886,778,788,500,99,55,62,769,877,812;
  71,678,835,409,62,279,788,378,686,399,244,472,124,430,988,45,595,876,50,924,543,770,136,994,340;
  335,685,593,723,78,150,401,39,615,701,896,244,592,578,736,892,858,588,456,498,35,829,79,238,147;
  952,410,30,820,469,284,130,28,390,124,214,173,178,604,166,115,317,76,562,486,961,827,585,162,42;
  13,700,503,964,662,500,938,774,351,520,177,690,376,304,84,691,918,177,567,376,320,697,426,348,628;
  976,772,174,120,581,888,766,69,727,934,117,511,526,259,872,490,890,574,964,908,555,585,419,704,77;
  758,74,27,514,1004,104,415,52,6,447,21,371,723,163,989,420,168,218,296,774,600,2,464,541,945;
  84,873,310,774,604,452,380,124,627,577,97,760,531,992,361,832,733,320,999,227,469,296,115,206,82;
  733,817,563,185,90,655,832,729,878,777,80,479,821,487,58,841,195,75,787,498,909,393,444,229,754;
  60,961,224,606,697,539,124,799,720,924,949,766,739,129,802,743,922,311,741,576,453,546,548,46,168;
  557,36,543,295,241,497,891,570,923,236,80,300,192,974,597,139,237,428,644,305,259,583,232,542,449;
  935,630,217,349,897,834,286,755,437,166,216,33,245,971,54,295,879,291,335,974,716,228,0,296,872;
  179,730,628,348,495,118,339,963,897,963,1005,610,914,600,665,148,553,381,165,920,95,220,640,969,640;
  571,247,248,716,325,1004,91,986,0,74,109,226,41,949,929,535,232,503,939,556,151,639,707,629,222;
  524,782,546,876,161,925,721,14,975,140,608,339,696,418,371,199,304,451,577,109,552,19,286,227,18;
  658,64,788,659,751,443,688,174,537,286,54,633,428,347,538,214,754,4,995,212,107,11,937,380,657;
  250,795,198,56,425,389,718,823,795,486,449,645,64,59,456,94,55,257,69,987,299,966,22,467,858;
  319,85,853,109,930,926,544,881,885,646,132,390,220,15,709,754,786,384,617,546,708,689,842,825,80;
  248,73,356,573,814,112,530,865,141,613,813,365,221,590,652,759,438,203,739,465,114,806,824,731,853;
  136,868,334,63,260,828,609,525,218,945,737,681,487,856,518,160,285,718,368,695,865,745,346,638,942;
  558,737,415,910,831,213,463,179,441,517,480,874,920,455,200,516,496,562,375,54,219,305,150,678,569;
  270,944,332,956,370,221,467,244,587,927,711,35,796,510,518,643,950,740,241,721,690,584,403,559,913]

theorem cotangentCheck : cotangentInv * (cotangentMod).submatrix cotangentRows cotangentCols = 1 := by
  decide +kernel

def rowMap0 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨0+v.val, by omega⟩ : ZMod 1009)

def rowMap0CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap0CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap0CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![382,478;
  370,299]

theorem rowMap0CertCheck : rowMap0CertInv * (rowMap0).submatrix rowMap0CertRows rowMap0CertCols = 1 := by
  decide +kernel

def rowMap1 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨2+v.val, by omega⟩ : ZMod 1009)

def rowMap1CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap1CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap1CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![389,323;
  204,832]

theorem rowMap1CertCheck : rowMap1CertInv * (rowMap1).submatrix rowMap1CertRows rowMap1CertCols = 1 := by
  decide +kernel

def rowMap2 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨4+v.val, by omega⟩ : ZMod 1009)

def rowMap2CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap2CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap2CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![136,625;
  212,722]

theorem rowMap2CertCheck : rowMap2CertInv * (rowMap2).submatrix rowMap2CertRows rowMap2CertCols = 1 := by
  decide +kernel

def rowMap3 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨6+v.val, by omega⟩ : ZMod 1009)

def rowMap3CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap3CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap3CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![982,473;
  3,135]

theorem rowMap3CertCheck : rowMap3CertInv * (rowMap3).submatrix rowMap3CertRows rowMap3CertCols = 1 := by
  decide +kernel

def rowMap4 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨8+v.val, by omega⟩ : ZMod 1009)

def rowMap4CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap4CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap4CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![0,714;
  86,331]

theorem rowMap4CertCheck : rowMap4CertInv * (rowMap4).submatrix rowMap4CertRows rowMap4CertCols = 1 := by
  decide +kernel

def rowMap5 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨10+v.val, by omega⟩ : ZMod 1009)

def rowMap5CertRows : Fin 2 → Fin 5 := ![1,2]

def rowMap5CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap5CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  !![86,0;
  0,86]

theorem rowMap5CertCheck : rowMap5CertInv * (rowMap5).submatrix rowMap5CertRows rowMap5CertCols = 1 := by
  decide +kernel

end RectH3.Generated.Poles_Exception
