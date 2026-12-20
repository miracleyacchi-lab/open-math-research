import FiveCorePackedSquare
import FiveCorePolesModularRank
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.FiveCore_sameBp
open Matrix

def sourceXData : Array ℤ :=
  #[848,1,2,868,898,185,741,889,88,970,163,942,84,1000,270,701,393,201,288,506,263,69,308,291,314,345,500,78,405,422,615,352,5,310,802,304,262,976,836,903,848,472]

def sourceX : Matrix (Fin 7) (Fin 6) ℤ :=
  fun i j => sourceXData.getD (i.val * 6 + j.val) 0

def sourceYData : Array ℤ :=
  #[828,677,740,511,746,932,107,961,494,230,91,926,262,969]

def sourceY : Matrix (Fin 7) (Fin 2) ℤ :=
  fun i j => sourceYData.getD (i.val * 2 + j.val) 0

def sourceRadial : Matrix (Fin 7) (Fin 12) ℤ :=
  fun i j => sourceX i ⟨j.val / 2, by omega⟩ * sourceY i ⟨j.val % 2, by omega⟩

def sourceFData : Array ℤ :=
  #[-5207353083984084967661757564065316538620,2796526898618639407292082884142648329560,1066191532421253971287974953128410222400,-2867561433445504819119943744408530307400,620934664769176767205862490506110570540,3156819930810827738934781607126105576980,4383370076033195245490931868193085629560,-1878293466028943799156052477581489644480,0,0,0,0,-174109260071437495157595881337620832280,-500064034770956713571587730345025724560,-3229883440833004825790407127021908153280,1444242007541690395058975869245630586160,3983497747682089832365450754306973582200,-1789846498953445152826696763892517138360,2509310846821246284711156201918737664240,0,-1878293466028943799156052477581489644480,0,0,0,-4992886018045470924062024697932978797784,3620016346063207313714019732968764670768,-955012021057773631288512559675671810496,-1426453244019646879907382295824172952144,2699464274311229762714106363130555657272,1388515233736063052288756285129182218696,3568639038990109209211189205137371093552,0,0,-1878293466028943799156052477581489644480,0,0,1776951667056537320135777941166533522760,646716765956910636084125068140157841200,3245436397735007131827746361675637086080,-1455330737842693263510277599912624719120,-1987791014546894226219948021580854753640,1686771571927574424694165613646758505960,-1853239352880094808135499448583784676560,0,0,0,-1878293466028943799156052477581489644480,0,1098065732772435942215799584330731133928,1070395008858006940507791795645082587184,2035641905828795660502571958308361457472,-517997830032083013602638137906896000272,-1998850646449999538820450090790228098824,1602087814780612928113654552638400064328,-1600738065910453847312242864898932904784,0,0,0,0,-1878293466028943799156052477581489644480]

def sourceF : Matrix (Fin 5) (Fin 12) ℤ :=
  fun i j => sourceFData.getD (i.val * 12 + j.val) 0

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

def sourceRankInvData : Array ℕ :=
  #[218,202,948,983,986,588,21,34,5,305,340,159,222,817,278,698,197,832,486,735,708,621,164,957,286,176,866,83,662,55,508,73,777,794,575,263,326,495,555,875,132,796,745,2,70,89,470,910,696]

def sourceRankInv : Matrix (Fin 7) (Fin 7) (ZMod 1009) :=
  fun i j => (sourceRankInvData.getD (i.val * 7 + j.val) 0 : ZMod 1009)

theorem sourceRankCheck : sourceRankInv * (sourceRadial.map (Int.castRingHom (ZMod 1009))).submatrix sourceRankRows sourceRankCols = 1 := by
  decide +kernel

def targetXData : Array ℤ :=
  #[848,1,2,868,898,185,741,889,88,970,163,942,84,1000,270,701,393,201,288,506,263,69,308,291,314,345,500,78,405,422,615,352,5,310,802,304,262,976,836,903,848,472]

def targetX : Matrix (Fin 7) (Fin 6) ℤ :=
  fun i j => targetXData.getD (i.val * 6 + j.val) 0

def targetYData : Array ℤ :=
  #[828,677,740,511,746,932,107,961,494,230,91,926,262,969]

def targetY : Matrix (Fin 7) (Fin 2) ℤ :=
  fun i j => targetYData.getD (i.val * 2 + j.val) 0

def targetRadial : Matrix (Fin 7) (Fin 12) ℤ :=
  fun i j => targetX i ⟨j.val / 2, by omega⟩ * targetY i ⟨j.val % 2, by omega⟩

def targetFData : Array ℤ :=
  #[-5207353083984084967661757564065316538620,2796526898618639407292082884142648329560,1066191532421253971287974953128410222400,-2867561433445504819119943744408530307400,620934664769176767205862490506110570540,3156819930810827738934781607126105576980,4383370076033195245490931868193085629560,-1878293466028943799156052477581489644480,0,0,0,0,-174109260071437495157595881337620832280,-500064034770956713571587730345025724560,-3229883440833004825790407127021908153280,1444242007541690395058975869245630586160,3983497747682089832365450754306973582200,-1789846498953445152826696763892517138360,2509310846821246284711156201918737664240,0,-1878293466028943799156052477581489644480,0,0,0,-4992886018045470924062024697932978797784,3620016346063207313714019732968764670768,-955012021057773631288512559675671810496,-1426453244019646879907382295824172952144,2699464274311229762714106363130555657272,1388515233736063052288756285129182218696,3568639038990109209211189205137371093552,0,0,-1878293466028943799156052477581489644480,0,0,1776951667056537320135777941166533522760,646716765956910636084125068140157841200,3245436397735007131827746361675637086080,-1455330737842693263510277599912624719120,-1987791014546894226219948021580854753640,1686771571927574424694165613646758505960,-1853239352880094808135499448583784676560,0,0,0,-1878293466028943799156052477581489644480,0,1098065732772435942215799584330731133928,1070395008858006940507791795645082587184,2035641905828795660502571958308361457472,-517997830032083013602638137906896000272,-1998850646449999538820450090790228098824,1602087814780612928113654552638400064328,-1600738065910453847312242864898932904784,0,0,0,0,-1878293466028943799156052477581489644480]

def targetF : Matrix (Fin 5) (Fin 12) ℤ :=
  fun i j => targetFData.getD (i.val * 12 + j.val) 0

def targetPivot : Fin 7 → Fin 12 := ![0,1,2,3,4,5,6]

def targetFree : Fin 5 → Fin 12 := ![7,8,9,10,11]

def targetDet : ℤ := -1878293466028943799156052477581489644480

theorem targetAnnihilate : targetRadial * targetF.transpose = 0 := by
  decide +kernel

theorem targetFreeCheck : targetF.submatrix id targetFree = targetDet • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  decide +kernel

theorem targetDetCheck : (targetDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def targetRankRows : Fin 7 → Fin 7 := ![0,1,2,3,4,5,6]

def targetRankCols : Fin 7 → Fin 12 := ![0,1,2,3,4,5,6]

def targetRankInvData : Array ℕ :=
  #[218,202,948,983,986,588,21,34,5,305,340,159,222,817,278,698,197,832,486,735,708,621,164,957,286,176,866,83,662,55,508,73,777,794,575,263,326,495,555,875,132,796,745,2,70,89,470,910,696]

def targetRankInv : Matrix (Fin 7) (Fin 7) (ZMod 1009) :=
  fun i j => (targetRankInvData.getD (i.val * 7 + j.val) 0 : ZMod 1009)

theorem targetRankCheck : targetRankInv * (targetRadial.map (Int.castRingHom (ZMod 1009))).submatrix targetRankRows targetRankCols = 1 := by
  decide +kernel

def cotangentModData : Array ℕ :=
  #[548,483,766,128,513,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1002,305,561,1000,161,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,895,979,882,222,637,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,560,466,22,184,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,570,937,534,567,882,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,687,508,941,540,840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,525,18,271,814,664,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,855,923,499,259,303,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,308,916,136,765,521,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,909,384,480,682,355,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,514,259,312,885,946,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,211,442,26,326,247,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,152,218,864,792,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,701,592,318,816,748,717,769,401,55,460,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,960,741,794,111,658,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,570,656,850,131,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,334,215,826,895,554,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,548,955,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,548,955,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,785,214,8,890,575,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,619,323,439,684,552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,568,347,886,952,124,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,373,392,436,834,461,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,558,928,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,558,928,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,675,370,933,499,676,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,874,594,4,38,402,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,667,126,265,188,979,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,206,357,325,219,582,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,328,261,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,328,261,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,365,548,85,765,92,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,119,846,972,497,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,873,185,727,80,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1003,553,543,636,308,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,607,831,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,607,831,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,199,884,389,471,85,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,813,663,236,3,736,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,158,244,867,816,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,818,951,824,545,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,907,937,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,907,937,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,491,953,547,131,406,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,396,599,79,484,673,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,645,258,201,343,537,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,675,310,839,258,658,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,884,491,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,884,491,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,670,990,611,295,871,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,551,713,348,203,928,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,629,75,586,737,387,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,496,826,198,388,575,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,383,188,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,383,188,821,0,0,0,0,870,0,0,0,0,614,0,0,0,0,867,0,0,0,0,614,0,0,0,0,421,0,0,0,0,566,0,0,0,0,0,821,0,0,0,0,870,0,0,0,0,614,0,0,0,0,867,0,0,0,0,614,0,0,0,0,421,0,0,0,0,566,0,0,0,0,0,821,0,0,0,0,870,0,0,0,0,614,0,0,0,0,867,0,0,0,0,614,0,0,0,0,421,0,0,0,0,566,0,0,0,0,0,821,0,0,0,0,870,0,0,0,0,614,0,0,0,0,867,0,0,0,0,614,0,0,0,0,421,0,0,0,0,566,0,0,0,0,0,821,0,0,0,0,870,0,0,0,0,614,0,0,0,0,867,0,0,0,0,614,0,0,0,0,421,0,0,0,0,566,827,700,236,591,475,233,889,219,14,351,598,727,666,941,169,929,851,137,792,109,95,566,531,573,312,881,958,421,460,578,923,486,677,246,546,717,492,150,266,427,396,867,695,358,734,527,978,372,135,615,925,183,831,505,731,352,98,842,94,204,471,91,926,808,766,616,676,969,669,357,313,987,766,875,215,811,707,792,362,383,818,310,764,604,823,567,131,759,431,325,18,853,937,334,699,727,426,119,485,148,424,25,322,244,994,684,30,538,167,512,125,687,414,91,424,727,678,858,949,674,330,280,649,886,70,539,121,421,909,787,973,795,131,894,451,140,608,948,223,152,794,15,25,181,715,914,429,715,737,269,237,969,606,190,784,433,838,724,560,930,327,775,619,607,954,234,101,841,277,442,819,858,421,465,538,450,777,977,187,719,762,226,901,505,787,818,955,758,174,437,924,425,163,88,279,43,794,701,917,488,3,994,659,721,738,515,452,793,1,565,787,964,578,939,588,456,856,149,771,183,796,25,800,151,346,769,824,134,497,63,362,237,521,705,132,536,245,777,269,162,649,227,201,241,599,425,0,0,0,0,436,0,0,0,0,885,0,0,0,0,514,0,0,0,0,116,0,0,0,0,601,0,0,0,0,771,0,0,0,0,0,721,0,0,0,0,144,0,0,0,0,761,0,0,0,0,291,0,0,0,0,59,0,0,0,0,650,0,0,0,0,895,0,0,0,0,0,721,0,0,0,0,144,0,0,0,0,761,0,0,0,0,291,0,0,0,0,59,0,0,0,0,650,0,0,0,0,895,0,0,129,0,0,0,0,69,0,0,0,0,667,0,0,0,0,158,0,0,0,0,196,0,0,0,0,1002,0,0,0,0,291,0,0,0,0,0,129,0,0,0,0,69,0,0,0,0,667,0,0,0,0,158,0,0,0,0,196,0,0,0,0,1002,0,0,0,0,291,0,0,0,0,0,129,0,0,0,0,69,0,0,0,0,667,0,0,0,0,158,0,0,0,0,196,0,0,0,0,1002,0,0,0,0,291,0,0,0,0,0,129,0,0,0,0,69,0,0,0,0,667,0,0,0,0,158,0,0,0,0,196,0,0,0,0,1002,0,0,0,0,291,0,0,0,0,0,129,0,0,0,0,69,0,0,0,0,667,0,0,0,0,158,0,0,0,0,196,0,0,0,0,1002,0,0,0,0,291,887,314,890,1006,141,15,408,668,356,421,482,397,7,475,882,828,929,146,682,234,898,815,909,998,517,527,612,1002,534,127,922,257,767,155,787,780,607,788,644,131,268,281,664,599,935,607,83,13,615,111,264,578,127,575,153,842,544,535,7,144,402,926,996,394,898,60,590,992,360,631,864,584,580,897,255,875,825,536,989,514,251,179,5,173,498,236,309,65,231,420,903,246,424,948,256,357,942,590,234,242,382,389,490,810,372,647,763,28,245,443,584,893,5,296,980,397,398,209,63,604,116,129,699,819,789,974,857,772,701,971,432,550,446,371,642,564,662,302,120,670,754,886,804,332,191,323,963,596,723,498,407,42,70,305,993,513,105,175,258,969,765,369,615,13,436,219,806,1007,712,750,676,516,860,576,380,346,288,666,81,360,638,846,569,301,553,251,763,314,120,197,123,394,785,300,997,980,145,20,766,938,973,180,164,429,225,345,293,110,177,114,206,369,709,574,627,64,722,906,2,185,375,226,169,800,343,466,149,732,456,811,671,286,71,557,568,631,87,766,808,74,856,828,262,279,78,551,0,0,0,0,132,0,0,0,0,332,0,0,0,0,835,0,0,0,0,438,0,0,0,0,860,0,0,0,0,252,0,0,0,0,0,949,0,0,0,0,923,0,0,0,0,664,0,0,0,0,671,0,0,0,0,101,0,0,0,0,272,0,0,0,0,2,0,0,0,0,0,949,0,0,0,0,923,0,0,0,0,664,0,0,0,0,671,0,0,0,0,101,0,0,0,0,272,0,0,0,0,2,0,0]

def cotangentMod : Matrix (Fin 86) (Fin 35) (ZMod 1009) :=
  fun i j => (cotangentModData.getD (i.val * 35 + j.val) 0 : ZMod 1009)

def cotangentInt : Matrix (Fin 86) (Fin 35) ℤ :=
  ![fun j => if j.val / 5 = 0 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 0 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 1 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 1 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 2 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 2 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 3 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 3 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 4 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 4 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 5 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 5 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 6 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 10) else 0,
    fun j => if j.val / 5 = 6 then (sourceX ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 1) + (sourceX ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) + (sourceX ⟨j.val / 5, by omega⟩ 2 * targetF ⟨j.val % 5, by omega⟩ 5) + (sourceX ⟨j.val / 5, by omega⟩ 3 * targetF ⟨j.val % 5, by omega⟩ 7) + (sourceX ⟨j.val / 5, by omega⟩ 4 * targetF ⟨j.val % 5, by omega⟩ 9) + (sourceX ⟨j.val / 5, by omega⟩ 5 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 0 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 1) else 0,
    fun j => if j.val / 5 = 0 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) else 0,
    fun j => if j.val / 5 = 0 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 5) else 0,
    fun j => if j.val / 5 = 0 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 7) else 0,
    fun j => if j.val / 5 = 0 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 9) else 0,
    fun j => if j.val / 5 = 0 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 1 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 1) else 0,
    fun j => if j.val / 5 = 1 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) else 0,
    fun j => if j.val / 5 = 1 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 5) else 0,
    fun j => if j.val / 5 = 1 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 7) else 0,
    fun j => if j.val / 5 = 1 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 9) else 0,
    fun j => if j.val / 5 = 1 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 2 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 1) else 0,
    fun j => if j.val / 5 = 2 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) else 0,
    fun j => if j.val / 5 = 2 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 5) else 0,
    fun j => if j.val / 5 = 2 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 7) else 0,
    fun j => if j.val / 5 = 2 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 9) else 0,
    fun j => if j.val / 5 = 2 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 3 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 1) else 0,
    fun j => if j.val / 5 = 3 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) else 0,
    fun j => if j.val / 5 = 3 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 5) else 0,
    fun j => if j.val / 5 = 3 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 7) else 0,
    fun j => if j.val / 5 = 3 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 9) else 0,
    fun j => if j.val / 5 = 3 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 4 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 1) else 0,
    fun j => if j.val / 5 = 4 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) else 0,
    fun j => if j.val / 5 = 4 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 5) else 0,
    fun j => if j.val / 5 = 4 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 7) else 0,
    fun j => if j.val / 5 = 4 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 9) else 0,
    fun j => if j.val / 5 = 4 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 5 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 1) else 0,
    fun j => if j.val / 5 = 5 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) else 0,
    fun j => if j.val / 5 = 5 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 5) else 0,
    fun j => if j.val / 5 = 5 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 7) else 0,
    fun j => if j.val / 5 = 5 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 9) else 0,
    fun j => if j.val / 5 = 5 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
    fun j => if j.val / 5 = 6 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 0) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 1) else 0,
    fun j => if j.val / 5 = 6 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 2) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 3) else 0,
    fun j => if j.val / 5 = 6 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 4) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 5) else 0,
    fun j => if j.val / 5 = 6 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 6) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 7) else 0,
    fun j => if j.val / 5 = 6 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 8) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 9) else 0,
    fun j => if j.val / 5 = 6 then (sourceY ⟨j.val / 5, by omega⟩ 0 * targetF ⟨j.val % 5, by omega⟩ 10) + (sourceY ⟨j.val / 5, by omega⟩ 1 * targetF ⟨j.val % 5, by omega⟩ 11) else 0,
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
    fun j => sourceX ⟨j.val / 5, by omega⟩ 4 * (sourceY ⟨j.val / 5, by omega⟩ 0) * targetF ⟨j.val % 5, by omega⟩ 9,
    fun j => if j.val % 5 = 0 then sourceX ⟨j.val / 5, by omega⟩ 5 * (sourceY ⟨j.val / 5, by omega⟩ 1) else 0,
    fun j => if j.val % 5 = 1 then sourceX ⟨j.val / 5, by omega⟩ 5 * (sourceY ⟨j.val / 5, by omega⟩ 1) else 0,
    fun j => if j.val % 5 = 2 then sourceX ⟨j.val / 5, by omega⟩ 5 * (sourceY ⟨j.val / 5, by omega⟩ 1) else 0,
    fun j => if j.val % 5 = 3 then sourceX ⟨j.val / 5, by omega⟩ 5 * (sourceY ⟨j.val / 5, by omega⟩ 1) else 0,
    fun j => if j.val % 5 = 4 then sourceX ⟨j.val / 5, by omega⟩ 5 * (sourceY ⟨j.val / 5, by omega⟩ 1) else 0,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 0 * (sourceY ⟨j.val / 5, by omega⟩ 1) * targetF ⟨j.val % 5, by omega⟩ 0,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 0 * (sourceY ⟨j.val / 5, by omega⟩ 1) * targetF ⟨j.val % 5, by omega⟩ 1,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 1 * (sourceY ⟨j.val / 5, by omega⟩ 1) * targetF ⟨j.val % 5, by omega⟩ 2,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 1 * (sourceY ⟨j.val / 5, by omega⟩ 1) * targetF ⟨j.val % 5, by omega⟩ 3,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 2 * (sourceY ⟨j.val / 5, by omega⟩ 1) * targetF ⟨j.val % 5, by omega⟩ 4,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 2 * (sourceY ⟨j.val / 5, by omega⟩ 1) * targetF ⟨j.val % 5, by omega⟩ 5,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 3 * (sourceY ⟨j.val / 5, by omega⟩ 1) * targetF ⟨j.val % 5, by omega⟩ 6,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 3 * (sourceY ⟨j.val / 5, by omega⟩ 1) * targetF ⟨j.val % 5, by omega⟩ 7,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 4 * (sourceY ⟨j.val / 5, by omega⟩ 1) * targetF ⟨j.val % 5, by omega⟩ 8,
    fun j => sourceX ⟨j.val / 5, by omega⟩ 4 * (sourceY ⟨j.val / 5, by omega⟩ 1) * targetF ⟨j.val % 5, by omega⟩ 9]

def cotangentRows : Fin 35 → Fin 86 := ![0,2,4,6,8,10,12,14,15,16,17,20,21,22,23,26,27,28,29,32,33,34,35,38,39,40,41,44,45,46,47,50,51,52,53]

def cotangentCols : Fin 35 → Fin 35 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]

def cotangentInvData : Array ℕ :=
  #[774,0,0,0,0,0,0,963,596,434,970,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,574,0,0,0,0,0,0,500,930,212,424,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,414,0,0,0,0,0,0,822,944,231,267,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,808,0,0,0,0,0,0,297,76,962,566,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,364,0,0,0,0,0,0,822,751,107,916,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,363,0,0,0,0,0,0,0,0,0,139,256,468,799,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,74,0,0,0,0,0,0,0,0,0,475,595,425,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,854,0,0,0,0,0,0,0,0,0,15,745,661,835,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,804,0,0,0,0,0,0,0,0,0,997,982,843,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,452,566,314,316,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,553,0,0,0,0,0,0,0,0,0,0,0,0,948,169,691,393,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,427,0,0,0,0,0,0,0,0,0,0,0,0,983,76,200,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,252,0,0,0,0,0,0,0,0,0,0,0,0,777,831,832,681,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,736,0,0,0,0,0,0,0,0,0,0,0,0,250,594,330,746,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,444,0,0,0,0,0,0,0,0,0,0,0,0,978,879,261,862,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,854,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,601,962,328,169,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,474,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,179,49,439,671,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,987,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,949,939,505,761,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,148,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,766,952,569,620,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,694,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,786,850,252,288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,88,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,621,116,813,226,0,0,0,0,0,0,0,0,0,0,0,0,622,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,201,374,23,497,0,0,0,0,0,0,0,0,0,0,0,0,300,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,854,348,123,396,0,0,0,0,0,0,0,0,0,0,0,0,161,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,901,902,334,766,0,0,0,0,0,0,0,0,0,0,0,0,426,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,565,537,192,745,0,0,0,0,0,0,0,0,0,0,0,0,0,103,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,225,22,999,490,0,0,0,0,0,0,0,0,0,719,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,995,251,452,329,0,0,0,0,0,0,0,0,0,991,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,156,800,657,561,0,0,0,0,0,0,0,0,0,419,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,818,472,863,397,0,0,0,0,0,0,0,0,0,480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,236,945,561,60,0,0,0,0,0,0,0,0,0,0,977,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,594,687,212,332,0,0,0,0,0,0,122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,535,302,432,0,0,0,0,0,0,193,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,716,207,208,283,0,0,0,0,0,0,801,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,327,603,987,656,0,0,0,0,0,0,479,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,198,298,604,413]

def cotangentInv : Matrix (Fin 35) (Fin 35) (ZMod 1009) :=
  fun i j => (cotangentInvData.getD (i.val * 35 + j.val) 0 : ZMod 1009)

def rowMap0 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨0+v.val, by omega⟩ : ZMod 1009)

def rowMap0CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap0CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap0CertInvData : Array ℕ :=
  #[466,859,871,287]

def rowMap0CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  fun i j => (rowMap0CertInvData.getD (i.val * 2 + j.val) 0 : ZMod 1009)

theorem rowMap0CertCheck : rowMap0CertInv * (rowMap0).submatrix rowMap0CertRows rowMap0CertCols = 1 := by
  decide +kernel

def rowMap1 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨2+v.val, by omega⟩ : ZMod 1009)

def rowMap1CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap1CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap1CertInvData : Array ℕ :=
  #[930,994,682,622]

def rowMap1CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  fun i j => (rowMap1CertInvData.getD (i.val * 2 + j.val) 0 : ZMod 1009)

theorem rowMap1CertCheck : rowMap1CertInv * (rowMap1).submatrix rowMap1CertRows rowMap1CertCols = 1 := by
  decide +kernel

def rowMap2 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨4+v.val, by omega⟩ : ZMod 1009)

def rowMap2CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap2CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap2CertInvData : Array ℕ :=
  #[906,383,450,396]

def rowMap2CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  fun i j => (rowMap2CertInvData.getD (i.val * 2 + j.val) 0 : ZMod 1009)

theorem rowMap2CertCheck : rowMap2CertInv * (rowMap2).submatrix rowMap2CertRows rowMap2CertCols = 1 := by
  decide +kernel

def rowMap3 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨6+v.val, by omega⟩ : ZMod 1009)

def rowMap3CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap3CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap3CertInvData : Array ℕ :=
  #[0,980,193,595]

def rowMap3CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  fun i j => (rowMap3CertInvData.getD (i.val * 2 + j.val) 0 : ZMod 1009)

theorem rowMap3CertCheck : rowMap3CertInv * (rowMap3).submatrix rowMap3CertRows rowMap3CertCols = 1 := by
  decide +kernel

def rowMap4 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨8+v.val, by omega⟩ : ZMod 1009)

def rowMap4CertRows : Fin 2 → Fin 5 := ![1,2]

def rowMap4CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap4CertInvData : Array ℕ :=
  #[193,0,0,193]

def rowMap4CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  fun i j => (rowMap4CertInvData.getD (i.val * 2 + j.val) 0 : ZMod 1009)

theorem rowMap4CertCheck : rowMap4CertInv * (rowMap4).submatrix rowMap4CertRows rowMap4CertCols = 1 := by
  decide +kernel


open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
def exactMinor : Matrix (Fin 35) (Fin 35) (ZMod 1009) :=
  (cotangentInt.map (Int.castRingHom (ZMod 1009))).submatrix cotangentRows id
def sourcePackedArray : Array ℕ := #[174564854240582636572667214787006703862308,316794901618739934887441360420129780715067195341294142816608323225028247457796208648519680,641071754924678873467386434509759094804789770148856090944375668215979912853098165690612561673628840220871621567374268147994287950601912320,705351254661993653874486061197680169360763553742264674420738502360084984467018697630298819044883348113044200519687845182369205403247117491171188737763015247306306929303567343251779223552,808861926365196802060773026529939338320924903681515229426267210805039636717539228154625560314335026342673184230967118102396842650311715208677491874877321235589677052523285012832704899260201405860453679748666780401960037057490883444736,2146481316721176489877020932768979500659022765420103301576754384787795422385130945346318457135042317327087087271815788426067385700377489662653341552265058449968324029852946164109661883679217641606047617349770190523426811415355156056613631331004967357814867639893974076300177604345856,2626397547071183189962362723130559804311209409384693447909748716921001730586443713289041240149798827877651136185832851127207780890988518038559436536812930938309865328698667326732464904087145617432362298156230907381063386538395309817127356255502617991754176341197386784044917113074490555964671498791014480949502467086113564960751616,156529888787989242138834002363118654587597,223905797442771835012630547960694816375744,11229318118769858599339722735473225892410,188516431345109114224213125269228932301134,285960861038682278660771886186080664606371889287346998653432319070792471364643415625039872,274522426577404015519930695235674292212687711235201016294225124613360781129264394259136512,61668081425047612605078929562718983061811737497338506928542613290056710917738826324508672,229266012081482244469307460128280911614847538215293080167291298402597139687700174676688896,491342977708276191725246482941434961390563305036331357481679639785797960070712328926080137358410937259826920200059814194735043923901677568,292189167173264722465377317171816985557015002413135341303506914271424746051113777590432847649523425955852600986042554425333291091484475392,711575111117214447524166624135914679372353741739095000011819693722427343663970284211862979542701683698019923339586937291717274658322513920,423020137577104652146768605659562140591433070977485425431652428086936308447485535588398357716744012937431355406814665298696191474982191104,97729390867492903290704016777749132419921081366443607057046096094578176393559681826569684231087933156577246736949249647044605949493475144949598130913773224610039723260283695062109388800,74359319117270603404648988222946998398386211050197889870554243346603893515680843370167791292802586856081316067428659094238515086757343500926482715162953720352010732126278812052985217024,15934139804289445120401101130395873231105982819591194252642340758400583565967855300619518914067358552323544211061577636361896915366066846172381367043341518260440228633558105251706306560,327181003732430668160950069343807827731000710218047227063199837097816973019524545701933780379091450279986783293816108069801532405974029515410138006888581483959829674329353322931419086848,131964038015814413063003358843940119172128125651645973266778434764223670244714091835504209654269876737944621115196429213984756030506415837592661802917332899175193186931074158100499391500529432006493388171476400005966206019055625699328,1142653315934406197649655132204468835371389199860083535518883809598739527546741554765956839000268805670045944915219543484117174393237766504154918949282749401955102596968207986461367397210045934550525505174745516178918775310968302862336,43470506879382460216295932029350939302151223041948272181794645475338803578097421980509594856212966942437259890517354253223682120639428358859458217520599289144044772892529493938110695391017803576770852723565564587443888366338439118848,846122360601740769989105164944269497898941987161883633253548833272913111567033414539884035850781556642203768950468053877454322849632917471463247189214422582826133658954056204404343931489949087373586129730719634606015505868117392752640,921217140025840988394610437214226736935432829665577102085363198563185728637804651173935281989107962652890392577431277014668927411378347574295939515606508197481962815312556735650889093788526163480962168900734266892748700109858491552880131467894381038464010330231805501919310599159808,1527042205159179662428585864990098911782343351289058761904088632194104412542114829482595923069159394675288632035928653565458330911626671771304713717551652316879664137625407435649019574086376293762395733857290167555187268659835991359733031333283638977622495941010632987820836442341376,1218457153276556441322420207218604396847300716690196844082476454932477719921670135714698719913800537224294446284482241428043866484470531352405371147626144733613538047006588829085561526170228760219132673499028432367380443877092674921400809328813732980616311924625682672528856736333824,1493007089031535058901101677616335301943605525599612833178197665509683344677812570400875162496975141345896860580153703370498690162991681113370188286970313006346496428476453572069006272962938893906875073965175841465261077745380213079726584816578611747451609527781009498218301614981120,2888374069568627596189945452553630920864601824682365901473935976733251492630831793774642792145655451038225976789198707078122821103363222669288732379515887061381517180194676263321184119521537358368354342875056873930601729975869801238489347905255612422579403902507026630766980259712241827862186171858977429752272103883884405909880832,3077395105034251789247849546015829341939637112878049579787063570201155407810755853611792553346378981222445073345932671052430035313907747406670075563325955171548256497008106519486402403625262999074687863619551409102887905859938447875904357289323178060034311818838335826089143010613175721176649596681177356733722874648066652287008768,1283353347107400313812705380991182386891886547013178763034136349893526283544832175698515872750198246940877283335358936086275897342920719841330736585509801810863776957636572669081792883951894352563251705203290054005447546033749277250119822205568833017980859603526797079455351778161411527943106746062841638253047751634669351085277184,1906791148257087962442904220791318189445467395817807412690601947618301924258444698509992307240052674665924171177457572583216227623407567704007337397596287920453374816023625264271714887994450715640133372769704956600778270179131732189746573089541775783923650081086548208750546831411627341829291764330039675900665055286171619010019328]
def carryArray : Array ℕ := #[2238,2031,2599,1133,1768,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1812,1567,1892,606,1366,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1926,1725,1797,468,1355,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1453,1415,2065,754,938,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1860,1617,2034,1000,1556,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1146,935,1186,1478,871,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1045,515,707,1252,702,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1907,1622,2012,2020,1418,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2605,1637,1924,2605,1765,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1106,632,774,1368,831,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1630,1186,1478,1000,2083,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1123,872,1229,794,1330,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2071,1353,1293,860,2272,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1468,1430,950,783,1798,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2015,1626,1489,1002,2144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1227,1301,1534,1751,740,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1364,595,867,1000,543,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2161,1830,2023,2498,1041,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1575,1661,1765,1605,431,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1250,1356,1408,1776,679,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,384,1080,1190,1199,327,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,565,1395,737,991,880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,584,1600,930,1050,698,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1053,2230,1589,1441,1240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,750,1885,1268,1352,1067,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1137,658,762,595,1053,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1458,1490,1145,1118,1697,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1690,1217,1051,1640,2241,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1614,1503,1112,1095,1755,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1129,1069,512,1111,1513,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1094,1503,996,1431,2182,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,715,800,488,607,974,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,863,1125,723,677,1201,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1508,1478,1281,1876,2218,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,888,860,758,1128,1288]
def sourcePacked (i : Fin 35) : ℕ := sourcePackedArray.getD i.val 0
def carry (i j : Fin 35) : ℕ := carryArray.getD (i.val*35+j.val) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sourcePackedReadback (i : Fin 35) :
    pack radix (List.ofFn (fun j => (exactMinor i j).val)) = sourcePacked i := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem packedCarryBound (i j : Fin 35) :
    (if i=j then 1 else 0) + 1009 * carry i j < radix := by
  -- Compare against the literal check by rows, not against a matrix product.
  revert j
  fin_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem packedDot (i : Fin 35) :
    (∑ k : Fin 35, (cotangentInv i k).val * sourcePacked k) =
      radix^i.val + 1009 * pack radix (List.ofFn (carry i)) := by
  fin_cases i <;> decide +kernel

theorem actualCotangentCheck : cotangentInv * exactMinor = 1 :=
  exact_inverse_of_packed_rows (by decide) exactMinor cotangentInv sourcePacked carry
    sourcePackedReadback packedCarryBound packedDot

theorem cotangentCharZero :
    Function.Injective (cotangentInt.map (Int.castRingHom ℂ)).mulVec :=
  injective_int_cotangent_of_mod_rows cotangentInt cotangentRows cotangentInv actualCotangentCheck

#print axioms actualCotangentCheck
#print axioms cotangentCharZero

end RectH3.Generated.FiveCore_sameBp
