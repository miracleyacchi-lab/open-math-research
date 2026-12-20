import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.FiveCore_diffBpBp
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
  #[97,661,36,189,982,769,942,388,1000,163,538,482,46,370,387,450,955,271,700,183,529,276,422,851,911,416,174,639,431,557,101,59,442,724,638,221,210,865,810,160,758,695]

def targetX : Matrix (Fin 7) (Fin 6) ℤ :=
  fun i j => targetXData.getD (i.val * 6 + j.val) 0

def targetYData : Array ℤ :=
  #[508,965,251,296,980,712,543,304,819,833,114,234,756,292]

def targetY : Matrix (Fin 7) (Fin 2) ℤ :=
  fun i j => targetYData.getD (i.val * 2 + j.val) 0

def targetRadial : Matrix (Fin 7) (Fin 12) ℤ :=
  fun i j => targetX i ⟨j.val / 2, by omega⟩ * targetY i ⟨j.val % 2, by omega⟩

def targetFData : Array ℤ :=
  #[366559420077563422518452976197722274880,-387074493198200332110177229527278907840,342968718213659244064171090232042297280,-131640610301404381421564566112611597440,-564065448105311183126868194802358681920,503091809582436581987021004344937676320,63306007052419746444030882243743214720,-144015313806553270543021556482265075520,0,0,0,0,-290350916897580238581537102328474143936,203980021000056592906432109341045131072,-270160059380769125821953171168840468864,220252202426552023463392035991866219840,469301475610809638051807963031536676096,-317444786021728240766712587109497188896,205468761181709098715956212668627208960,0,-144015313806553270543021556482265075520,0,0,0,128500882056308815476768022325209769088,-230378022942427853832070241657160604416,-7854746104877193631007566580099331648,221138875560208247885483630776964632320,-142015267124974321600662808461045822528,217047235896316219982691961140842246688,86900512975660706994231833561043732480,0,0,-144015313806553270543021556482265075520,0,0,386289527973744168428880245560123510080,-352840763164297330504917193401744304320,115324442302808145538357525388041727040,49103809523413862375918698058436402240,-135469755400719964634019091799423688960,143885080179695011380548289150205827360,-24106724863397082218878426605373655040,0,0,0,-144015313806553270543021556482265075520,0,346958443386448810587127032896123758080,-330274194412986859500732798862547126400,104102575909360416219558618891836101440,134835121832638830572505267816461858880,-262386096510752436795127894231402426560,245056178525690723853005874200052315360,-41531679356427020822557322100614780160,0,0,0,0,-144015313806553270543021556482265075520]

def targetF : Matrix (Fin 5) (Fin 12) ℤ :=
  fun i j => targetFData.getD (i.val * 12 + j.val) 0

def targetPivot : Fin 7 → Fin 12 := ![0,1,2,3,4,5,6]

def targetFree : Fin 5 → Fin 12 := ![7,8,9,10,11]

def targetDet : ℤ := -144015313806553270543021556482265075520

theorem targetAnnihilate : targetRadial * targetF.transpose = 0 := by
  decide +kernel

theorem targetFreeCheck : targetF.submatrix id targetFree = targetDet • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  decide +kernel

theorem targetDetCheck : (targetDet : ZMod 1009) ≠ 0 := by
  decide +kernel

def targetRankRows : Fin 7 → Fin 7 := ![0,1,2,3,4,5,6]

def targetRankCols : Fin 7 → Fin 12 := ![0,1,2,3,4,5,6]

def targetRankInvData : Array ℕ :=
  #[658,25,837,499,993,520,268,351,510,508,333,470,815,411,214,385,775,714,498,804,128,292,592,403,377,595,238,939,296,756,117,96,824,804,48,15,933,48,763,537,724,434,437,524,278,429,420,536,125]

def targetRankInv : Matrix (Fin 7) (Fin 7) (ZMod 1009) :=
  fun i j => (targetRankInvData.getD (i.val * 7 + j.val) 0 : ZMod 1009)

theorem targetRankCheck : targetRankInv * (targetRadial.map (Int.castRingHom (ZMod 1009))).submatrix targetRankRows targetRankCols = 1 := by
  decide +kernel

def cotangentModData : Array ℕ :=
  #[313,235,663,290,866,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,343,505,125,286,961,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,316,316,933,435,950,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,958,52,268,872,290,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,309,670,246,703,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,842,957,262,692,899,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,71,499,950,313,102,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,125,905,617,964,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,131,35,646,853,716,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,366,278,264,790,237,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,259,550,94,290,226,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,710,484,780,738,817,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,686,256,362,11,572,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,11,264,504,320,821,0,0,0,0,870,0,0,0,0,614,0,0,0,0,867,0,0,0,0,614,0,0,0,0,421,0,0,0,0,566,0,0,0,0,0,821,0,0,0,0,870,0,0,0,0,614,0,0,0,0,867,0,0,0,0,614,0,0,0,0,421,0,0,0,0,566,0,0,0,0,0,821,0,0,0,0,870,0,0,0,0,614,0,0,0,0,867,0,0,0,0,614,0,0,0,0,421,0,0,0,0,566,0,0,0,0,0,821,0,0,0,0,870,0,0,0,0,614,0,0,0,0,867,0,0,0,0,614,0,0,0,0,421,0,0,0,0,566,0,0,0,0,0,821,0,0,0,0,870,0,0,0,0,614,0,0,0,0,867,0,0,0,0,614,0,0,0,0,421,0,0,0,0,566,791,670,103,22,788,268,750,40,371,355,428,249,94,216,582,891,483,389,808,47,14,1003,484,554,764,13,571,17,82,277,529,494,847,465,328,481,939,636,650,566,177,12,727,321,739,870,230,649,603,879,788,823,335,574,149,830,347,422,958,769,50,106,536,313,642,948,355,234,163,589,652,154,264,151,193,603,96,597,330,81,811,857,316,991,124,704,92,446,64,456,679,83,863,979,543,125,45,942,470,574,635,834,709,975,10,277,530,559,12,492,592,29,794,73,975,408,879,929,473,222,231,238,845,112,556,680,456,203,452,370,782,928,183,318,930,98,315,970,445,83,787,612,490,817,576,512,552,897,361,935,592,386,375,512,482,311,288,468,978,93,638,341,428,170,499,725,892,945,927,246,15,95,785,722,861,480,963,95,40,396,611,97,699,135,832,738,459,83,566,962,582,928,935,553,127,584,314,536,385,280,205,632,976,942,43,213,194,389,270,655,648,124,220,835,110,387,18,748,821,374,649,828,102,433,51,646,734,456,630,228,825,625,523,311,766,508,446,596,611,298,969,92,684,945,342,246,0,0,0,0,231,0,0,0,0,536,0,0,0,0,675,0,0,0,0,117,0,0,0,0,6,0,0,0,0,508,0,0,0,0,0,301,0,0,0,0,354,0,0,0,0,63,0,0,0,0,337,0,0,0,0,103,0,0,0,0,673,0,0,0,0,981,0,0,0,0,0,301,0,0,0,0,354,0,0,0,0,63,0,0,0,0,337,0,0,0,0,103,0,0,0,0,673,0,0,0,0,981,0,0,129,0,0,0,0,69,0,0,0,0,667,0,0,0,0,158,0,0,0,0,196,0,0,0,0,1002,0,0,0,0,291,0,0,0,0,0,129,0,0,0,0,69,0,0,0,0,667,0,0,0,0,158,0,0,0,0,196,0,0,0,0,1002,0,0,0,0,291,0,0,0,0,0,129,0,0,0,0,69,0,0,0,0,667,0,0,0,0,158,0,0,0,0,196,0,0,0,0,1002,0,0,0,0,291,0,0,0,0,0,129,0,0,0,0,69,0,0,0,0,667,0,0,0,0,158,0,0,0,0,196,0,0,0,0,1002,0,0,0,0,291,0,0,0,0,0,129,0,0,0,0,69,0,0,0,0,667,0,0,0,0,158,0,0,0,0,196,0,0,0,0,1002,0,0,0,0,291,375,560,568,425,1005,905,477,873,353,811,156,798,204,984,297,515,500,363,920,573,366,708,401,213,658,853,211,805,25,712,805,664,587,576,543,899,574,637,724,202,609,161,757,523,918,600,263,378,729,641,118,8,821,214,829,942,423,654,973,68,409,746,631,280,368,302,277,49,599,326,304,957,55,578,839,775,279,190,896,330,107,765,879,927,677,382,864,328,952,729,598,296,75,513,502,518,469,804,414,175,396,304,377,36,761,352,699,663,507,607,207,305,731,559,721,177,641,84,361,675,283,261,83,657,703,480,678,262,141,736,706,972,831,220,948,193,260,160,63,565,206,632,18,969,120,479,343,179,387,857,791,301,363,875,402,464,248,403,674,1005,391,122,955,120,649,381,395,768,984,75,637,671,712,660,38,100,579,230,681,587,546,881,45,550,400,335,73,266,112,907,333,687,665,280,754,709,281,319,984,257,567,488,396,804,493,368,32,241,367,909,135,194,214,216,107,904,746,282,841,141,378,745,801,403,905,276,576,729,38,869,523,916,844,635,422,967,702,920,740,460,992,140,997,780,1003,808,0,0,0,0,829,0,0,0,0,648,0,0,0,0,329,0,0,0,0,320,0,0,0,0,937,0,0,0,0,115,0,0,0,0,0,357,0,0,0,0,209,0,0,0,0,287,0,0,0,0,94,0,0,0,0,963,0,0,0,0,1005,0,0,0,0,89,0,0,0,0,0,357,0,0,0,0,209,0,0,0,0,287,0,0,0,0,94,0,0,0,0,963,0,0,0,0,1005,0,0,0,0,89,0,0]

def cotangentMod : Matrix (Fin 44) (Fin 35) (ZMod 1009) :=
  fun i j => (cotangentModData.getD (i.val * 35 + j.val) 0 : ZMod 1009)

def cotangentInt : Matrix (Fin 44) (Fin 35) ℤ :=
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

theorem cotangentReadback : cotangentInt.map (Int.castRingHom (ZMod 1009)) = cotangentMod := by
  decide +kernel

def cotangentRows : Fin 35 → Fin 44 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,29,30,31,32,33,34,35,36]

def cotangentCols : Fin 35 → Fin 35 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]

def cotangentInvData : Array ℕ :=
  #[520,900,161,531,381,338,733,312,974,338,85,663,657,479,455,720,561,459,64,144,299,79,141,978,910,405,691,728,90,720,319,346,322,240,672,878,667,765,351,64,76,450,31,447,813,35,823,439,203,608,619,613,771,27,76,180,556,112,226,142,354,898,636,916,58,202,381,438,324,607,825,167,177,370,966,8,980,881,583,909,619,539,761,547,138,858,176,579,277,476,243,496,406,910,551,105,66,105,670,540,107,594,769,893,975,330,821,490,984,131,457,213,399,792,166,939,522,980,655,634,698,840,322,462,823,540,231,83,296,955,1006,806,863,994,864,891,415,391,467,931,104,298,30,398,575,241,193,879,663,199,636,526,591,18,689,204,366,797,684,26,145,863,984,593,218,820,420,261,206,748,659,936,752,331,692,549,628,769,537,92,146,841,858,560,865,123,697,772,265,681,228,546,235,466,629,761,666,300,205,68,347,796,62,131,379,396,661,989,704,928,765,828,367,748,919,232,780,708,70,691,938,741,274,566,313,87,491,722,980,394,163,154,143,542,802,164,413,595,706,472,913,330,86,154,354,544,648,64,168,902,281,257,581,962,700,7,289,76,422,685,953,711,804,778,157,151,302,51,948,912,383,402,987,487,510,139,81,986,896,598,75,807,953,650,859,107,158,1004,636,450,153,245,992,250,908,189,208,713,40,456,199,390,16,960,563,61,780,683,32,575,2,690,476,570,693,682,395,544,975,958,690,127,351,736,335,970,910,659,637,37,844,152,967,744,413,407,106,920,828,436,966,216,870,808,513,690,423,763,957,38,206,239,322,969,960,530,680,344,944,579,860,628,66,741,880,142,937,736,293,346,897,432,157,360,924,29,631,203,911,54,520,200,328,278,728,30,955,473,616,928,523,792,391,688,850,924,889,68,483,520,880,466,485,542,97,335,335,765,360,456,288,557,919,953,557,399,144,781,325,471,563,457,198,989,259,534,985,220,497,703,774,759,2,745,361,63,436,636,92,181,946,101,83,201,236,752,10,630,739,131,943,115,596,188,436,429,990,481,420,150,884,761,171,623,196,815,445,910,219,906,967,277,886,304,981,547,1008,967,798,729,35,783,16,268,849,494,345,853,275,285,429,916,657,236,600,727,113,911,923,480,917,335,332,744,61,887,542,807,394,968,661,851,370,1003,778,868,472,244,521,703,303,715,48,960,256,179,153,990,894,580,992,980,922,772,66,806,739,245,729,700,690,9,547,981,663,392,257,527,249,867,125,347,88,429,659,929,600,559,543,983,612,324,829,829,945,867,643,298,103,100,761,913,521,854,218,685,557,625,547,784,651,954,181,999,172,81,455,538,152,181,417,234,730,42,654,471,136,120,381,294,94,112,959,946,889,318,140,452,63,849,289,735,123,256,317,396,510,270,880,824,310,192,9,772,602,809,603,199,687,851,677,980,903,751,306,971,1001,795,63,34,990,862,715,637,972,490,588,587,364,90,460,47,171,488,972,194,370,371,890,147,104,259,1008,110,544,982,870,784,113,189,373,713,190,836,676,845,883,304,311,416,530,806,15,5,952,573,53,684,183,174,268,287,348,640,106,776,524,817,980,736,805,398,256,976,31,664,902,890,372,66,701,336,307,141,688,549,574,86,244,831,550,862,344,297,380,804,356,278,739,148,739,556,774,934,724,750,945,41,647,853,717,596,65,32,874,826,329,135,290,135,890,983,497,44,552,365,140,920,992,70,168,864,115,860,36,789,72,490,451,44,287,772,36,643,692,415,887,258,510,479,123,844,273,62,620,566,260,658,821,106,378,311,304,952,891,873,449,12,300,233,204,671,133,324,983,824,656,82,161,926,201,216,719,192,540,395,657,999,874,627,291,361,59,407,201,123,410,462,973,612,526,898,900,968,906,594,626,771,173,62,158,552,465,568,105,884,304,757,266,107,318,695,523,964,737,267,180,181,685,819,961,687,564,162,739,144,695,71,407,243,324,229,246,250,32,371,304,913,293,794,332,5,979,566,668,272,559,338,514,580,300,877,999,809,243,111,941,254,725,943,522,152,937,811,665,981,383,655,929,465,873,550,901,735,952,477,397,355,667,313,239,710,819,511,257,543,1004,17,123,670,494,778,682,447,175,666,973,861,508,785,319,202,618,294,431,348,704,626,220,140,240,580,111,810,335,345,843,140,660,31,479,919,840,877,520,120,784,795,618,758,717,433,421,216,84,901,827,509,117,222,434,603,490,880,589,481,509,531,533,12,949,812,458,665,70,327,447,367,889,447,668,524,861,167,73,157,226,732,744,663,134,895,755,186,444,548,720,457,97,906,724,308,827,779,336,509,833,956,638,518,100,547,257,612,154,286,981,989,570,982,94,997,248,607,643,861,296,16,80,359,520,152,789,105,73,584,231,848,981,348,481,438,291,93,483,804,51,424,55,216,490,231,458,594,590,708,512,663,611,586,382,125,66,303,333,635,275,173,244,591,780,960,757,574,772,758,976,978,359,997,34,190,56,863,218,468,384,166,437,91,272,206,381,535,663,75,60,23,978,3,607,745,141,251,361,87,174,467,99,736,480,529,289,147,741,758,799,542,243,1006,772,549,24,33,282,524,545,828,159,255,993,227,724,2,848,222,793,691,178,505,420,696,835,832,112,633,934,494,657,688,387,11,470,660,132,227,777,827,110,128,439,500,997,653,54,401,755,25,579,756,249,388,696,347,290,542,140,497,640,385,68,54,74,79,341,786,902,769,602,747,892,76,596,452,489,222,234,899,825,722,398,951,445,857,110]

def cotangentInv : Matrix (Fin 35) (Fin 35) (ZMod 1009) :=
  fun i j => (cotangentInvData.getD (i.val * 35 + j.val) 0 : ZMod 1009)

theorem cotangentCheck : cotangentInv * (cotangentMod).submatrix cotangentRows cotangentCols = 1 := by
  decide +kernel

def rowMap0 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨0+v.val, by omega⟩ : ZMod 1009)

def rowMap0CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap0CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap0CertInvData : Array ℕ :=
  #[588,408,583,15]

def rowMap0CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  fun i j => (rowMap0CertInvData.getD (i.val * 2 + j.val) 0 : ZMod 1009)

theorem rowMap0CertCheck : rowMap0CertInv * (rowMap0).submatrix rowMap0CertRows rowMap0CertCols = 1 := by
  decide +kernel

def rowMap1 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨2+v.val, by omega⟩ : ZMod 1009)

def rowMap1CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap1CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap1CertInvData : Array ℕ :=
  #[634,453,128,205]

def rowMap1CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  fun i j => (rowMap1CertInvData.getD (i.val * 2 + j.val) 0 : ZMod 1009)

theorem rowMap1CertCheck : rowMap1CertInv * (rowMap1).submatrix rowMap1CertRows rowMap1CertCols = 1 := by
  decide +kernel

def rowMap2 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨4+v.val, by omega⟩ : ZMod 1009)

def rowMap2CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap2CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap2CertInvData : Array ℕ :=
  #[345,573,554,656]

def rowMap2CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  fun i j => (rowMap2CertInvData.getD (i.val * 2 + j.val) 0 : ZMod 1009)

theorem rowMap2CertCheck : rowMap2CertInv * (rowMap2).submatrix rowMap2CertRows rowMap2CertCols = 1 := by
  decide +kernel

def rowMap3 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨6+v.val, by omega⟩ : ZMod 1009)

def rowMap3CertRows : Fin 2 → Fin 5 := ![0,1]

def rowMap3CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap3CertInvData : Array ℕ :=
  #[0,751,1002,655]

def rowMap3CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  fun i j => (rowMap3CertInvData.getD (i.val * 2 + j.val) 0 : ZMod 1009)

theorem rowMap3CertCheck : rowMap3CertInv * (rowMap3).submatrix rowMap3CertRows rowMap3CertCols = 1 := by
  decide +kernel

def rowMap4 : Matrix (Fin 5) (Fin 2) (ZMod 1009) :=
  fun z v => (targetF z ⟨8+v.val, by omega⟩ : ZMod 1009)

def rowMap4CertRows : Fin 2 → Fin 5 := ![1,2]

def rowMap4CertCols : Fin 2 → Fin 2 := ![0,1]

def rowMap4CertInvData : Array ℕ :=
  #[1002,0,0,1002]

def rowMap4CertInv : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
  fun i j => (rowMap4CertInvData.getD (i.val * 2 + j.val) 0 : ZMod 1009)

theorem rowMap4CertCheck : rowMap4CertInv * (rowMap4).submatrix rowMap4CertRows rowMap4CertCols = 1 := by
  decide +kernel

end RectH3.Generated.FiveCore_diffBpBp
