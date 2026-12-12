import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16FastLayout
import ResearchVerification.Friedland.SquareH2.ReducedFactorLookupTransport
import ResearchVerification.Friedland.SquareH2.PackedChunkedRows1009
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3PackedData

/-! Same retained matrix, re-encoded once. Every row equality still
checks the original coefficient expression in bounded coordinate groups. -/
namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009
open EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

private def fastYRows : Array ℕ := #[
867393519468531121280586087497581888620162104718,
27952308470479354135577063254871694522503965057,
758646449470763033470445731161198794936074068273,
930475053364910580807870483533833204653463494228,
668855525460007065397608473383217148077030395700,
191502486033455091603378209367555902036670674485,
264355950704763768100716310207097670389142664091,
509142164906085204871295002562086984246236821773,
441104105315140631742141333519653622845386393577,
232551662391597397207231358189431763697181343545,
691042125067031454199742632301611512730874150410,
24849642597747364703269348580154764091471384987,
962334393159528517247030149301997710013195960567,
127126630772680362555824977492967021421535095892,
873435755268456558929256960186246269970025284739,
476767755099765010776870082356770241698172779590,
240414209547615356697045877832331974443754499304,
1138508843255876227804025750527611278627959722277,
656494329464104671421120935610735323633953614570,
557369498711255136347295805704525529746468636190,
981151549978059389374164162900355430219387869083,
482433299795131563397044610529390856040710987665,
835899978836330367458022917506735335105133457060,
855476364135896235839689603077719274734169754172,
437837422491902036417829070847804856799855012355,
1096929880496238501250948803133289019654737153856,
857917183428236769629651629941577097470826248795,
194711787986815340056455152566228399645170344834,
174529374731818016611403925812537848725804272471,
884984205511149161123673351994613495003404305098,
1083012089658067082837287492494021328765310956640,
717220728454564456629188571241357557696996172437,
888603537696986139988349737598226822486070041594,
830061667980651161277933753552850966784583179035,
657385388458338637027185227366859018422034870511,
592248673295260259217135990145406966481162594480,
427362454512825277472530644380142131002946836458,
635722393850330635705127235565827916497876481484,
1,
1009,
1018081,
1027243729,
1036488922561,
1045817322864049,
1055229678769825441,
1064726745878753869969,
1074309286591662654798721,
1083978070170987618691909489,
1093733872802526507260136674401,
1103577477657749245825477904470609,
1113509674956668989037907205610844481,
531852195119951442828217960219090714435092887789,
270582838264984190784631130089370661268418007214,
652571944089625971905775879496401790493104699977,
19474528329123493605117900891683904840109839579,
292854132638525291899880419198539883498421961051,
466982022185453448152385094428755282001502969971,
703184272954761093996563369755678925697567900700,
537912763830072760530322724272488428174087690581,
313823508335729551817170542756711593507975533096,
555032315956386089376738969819988740905197249273,
125909858533342163094583385409186357614592588013,
63440410738821216887205407253891137169056761604,
660914232631531312998431007090189628541802540440
]
private def fastZRows : Array ℕ := #[
594250388165713435239606317227898678755227499091,
669404890387005332808339410435756467099483000878,
90097280272613985933323566747379927240161163923,
335776620956156467634117353086247277604949663256,
380556791677289503002370766038858489470216211994,
313092160633892405747032425084171749374350708648,
966379436447413737976119727372878415637109021657,
899482874404821667987406961655695923527390284321,
233902184719995110541300861604994673348786632581,
833018970244712009177169354665019346415372616394,
25040124059641965303787329285870633695350143752,
1087389113577967125170427129746502973425940185262,
366161055992590281259241674401471241682582990228,
866026447887455930803757712521809345292578245558,
863051946865467834688536288129397052545190476256,
305902936408316602262869685517356294561474821599,
600179143595523412147074987941823890343472191674,
629260200198501028935988050198438852911316258164,
390823442986167376064357175676817982283738785504,
974169264736656598312779675933061196273318947251,
47253152839197865032486816862450183271382021683,
767779740437973291718812060492091986035437668626,
524758005942067480391590769266557880025947067215,
812160524266042265436104195164289495678638351860,
812029429577340964669448378206731926588207593445,
570240286303236020979605071517384787929852013939,
818804154495693477455873491131131393733635108969,
780423478293614954285341393000984556351386558293,
1110735705098588378951234592091371554271575763137,
107618785732481468983488630037453000371788168928,
90343491077222630148275295957944738467911039324,
1011974494109003237023161165285188975206688561058,
330738136870585291666852523598113742470601961972,
1099489566933823500577658186725267343102439748861,
249952280095330624608367689373096256740521738604,
952378557882048655207754451935991189926606610494,
1018691130677325774173512717684759816670874402127,
871938769156576486451057063117882576590034926692,
1,
1009,
1018081,
1027243729,
1036488922561,
1045817322864049,
1055229678769825441,
1064726745878753869969,
1074309286591662654798721,
1083978070170987618691909489,
1093733872802526507260136674401,
1103577477657749245825477904470609,
1113509674956668989037907205610844481,
12521487106068065529742264742255523199012210208,
183943639022051655710450316655545866877137591977,
965216924678124092935356623484007511467847532187,
459143767703544178331181522612385800836722514013,
847642483407884673315170484177653981643602282575,
96154541655325918179103126362939062964819379215,
151768157820507323712264982502456079648436499483,
663868496243153348221631206336931300181805264443,
1048912176307113121678440585544535790017132124519,
128813718627965369970029699923383464983836545064,
398372123053283852841617500409949949358940416211,
786900045016101835582277628434212165503144787531,
453756480095442922038711379345880829167795299957
]
private def fastY : Fin 64 → Fin 16 → ℤ := packedFactor fastYRows
private def fastZ : Fin 64 → Fin 16 → ℤ := packedFactor fastZRows
private def fastData : ReducedData :=
  ⟨⟨rx_0,sx_0,#[],#[],columns_0,pivots_0⟩,own_0,coords_0⟩

def fastA : Matrix (Fin 108) (Fin 108) ℤ :=
  fastMinor literalLayout fastData 3 (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

private theorem ySize0_1 : (yy_0).size=128 := by
  decide +kernel

private theorem ySize1_1 : (yy_128).size=128 := by
  decide +kernel

private theorem ySize2_1 : (yy_256).size=128 := by
  decide +kernel

private theorem ySize3_1 : (yy_384).size=128 := by
  decide +kernel

private theorem ySize4_1 : (yy_512).size=128 := by
  decide +kernel

private theorem ySize5_1 : (yy_640).size=128 := by
  decide +kernel

private theorem ySize6_1 : (yy_768).size=128 := by
  decide +kernel

private theorem ySize7_1 : (yy_896).size=128 := by
  decide +kernel

private theorem ySize0_2 : ((yy_0 ++ yy_128)).size=256 := by
  simp only [Array.size_append,ySize0_1,ySize1_1]

private theorem ySize2_2 : ((yy_256 ++ yy_384)).size=256 := by
  simp only [Array.size_append,ySize2_1,ySize3_1]

private theorem ySize4_2 : ((yy_512 ++ yy_640)).size=256 := by
  simp only [Array.size_append,ySize4_1,ySize5_1]

private theorem ySize6_2 : ((yy_768 ++ yy_896)).size=256 := by
  simp only [Array.size_append,ySize6_1,ySize7_1]

private theorem ySize0_4 : (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384))).size=512 := by
  simp only [Array.size_append,ySize0_2,ySize2_2]

private theorem ySize4_4 : (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))).size=512 := by
  simp only [Array.size_append,ySize4_2,ySize6_2]

private theorem ySize0_8 : ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))).size=1024 := by
  simp only [Array.size_append,ySize0_4,ySize4_4]

private theorem yLookup0 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[i]? = yy_0[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_0 ++ yy_128))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_2]; omega)
    _ = (yy_0)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_1]; omega)

private def yLocalRows0 : Array ℕ := #[867393519468531121280586087497581888620162104718,27952308470479354135577063254871694522503965057,758646449470763033470445731161198794936074068273,930475053364910580807870483533833204653463494228,668855525460007065397608473383217148077030395700,191502486033455091603378209367555902036670674485,264355950704763768100716310207097670389142664091,509142164906085204871295002562086984246236821773]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat0 :
    yy_0 = flat (packedFactor yLocalRows0 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow0 (u : Fin 8) :
    yLocalRows0[u.val]?.getD 0 = fastYRows[0+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk0 (u : Fin 8) :
    ∀ j : Fin 16, (yy_0[16*u.val+j.val]?.getD 0) =
      fastY ⟨0+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_0 16 u.val j.val = _
  rw [yLocalFlat0, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow0 u)

private theorem yLookup1 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[128+i]? = yy_128[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_0 ++ yy_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_2]; omega)
    _ = (yy_128)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_1 (by omega) (by omega)

private def yLocalRows1 : Array ℕ := #[441104105315140631742141333519653622845386393577,232551662391597397207231358189431763697181343545,691042125067031454199742632301611512730874150410,24849642597747364703269348580154764091471384987,962334393159528517247030149301997710013195960567,127126630772680362555824977492967021421535095892,873435755268456558929256960186246269970025284739,476767755099765010776870082356770241698172779590]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat1 :
    yy_128 = flat (packedFactor yLocalRows1 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow1 (u : Fin 8) :
    yLocalRows1[u.val]?.getD 0 = fastYRows[8+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk1 (u : Fin 8) :
    ∀ j : Fin 16, (yy_128[16*u.val+j.val]?.getD 0) =
      fastY ⟨8+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_128 16 u.val j.val = _
  rw [yLocalFlat1, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow1 u)

private theorem yLookup2 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[256+i]? = yy_256[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_2 (by omega) (by omega)
    _ = (yy_256)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize2_1]; omega)

private def yLocalRows2 : Array ℕ := #[240414209547615356697045877832331974443754499304,1138508843255876227804025750527611278627959722277,656494329464104671421120935610735323633953614570,557369498711255136347295805704525529746468636190,981151549978059389374164162900355430219387869083,482433299795131563397044610529390856040710987665,835899978836330367458022917506735335105133457060,855476364135896235839689603077719274734169754172]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat2 :
    yy_256 = flat (packedFactor yLocalRows2 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow2 (u : Fin 8) :
    yLocalRows2[u.val]?.getD 0 = fastYRows[16+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk2 (u : Fin 8) :
    ∀ j : Fin 16, (yy_256[16*u.val+j.val]?.getD 0) =
      fastY ⟨16+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_256 16 u.val j.val = _
  rw [yLocalFlat2, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow2 u)

private theorem yLookup3 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[384+i]? = yy_384[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_2 (by omega) (by omega)
    _ = (yy_384)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize2_1 (by omega) (by omega)

private def yLocalRows3 : Array ℕ := #[437837422491902036417829070847804856799855012355,1096929880496238501250948803133289019654737153856,857917183428236769629651629941577097470826248795,194711787986815340056455152566228399645170344834,174529374731818016611403925812537848725804272471,884984205511149161123673351994613495003404305098,1083012089658067082837287492494021328765310956640,717220728454564456629188571241357557696996172437]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat3 :
    yy_384 = flat (packedFactor yLocalRows3 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow3 (u : Fin 8) :
    yLocalRows3[u.val]?.getD 0 = fastYRows[24+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk3 (u : Fin 8) :
    ∀ j : Fin 16, (yy_384[16*u.val+j.val]?.getD 0) =
      fastY ⟨24+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_384 16 u.val j.val = _
  rw [yLocalFlat3, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow3 u)

private theorem yLookup4 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[512+i]? = yy_512[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_512 ++ yy_640))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_512)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_1]; omega)

private def yLocalRows4 : Array ℕ := #[888603537696986139988349737598226822486070041594,830061667980651161277933753552850966784583179035,657385388458338637027185227366859018422034870511,592248673295260259217135990145406966481162594480,427362454512825277472530644380142131002946836458,635722393850330635705127235565827916497876481484,1,1009]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat4 :
    yy_512 = flat (packedFactor yLocalRows4 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow4 (u : Fin 8) :
    yLocalRows4[u.val]?.getD 0 = fastYRows[32+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk4 (u : Fin 8) :
    ∀ j : Fin 16, (yy_512[16*u.val+j.val]?.getD 0) =
      fastY ⟨32+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_512 16 u.val j.val = _
  rw [yLocalFlat4, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow4 u)

private theorem yLookup5 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[640+i]? = yy_640[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_512 ++ yy_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_640)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_1 (by omega) (by omega)

private def yLocalRows5 : Array ℕ := #[1018081,1027243729,1036488922561,1045817322864049,1055229678769825441,1064726745878753869969,1074309286591662654798721,1083978070170987618691909489]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat5 :
    yy_640 = flat (packedFactor yLocalRows5 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow5 (u : Fin 8) :
    yLocalRows5[u.val]?.getD 0 = fastYRows[40+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk5 (u : Fin 8) :
    ∀ j : Fin 16, (yy_640[16*u.val+j.val]?.getD 0) =
      fastY ⟨40+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_640 16 u.val j.val = _
  rw [yLocalFlat5, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow5 u)

private theorem yLookup6 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[768+i]? = yy_768[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[256+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_768 ++ yy_896))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_2 (by omega) (by omega)
    _ = (yy_768)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize6_1]; omega)

private def yLocalRows6 : Array ℕ := #[1093733872802526507260136674401,1103577477657749245825477904470609,1113509674956668989037907205610844481,531852195119951442828217960219090714435092887789,270582838264984190784631130089370661268418007214,652571944089625971905775879496401790493104699977,19474528329123493605117900891683904840109839579,292854132638525291899880419198539883498421961051]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat6 :
    yy_768 = flat (packedFactor yLocalRows6 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow6 (u : Fin 8) :
    yLocalRows6[u.val]?.getD 0 = fastYRows[48+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk6 (u : Fin 8) :
    ∀ j : Fin 16, (yy_768[16*u.val+j.val]?.getD 0) =
      fastY ⟨48+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_768 16 u.val j.val = _
  rw [yLocalFlat6, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow6 u)

private theorem yLookup7 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[896+i]? = yy_896[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[384+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_768 ++ yy_896))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_2 (by omega) (by omega)
    _ = (yy_896)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize6_1 (by omega) (by omega)

private def yLocalRows7 : Array ℕ := #[466982022185453448152385094428755282001502969971,703184272954761093996563369755678925697567900700,537912763830072760530322724272488428174087690581,313823508335729551817170542756711593507975533096,555032315956386089376738969819988740905197249273,125909858533342163094583385409186357614592588013,63440410738821216887205407253891137169056761604,660914232631531312998431007090189628541802540440]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat7 :
    yy_896 = flat (packedFactor yLocalRows7 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow7 (u : Fin 8) :
    yLocalRows7[u.val]?.getD 0 = fastYRows[56+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk7 (u : Fin 8) :
    ∀ j : Fin 16, (yy_896[16*u.val+j.val]?.getD 0) =
      fastY ⟨56+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_896 16 u.val j.val = _
  rw [yLocalFlat7, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow7 u)

private theorem yGrouped (b u : Fin 8) (j : Fin 16) :
    valueAt d3.factors.yy 16 (8*b.val+u.val) j.val =
      fastY ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j := by
  have hi : 16*u.val+j.val < 128 := by
    have hu := u.isLt
    have hj := j.isLt
    omega
  fin_cases b
  · calc
      _ = (yy_0[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.yy)[(8*0+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*0+u.val)*16+j.val=0+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (16*u.val+j.val) hi)
      _ = _ := yChunk0 u j
  · calc
      _ = (yy_128[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.yy)[(8*1+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*1+u.val)*16+j.val=128+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (16*u.val+j.val) hi)
      _ = _ := yChunk1 u j
  · calc
      _ = (yy_256[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.yy)[(8*2+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*2+u.val)*16+j.val=256+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (16*u.val+j.val) hi)
      _ = _ := yChunk2 u j
  · calc
      _ = (yy_384[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.yy)[(8*3+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*3+u.val)*16+j.val=384+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (16*u.val+j.val) hi)
      _ = _ := yChunk3 u j
  · calc
      _ = (yy_512[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.yy)[(8*4+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*4+u.val)*16+j.val=512+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (16*u.val+j.val) hi)
      _ = _ := yChunk4 u j
  · calc
      _ = (yy_640[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.yy)[(8*5+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*5+u.val)*16+j.val=640+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (16*u.val+j.val) hi)
      _ = _ := yChunk5 u j
  · calc
      _ = (yy_768[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.yy)[(8*6+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*6+u.val)*16+j.val=768+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (16*u.val+j.val) hi)
      _ = _ := yChunk6 u j
  · calc
      _ = (yy_896[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.yy)[(8*7+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*7+u.val)*16+j.val=896+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (16*u.val+j.val) hi)
      _ = _ := yChunk7 u j

private theorem yFlat : flat fastY=d3.factors.yy := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact ySize0_8
  · intro t j
    let b : Fin 8 := ⟨t.val/8,by have ht := t.isLt; omega⟩
    let u : Fin 8 := ⟨t.val%8,Nat.mod_lt _ (by decide)⟩
    have he : 8*b.val+u.val=t.val := by
      change 8*(t.val/8)+t.val%8=t.val
      exact Nat.div_add_mod t.val 8
    calc
      valueAt d3.factors.yy 16 t.val j.val =
          valueAt d3.factors.yy 16 (8*b.val+u.val) j.val :=
        congrArg (fun n : ℕ => valueAt d3.factors.yy 16 n j.val) he.symm
      _ = fastY ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j :=
        yGrouped b u j
      _ = fastY t j := congrArg (fun t' : Fin 64 => fastY t' j) (Fin.ext he)

private theorem zSize0_1 : (zz_0).size=128 := by
  decide +kernel

private theorem zSize1_1 : (zz_128).size=128 := by
  decide +kernel

private theorem zSize2_1 : (zz_256).size=128 := by
  decide +kernel

private theorem zSize3_1 : (zz_384).size=128 := by
  decide +kernel

private theorem zSize4_1 : (zz_512).size=128 := by
  decide +kernel

private theorem zSize5_1 : (zz_640).size=128 := by
  decide +kernel

private theorem zSize6_1 : (zz_768).size=128 := by
  decide +kernel

private theorem zSize7_1 : (zz_896).size=128 := by
  decide +kernel

private theorem zSize0_2 : ((zz_0 ++ zz_128)).size=256 := by
  simp only [Array.size_append,zSize0_1,zSize1_1]

private theorem zSize2_2 : ((zz_256 ++ zz_384)).size=256 := by
  simp only [Array.size_append,zSize2_1,zSize3_1]

private theorem zSize4_2 : ((zz_512 ++ zz_640)).size=256 := by
  simp only [Array.size_append,zSize4_1,zSize5_1]

private theorem zSize6_2 : ((zz_768 ++ zz_896)).size=256 := by
  simp only [Array.size_append,zSize6_1,zSize7_1]

private theorem zSize0_4 : (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384))).size=512 := by
  simp only [Array.size_append,zSize0_2,zSize2_2]

private theorem zSize4_4 : (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))).size=512 := by
  simp only [Array.size_append,zSize4_2,zSize6_2]

private theorem zSize0_8 : ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))).size=1024 := by
  simp only [Array.size_append,zSize0_4,zSize4_4]

private theorem zLookup0 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[i]? = zz_0[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_0 ++ zz_128))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_2]; omega)
    _ = (zz_0)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_1]; omega)

private def zLocalRows0 : Array ℕ := #[594250388165713435239606317227898678755227499091,669404890387005332808339410435756467099483000878,90097280272613985933323566747379927240161163923,335776620956156467634117353086247277604949663256,380556791677289503002370766038858489470216211994,313092160633892405747032425084171749374350708648,966379436447413737976119727372878415637109021657,899482874404821667987406961655695923527390284321]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat0 :
    zz_0 = flat (packedFactor zLocalRows0 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow0 (u : Fin 8) :
    zLocalRows0[u.val]?.getD 0 = fastZRows[0+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk0 (u : Fin 8) :
    ∀ j : Fin 16, (zz_0[16*u.val+j.val]?.getD 0) =
      fastZ ⟨0+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_0 16 u.val j.val = _
  rw [zLocalFlat0, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow0 u)

private theorem zLookup1 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[128+i]? = zz_128[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_0 ++ zz_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_2]; omega)
    _ = (zz_128)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_1 (by omega) (by omega)

private def zLocalRows1 : Array ℕ := #[233902184719995110541300861604994673348786632581,833018970244712009177169354665019346415372616394,25040124059641965303787329285870633695350143752,1087389113577967125170427129746502973425940185262,366161055992590281259241674401471241682582990228,866026447887455930803757712521809345292578245558,863051946865467834688536288129397052545190476256,305902936408316602262869685517356294561474821599]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat1 :
    zz_128 = flat (packedFactor zLocalRows1 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow1 (u : Fin 8) :
    zLocalRows1[u.val]?.getD 0 = fastZRows[8+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk1 (u : Fin 8) :
    ∀ j : Fin 16, (zz_128[16*u.val+j.val]?.getD 0) =
      fastZ ⟨8+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_128 16 u.val j.val = _
  rw [zLocalFlat1, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow1 u)

private theorem zLookup2 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[256+i]? = zz_256[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_2 (by omega) (by omega)
    _ = (zz_256)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize2_1]; omega)

private def zLocalRows2 : Array ℕ := #[600179143595523412147074987941823890343472191674,629260200198501028935988050198438852911316258164,390823442986167376064357175676817982283738785504,974169264736656598312779675933061196273318947251,47253152839197865032486816862450183271382021683,767779740437973291718812060492091986035437668626,524758005942067480391590769266557880025947067215,812160524266042265436104195164289495678638351860]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat2 :
    zz_256 = flat (packedFactor zLocalRows2 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow2 (u : Fin 8) :
    zLocalRows2[u.val]?.getD 0 = fastZRows[16+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk2 (u : Fin 8) :
    ∀ j : Fin 16, (zz_256[16*u.val+j.val]?.getD 0) =
      fastZ ⟨16+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_256 16 u.val j.val = _
  rw [zLocalFlat2, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow2 u)

private theorem zLookup3 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[384+i]? = zz_384[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_2 (by omega) (by omega)
    _ = (zz_384)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize2_1 (by omega) (by omega)

private def zLocalRows3 : Array ℕ := #[812029429577340964669448378206731926588207593445,570240286303236020979605071517384787929852013939,818804154495693477455873491131131393733635108969,780423478293614954285341393000984556351386558293,1110735705098588378951234592091371554271575763137,107618785732481468983488630037453000371788168928,90343491077222630148275295957944738467911039324,1011974494109003237023161165285188975206688561058]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat3 :
    zz_384 = flat (packedFactor zLocalRows3 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow3 (u : Fin 8) :
    zLocalRows3[u.val]?.getD 0 = fastZRows[24+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk3 (u : Fin 8) :
    ∀ j : Fin 16, (zz_384[16*u.val+j.val]?.getD 0) =
      fastZ ⟨24+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_384 16 u.val j.val = _
  rw [zLocalFlat3, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow3 u)

private theorem zLookup4 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[512+i]? = zz_512[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_512 ++ zz_640))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_512)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_1]; omega)

private def zLocalRows4 : Array ℕ := #[330738136870585291666852523598113742470601961972,1099489566933823500577658186725267343102439748861,249952280095330624608367689373096256740521738604,952378557882048655207754451935991189926606610494,1018691130677325774173512717684759816670874402127,871938769156576486451057063117882576590034926692,1,1009]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat4 :
    zz_512 = flat (packedFactor zLocalRows4 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow4 (u : Fin 8) :
    zLocalRows4[u.val]?.getD 0 = fastZRows[32+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk4 (u : Fin 8) :
    ∀ j : Fin 16, (zz_512[16*u.val+j.val]?.getD 0) =
      fastZ ⟨32+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_512 16 u.val j.val = _
  rw [zLocalFlat4, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow4 u)

private theorem zLookup5 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[640+i]? = zz_640[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_512 ++ zz_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_640)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_1 (by omega) (by omega)

private def zLocalRows5 : Array ℕ := #[1018081,1027243729,1036488922561,1045817322864049,1055229678769825441,1064726745878753869969,1074309286591662654798721,1083978070170987618691909489]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat5 :
    zz_640 = flat (packedFactor zLocalRows5 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow5 (u : Fin 8) :
    zLocalRows5[u.val]?.getD 0 = fastZRows[40+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk5 (u : Fin 8) :
    ∀ j : Fin 16, (zz_640[16*u.val+j.val]?.getD 0) =
      fastZ ⟨40+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_640 16 u.val j.val = _
  rw [zLocalFlat5, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow5 u)

private theorem zLookup6 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[768+i]? = zz_768[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[256+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_768 ++ zz_896))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_2 (by omega) (by omega)
    _ = (zz_768)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize6_1]; omega)

private def zLocalRows6 : Array ℕ := #[1093733872802526507260136674401,1103577477657749245825477904470609,1113509674956668989037907205610844481,12521487106068065529742264742255523199012210208,183943639022051655710450316655545866877137591977,965216924678124092935356623484007511467847532187,459143767703544178331181522612385800836722514013,847642483407884673315170484177653981643602282575]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat6 :
    zz_768 = flat (packedFactor zLocalRows6 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow6 (u : Fin 8) :
    zLocalRows6[u.val]?.getD 0 = fastZRows[48+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk6 (u : Fin 8) :
    ∀ j : Fin 16, (zz_768[16*u.val+j.val]?.getD 0) =
      fastZ ⟨48+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_768 16 u.val j.val = _
  rw [zLocalFlat6, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow6 u)

private theorem zLookup7 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[896+i]? = zz_896[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[384+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_768 ++ zz_896))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_2 (by omega) (by omega)
    _ = (zz_896)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize6_1 (by omega) (by omega)

private def zLocalRows7 : Array ℕ := #[96154541655325918179103126362939062964819379215,151768157820507323712264982502456079648436499483,663868496243153348221631206336931300181805264443,1048912176307113121678440585544535790017132124519,128813718627965369970029699923383464983836545064,398372123053283852841617500409949949358940416211,786900045016101835582277628434212165503144787531,453756480095442922038711379345880829167795299957]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat7 :
    zz_896 = flat (packedFactor zLocalRows7 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow7 (u : Fin 8) :
    zLocalRows7[u.val]?.getD 0 = fastZRows[56+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk7 (u : Fin 8) :
    ∀ j : Fin 16, (zz_896[16*u.val+j.val]?.getD 0) =
      fastZ ⟨56+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_896 16 u.val j.val = _
  rw [zLocalFlat7, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow7 u)

private theorem zGrouped (b u : Fin 8) (j : Fin 16) :
    valueAt d3.factors.zz 16 (8*b.val+u.val) j.val =
      fastZ ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j := by
  have hi : 16*u.val+j.val < 128 := by
    have hu := u.isLt
    have hj := j.isLt
    omega
  fin_cases b
  · calc
      _ = (zz_0[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.zz)[(8*0+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*0+u.val)*16+j.val=0+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (16*u.val+j.val) hi)
      _ = _ := zChunk0 u j
  · calc
      _ = (zz_128[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.zz)[(8*1+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*1+u.val)*16+j.val=128+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (16*u.val+j.val) hi)
      _ = _ := zChunk1 u j
  · calc
      _ = (zz_256[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.zz)[(8*2+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*2+u.val)*16+j.val=256+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (16*u.val+j.val) hi)
      _ = _ := zChunk2 u j
  · calc
      _ = (zz_384[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.zz)[(8*3+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*3+u.val)*16+j.val=384+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (16*u.val+j.val) hi)
      _ = _ := zChunk3 u j
  · calc
      _ = (zz_512[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.zz)[(8*4+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*4+u.val)*16+j.val=512+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (16*u.val+j.val) hi)
      _ = _ := zChunk4 u j
  · calc
      _ = (zz_640[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.zz)[(8*5+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*5+u.val)*16+j.val=640+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (16*u.val+j.val) hi)
      _ = _ := zChunk5 u j
  · calc
      _ = (zz_768[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.zz)[(8*6+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*6+u.val)*16+j.val=768+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (16*u.val+j.val) hi)
      _ = _ := zChunk6 u j
  · calc
      _ = (zz_896[16*u.val+j.val]?.getD 0) := by
        change ((d3.factors.zz)[(8*7+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*7+u.val)*16+j.val=896+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (16*u.val+j.val) hi)
      _ = _ := zChunk7 u j

private theorem zFlat : flat fastZ=d3.factors.zz := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact zSize0_8
  · intro t j
    let b : Fin 8 := ⟨t.val/8,by have ht := t.isLt; omega⟩
    let u : Fin 8 := ⟨t.val%8,Nat.mod_lt _ (by decide)⟩
    have he : 8*b.val+u.val=t.val := by
      change 8*(t.val/8)+t.val%8=t.val
      exact Nat.div_add_mod t.val 8
    calc
      valueAt d3.factors.zz 16 t.val j.val =
          valueAt d3.factors.zz 16 (8*b.val+u.val) j.val :=
        congrArg (fun n : ℕ => valueAt d3.factors.zz 16 n j.val) he.symm
      _ = fastZ ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j :=
        zGrouped b u j
      _ = fastZ t j := congrArg (fun t' : Fin 64 => fastZ t' j) (Fin.ext he)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastA_eq : A=fastA := by
  have hy : flat fastY=d3.factors.yy := yFlat
  have hz : flat fastZ=d3.factors.zz := zFlat
  have hd : withFactors fastData fastY fastZ=d3 := by
    change withFactors d3 fastY fastZ=d3
    exact withFactors_eq d3 fastY fastZ hy hz
  unfold A
  rw [layout_eq]
  change EvenReducedCertificate.minor literalLayout d3 3
    (by decide : 0 < 64) (by decide : 0 < 16)=fastA
  rw [← hd]
  exact minor_eq literalLayout fastData 3
    (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

def fastChunk (b : Fin 7) (k : Fin 16) : Fin 108 :=
  ⟨(16*b.val+k.val)%108,Nat.mod_lt _ (by decide)⟩

theorem fastCode_of_chunks (c : ℕ) (f g : Fin 108 → ℕ)
    (hc : c=PackedProduct.packNat (base 108) g)
    (h : ∀ b : Fin 7,∀ k : Fin 16,f (fastChunk b k)=g (fastChunk b k)) :
    c=PackedProduct.packNat (base 108) f := by
  have he : f=g := by
    funext j
    let b : Fin 7 := ⟨j.val/16,by have hj := j.isLt; omega⟩
    let k : Fin 16 := ⟨j.val%16,Nat.mod_lt _ (by decide)⟩
    have H : fastChunk b k=j := by
      apply Fin.ext
      change (16*(j.val/16)+j.val%16)%108=j.val
      rw [Nat.div_add_mod,Nat.mod_eq_of_lt j.isLt]
    simpa only [H] using h b k
  rw [he]
  exact hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastCode_list : List.ofFn code=codes.toList :=
  PackedChunkedRows1009.ofFn_getD 108 codes (by decide +kernel)

#print axioms fastA_eq
#print axioms fastCode_of_chunks
#print axioms fastCode_list
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
