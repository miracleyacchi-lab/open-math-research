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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yChunk0 (u : Fin 8) :
    ∀ j : Fin 16, (yy_0[16*u.val+j.val]?.getD 0) =
      fastY ⟨0+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem yLookup1 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[128+i]? = yy_128[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_0 ++ yy_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_2]; omega)
    _ = (yy_128)[i]? := by
      rw [Array.getElem?_append_right (by rw [ySize0_1]; omega),ySize0_1,
        show (128+i)-128=i by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yChunk1 (u : Fin 8) :
    ∀ j : Fin 16, (yy_128[16*u.val+j.val]?.getD 0) =
      fastY ⟨8+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem yLookup2 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[256+i]? = yy_256[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[i]? := by
      rw [Array.getElem?_append_right (by rw [ySize0_2]; omega),ySize0_2,
        show (256+i)-256=i by omega]
    _ = (yy_256)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize2_1]; omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yChunk2 (u : Fin 8) :
    ∀ j : Fin 16, (yy_256[16*u.val+j.val]?.getD 0) =
      fastY ⟨16+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem yLookup3 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[384+i]? = yy_384[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[128+i]? := by
      rw [Array.getElem?_append_right (by rw [ySize0_2]; omega),ySize0_2,
        show (384+i)-256=128+i by omega]
    _ = (yy_384)[i]? := by
      rw [Array.getElem?_append_right (by rw [ySize2_1]; omega),ySize2_1,
        show (128+i)-128=i by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yChunk3 (u : Fin 8) :
    ∀ j : Fin 16, (yy_384[16*u.val+j.val]?.getD 0) =
      fastY ⟨24+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem yLookup4 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[512+i]? = yy_512[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[i]? := by
      rw [Array.getElem?_append_right (by rw [ySize0_4]; omega),ySize0_4,
        show (512+i)-512=i by omega]
    _ = ((yy_512 ++ yy_640))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_512)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_1]; omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yChunk4 (u : Fin 8) :
    ∀ j : Fin 16, (yy_512[16*u.val+j.val]?.getD 0) =
      fastY ⟨32+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem yLookup5 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[640+i]? = yy_640[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[128+i]? := by
      rw [Array.getElem?_append_right (by rw [ySize0_4]; omega),ySize0_4,
        show (640+i)-512=128+i by omega]
    _ = ((yy_512 ++ yy_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_640)[i]? := by
      rw [Array.getElem?_append_right (by rw [ySize4_1]; omega),ySize4_1,
        show (128+i)-128=i by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yChunk5 (u : Fin 8) :
    ∀ j : Fin 16, (yy_640[16*u.val+j.val]?.getD 0) =
      fastY ⟨40+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem yLookup6 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[768+i]? = yy_768[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[256+i]? := by
      rw [Array.getElem?_append_right (by rw [ySize0_4]; omega),ySize0_4,
        show (768+i)-512=256+i by omega]
    _ = ((yy_768 ++ yy_896))[i]? := by
      rw [Array.getElem?_append_right (by rw [ySize4_2]; omega),ySize4_2,
        show (256+i)-256=i by omega]
    _ = (yy_768)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize6_1]; omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yChunk6 (u : Fin 8) :
    ∀ j : Fin 16, (yy_768[16*u.val+j.val]?.getD 0) =
      fastY ⟨48+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem yLookup7 (i : ℕ) (hi : i < 128) :
    (d3.factors.yy)[896+i]? = yy_896[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[384+i]? := by
      rw [Array.getElem?_append_right (by rw [ySize0_4]; omega),ySize0_4,
        show (896+i)-512=384+i by omega]
    _ = ((yy_768 ++ yy_896))[128+i]? := by
      rw [Array.getElem?_append_right (by rw [ySize4_2]; omega),ySize4_2,
        show (384+i)-256=128+i by omega]
    _ = (yy_896)[i]? := by
      rw [Array.getElem?_append_right (by rw [ySize6_1]; omega),ySize6_1,
        show (128+i)-128=i by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yChunk7 (u : Fin 8) :
    ∀ j : Fin 16, (yy_896[16*u.val+j.val]?.getD 0) =
      fastY ⟨56+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem yFlat : flat fastY=d3.factors.yy := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact ySize0_8
  · intro t j
    fin_cases t
    · change ((d3.factors.yy)[j.val]?.getD 0)=fastY 0 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_0[j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (j.val) hi)
        _ = _ := yChunk0 0 j
    · change ((d3.factors.yy)[16+j.val]?.getD 0)=fastY 1 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_0[16+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (16+j.val) hi)
        _ = _ := yChunk0 1 j
    · change ((d3.factors.yy)[32+j.val]?.getD 0)=fastY 2 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_0[32+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (32+j.val) hi)
        _ = _ := yChunk0 2 j
    · change ((d3.factors.yy)[48+j.val]?.getD 0)=fastY 3 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_0[48+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (48+j.val) hi)
        _ = _ := yChunk0 3 j
    · change ((d3.factors.yy)[64+j.val]?.getD 0)=fastY 4 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_0[64+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (64+j.val) hi)
        _ = _ := yChunk0 4 j
    · change ((d3.factors.yy)[80+j.val]?.getD 0)=fastY 5 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_0[80+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (80+j.val) hi)
        _ = _ := yChunk0 5 j
    · change ((d3.factors.yy)[96+j.val]?.getD 0)=fastY 6 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_0[96+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (96+j.val) hi)
        _ = _ := yChunk0 6 j
    · change ((d3.factors.yy)[112+j.val]?.getD 0)=fastY 7 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_0[112+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (112+j.val) hi)
        _ = _ := yChunk0 7 j
    · change ((d3.factors.yy)[128+j.val]?.getD 0)=fastY 8 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_128[j.val]?.getD 0) := by
          rw [show 128+j.val=128+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (j.val) hi)
        _ = _ := yChunk1 0 j
    · change ((d3.factors.yy)[144+j.val]?.getD 0)=fastY 9 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_128[16+j.val]?.getD 0) := by
          rw [show 144+j.val=128+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (16+j.val) hi)
        _ = _ := yChunk1 1 j
    · change ((d3.factors.yy)[160+j.val]?.getD 0)=fastY 10 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_128[32+j.val]?.getD 0) := by
          rw [show 160+j.val=128+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (32+j.val) hi)
        _ = _ := yChunk1 2 j
    · change ((d3.factors.yy)[176+j.val]?.getD 0)=fastY 11 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_128[48+j.val]?.getD 0) := by
          rw [show 176+j.val=128+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (48+j.val) hi)
        _ = _ := yChunk1 3 j
    · change ((d3.factors.yy)[192+j.val]?.getD 0)=fastY 12 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_128[64+j.val]?.getD 0) := by
          rw [show 192+j.val=128+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (64+j.val) hi)
        _ = _ := yChunk1 4 j
    · change ((d3.factors.yy)[208+j.val]?.getD 0)=fastY 13 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_128[80+j.val]?.getD 0) := by
          rw [show 208+j.val=128+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (80+j.val) hi)
        _ = _ := yChunk1 5 j
    · change ((d3.factors.yy)[224+j.val]?.getD 0)=fastY 14 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_128[96+j.val]?.getD 0) := by
          rw [show 224+j.val=128+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (96+j.val) hi)
        _ = _ := yChunk1 6 j
    · change ((d3.factors.yy)[240+j.val]?.getD 0)=fastY 15 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_128[112+j.val]?.getD 0) := by
          rw [show 240+j.val=128+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (112+j.val) hi)
        _ = _ := yChunk1 7 j
    · change ((d3.factors.yy)[256+j.val]?.getD 0)=fastY 16 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_256[j.val]?.getD 0) := by
          rw [show 256+j.val=256+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (j.val) hi)
        _ = _ := yChunk2 0 j
    · change ((d3.factors.yy)[272+j.val]?.getD 0)=fastY 17 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_256[16+j.val]?.getD 0) := by
          rw [show 272+j.val=256+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (16+j.val) hi)
        _ = _ := yChunk2 1 j
    · change ((d3.factors.yy)[288+j.val]?.getD 0)=fastY 18 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_256[32+j.val]?.getD 0) := by
          rw [show 288+j.val=256+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (32+j.val) hi)
        _ = _ := yChunk2 2 j
    · change ((d3.factors.yy)[304+j.val]?.getD 0)=fastY 19 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_256[48+j.val]?.getD 0) := by
          rw [show 304+j.val=256+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (48+j.val) hi)
        _ = _ := yChunk2 3 j
    · change ((d3.factors.yy)[320+j.val]?.getD 0)=fastY 20 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_256[64+j.val]?.getD 0) := by
          rw [show 320+j.val=256+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (64+j.val) hi)
        _ = _ := yChunk2 4 j
    · change ((d3.factors.yy)[336+j.val]?.getD 0)=fastY 21 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_256[80+j.val]?.getD 0) := by
          rw [show 336+j.val=256+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (80+j.val) hi)
        _ = _ := yChunk2 5 j
    · change ((d3.factors.yy)[352+j.val]?.getD 0)=fastY 22 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_256[96+j.val]?.getD 0) := by
          rw [show 352+j.val=256+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (96+j.val) hi)
        _ = _ := yChunk2 6 j
    · change ((d3.factors.yy)[368+j.val]?.getD 0)=fastY 23 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_256[112+j.val]?.getD 0) := by
          rw [show 368+j.val=256+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (112+j.val) hi)
        _ = _ := yChunk2 7 j
    · change ((d3.factors.yy)[384+j.val]?.getD 0)=fastY 24 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_384[j.val]?.getD 0) := by
          rw [show 384+j.val=384+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (j.val) hi)
        _ = _ := yChunk3 0 j
    · change ((d3.factors.yy)[400+j.val]?.getD 0)=fastY 25 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_384[16+j.val]?.getD 0) := by
          rw [show 400+j.val=384+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (16+j.val) hi)
        _ = _ := yChunk3 1 j
    · change ((d3.factors.yy)[416+j.val]?.getD 0)=fastY 26 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_384[32+j.val]?.getD 0) := by
          rw [show 416+j.val=384+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (32+j.val) hi)
        _ = _ := yChunk3 2 j
    · change ((d3.factors.yy)[432+j.val]?.getD 0)=fastY 27 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_384[48+j.val]?.getD 0) := by
          rw [show 432+j.val=384+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (48+j.val) hi)
        _ = _ := yChunk3 3 j
    · change ((d3.factors.yy)[448+j.val]?.getD 0)=fastY 28 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_384[64+j.val]?.getD 0) := by
          rw [show 448+j.val=384+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (64+j.val) hi)
        _ = _ := yChunk3 4 j
    · change ((d3.factors.yy)[464+j.val]?.getD 0)=fastY 29 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_384[80+j.val]?.getD 0) := by
          rw [show 464+j.val=384+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (80+j.val) hi)
        _ = _ := yChunk3 5 j
    · change ((d3.factors.yy)[480+j.val]?.getD 0)=fastY 30 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_384[96+j.val]?.getD 0) := by
          rw [show 480+j.val=384+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (96+j.val) hi)
        _ = _ := yChunk3 6 j
    · change ((d3.factors.yy)[496+j.val]?.getD 0)=fastY 31 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_384[112+j.val]?.getD 0) := by
          rw [show 496+j.val=384+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (112+j.val) hi)
        _ = _ := yChunk3 7 j
    · change ((d3.factors.yy)[512+j.val]?.getD 0)=fastY 32 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_512[j.val]?.getD 0) := by
          rw [show 512+j.val=512+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (j.val) hi)
        _ = _ := yChunk4 0 j
    · change ((d3.factors.yy)[528+j.val]?.getD 0)=fastY 33 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_512[16+j.val]?.getD 0) := by
          rw [show 528+j.val=512+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (16+j.val) hi)
        _ = _ := yChunk4 1 j
    · change ((d3.factors.yy)[544+j.val]?.getD 0)=fastY 34 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_512[32+j.val]?.getD 0) := by
          rw [show 544+j.val=512+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (32+j.val) hi)
        _ = _ := yChunk4 2 j
    · change ((d3.factors.yy)[560+j.val]?.getD 0)=fastY 35 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_512[48+j.val]?.getD 0) := by
          rw [show 560+j.val=512+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (48+j.val) hi)
        _ = _ := yChunk4 3 j
    · change ((d3.factors.yy)[576+j.val]?.getD 0)=fastY 36 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_512[64+j.val]?.getD 0) := by
          rw [show 576+j.val=512+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (64+j.val) hi)
        _ = _ := yChunk4 4 j
    · change ((d3.factors.yy)[592+j.val]?.getD 0)=fastY 37 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_512[80+j.val]?.getD 0) := by
          rw [show 592+j.val=512+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (80+j.val) hi)
        _ = _ := yChunk4 5 j
    · change ((d3.factors.yy)[608+j.val]?.getD 0)=fastY 38 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_512[96+j.val]?.getD 0) := by
          rw [show 608+j.val=512+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (96+j.val) hi)
        _ = _ := yChunk4 6 j
    · change ((d3.factors.yy)[624+j.val]?.getD 0)=fastY 39 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_512[112+j.val]?.getD 0) := by
          rw [show 624+j.val=512+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (112+j.val) hi)
        _ = _ := yChunk4 7 j
    · change ((d3.factors.yy)[640+j.val]?.getD 0)=fastY 40 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_640[j.val]?.getD 0) := by
          rw [show 640+j.val=640+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (j.val) hi)
        _ = _ := yChunk5 0 j
    · change ((d3.factors.yy)[656+j.val]?.getD 0)=fastY 41 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_640[16+j.val]?.getD 0) := by
          rw [show 656+j.val=640+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (16+j.val) hi)
        _ = _ := yChunk5 1 j
    · change ((d3.factors.yy)[672+j.val]?.getD 0)=fastY 42 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_640[32+j.val]?.getD 0) := by
          rw [show 672+j.val=640+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (32+j.val) hi)
        _ = _ := yChunk5 2 j
    · change ((d3.factors.yy)[688+j.val]?.getD 0)=fastY 43 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_640[48+j.val]?.getD 0) := by
          rw [show 688+j.val=640+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (48+j.val) hi)
        _ = _ := yChunk5 3 j
    · change ((d3.factors.yy)[704+j.val]?.getD 0)=fastY 44 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_640[64+j.val]?.getD 0) := by
          rw [show 704+j.val=640+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (64+j.val) hi)
        _ = _ := yChunk5 4 j
    · change ((d3.factors.yy)[720+j.val]?.getD 0)=fastY 45 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_640[80+j.val]?.getD 0) := by
          rw [show 720+j.val=640+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (80+j.val) hi)
        _ = _ := yChunk5 5 j
    · change ((d3.factors.yy)[736+j.val]?.getD 0)=fastY 46 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_640[96+j.val]?.getD 0) := by
          rw [show 736+j.val=640+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (96+j.val) hi)
        _ = _ := yChunk5 6 j
    · change ((d3.factors.yy)[752+j.val]?.getD 0)=fastY 47 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_640[112+j.val]?.getD 0) := by
          rw [show 752+j.val=640+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (112+j.val) hi)
        _ = _ := yChunk5 7 j
    · change ((d3.factors.yy)[768+j.val]?.getD 0)=fastY 48 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_768[j.val]?.getD 0) := by
          rw [show 768+j.val=768+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (j.val) hi)
        _ = _ := yChunk6 0 j
    · change ((d3.factors.yy)[784+j.val]?.getD 0)=fastY 49 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_768[16+j.val]?.getD 0) := by
          rw [show 784+j.val=768+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (16+j.val) hi)
        _ = _ := yChunk6 1 j
    · change ((d3.factors.yy)[800+j.val]?.getD 0)=fastY 50 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_768[32+j.val]?.getD 0) := by
          rw [show 800+j.val=768+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (32+j.val) hi)
        _ = _ := yChunk6 2 j
    · change ((d3.factors.yy)[816+j.val]?.getD 0)=fastY 51 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_768[48+j.val]?.getD 0) := by
          rw [show 816+j.val=768+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (48+j.val) hi)
        _ = _ := yChunk6 3 j
    · change ((d3.factors.yy)[832+j.val]?.getD 0)=fastY 52 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_768[64+j.val]?.getD 0) := by
          rw [show 832+j.val=768+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (64+j.val) hi)
        _ = _ := yChunk6 4 j
    · change ((d3.factors.yy)[848+j.val]?.getD 0)=fastY 53 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_768[80+j.val]?.getD 0) := by
          rw [show 848+j.val=768+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (80+j.val) hi)
        _ = _ := yChunk6 5 j
    · change ((d3.factors.yy)[864+j.val]?.getD 0)=fastY 54 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_768[96+j.val]?.getD 0) := by
          rw [show 864+j.val=768+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (96+j.val) hi)
        _ = _ := yChunk6 6 j
    · change ((d3.factors.yy)[880+j.val]?.getD 0)=fastY 55 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_768[112+j.val]?.getD 0) := by
          rw [show 880+j.val=768+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (112+j.val) hi)
        _ = _ := yChunk6 7 j
    · change ((d3.factors.yy)[896+j.val]?.getD 0)=fastY 56 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_896[j.val]?.getD 0) := by
          rw [show 896+j.val=896+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (j.val) hi)
        _ = _ := yChunk7 0 j
    · change ((d3.factors.yy)[912+j.val]?.getD 0)=fastY 57 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_896[16+j.val]?.getD 0) := by
          rw [show 912+j.val=896+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (16+j.val) hi)
        _ = _ := yChunk7 1 j
    · change ((d3.factors.yy)[928+j.val]?.getD 0)=fastY 58 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_896[32+j.val]?.getD 0) := by
          rw [show 928+j.val=896+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (32+j.val) hi)
        _ = _ := yChunk7 2 j
    · change ((d3.factors.yy)[944+j.val]?.getD 0)=fastY 59 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_896[48+j.val]?.getD 0) := by
          rw [show 944+j.val=896+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (48+j.val) hi)
        _ = _ := yChunk7 3 j
    · change ((d3.factors.yy)[960+j.val]?.getD 0)=fastY 60 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_896[64+j.val]?.getD 0) := by
          rw [show 960+j.val=896+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (64+j.val) hi)
        _ = _ := yChunk7 4 j
    · change ((d3.factors.yy)[976+j.val]?.getD 0)=fastY 61 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_896[80+j.val]?.getD 0) := by
          rw [show 976+j.val=896+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (80+j.val) hi)
        _ = _ := yChunk7 5 j
    · change ((d3.factors.yy)[992+j.val]?.getD 0)=fastY 62 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_896[96+j.val]?.getD 0) := by
          rw [show 992+j.val=896+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (96+j.val) hi)
        _ = _ := yChunk7 6 j
    · change ((d3.factors.yy)[1008+j.val]?.getD 0)=fastY 63 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_896[112+j.val]?.getD 0) := by
          rw [show 1008+j.val=896+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (112+j.val) hi)
        _ = _ := yChunk7 7 j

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zChunk0 (u : Fin 8) :
    ∀ j : Fin 16, (zz_0[16*u.val+j.val]?.getD 0) =
      fastZ ⟨0+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem zLookup1 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[128+i]? = zz_128[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_0 ++ zz_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_2]; omega)
    _ = (zz_128)[i]? := by
      rw [Array.getElem?_append_right (by rw [zSize0_1]; omega),zSize0_1,
        show (128+i)-128=i by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zChunk1 (u : Fin 8) :
    ∀ j : Fin 16, (zz_128[16*u.val+j.val]?.getD 0) =
      fastZ ⟨8+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem zLookup2 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[256+i]? = zz_256[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[i]? := by
      rw [Array.getElem?_append_right (by rw [zSize0_2]; omega),zSize0_2,
        show (256+i)-256=i by omega]
    _ = (zz_256)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize2_1]; omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zChunk2 (u : Fin 8) :
    ∀ j : Fin 16, (zz_256[16*u.val+j.val]?.getD 0) =
      fastZ ⟨16+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem zLookup3 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[384+i]? = zz_384[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[128+i]? := by
      rw [Array.getElem?_append_right (by rw [zSize0_2]; omega),zSize0_2,
        show (384+i)-256=128+i by omega]
    _ = (zz_384)[i]? := by
      rw [Array.getElem?_append_right (by rw [zSize2_1]; omega),zSize2_1,
        show (128+i)-128=i by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zChunk3 (u : Fin 8) :
    ∀ j : Fin 16, (zz_384[16*u.val+j.val]?.getD 0) =
      fastZ ⟨24+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem zLookup4 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[512+i]? = zz_512[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[i]? := by
      rw [Array.getElem?_append_right (by rw [zSize0_4]; omega),zSize0_4,
        show (512+i)-512=i by omega]
    _ = ((zz_512 ++ zz_640))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_512)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_1]; omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zChunk4 (u : Fin 8) :
    ∀ j : Fin 16, (zz_512[16*u.val+j.val]?.getD 0) =
      fastZ ⟨32+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem zLookup5 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[640+i]? = zz_640[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[128+i]? := by
      rw [Array.getElem?_append_right (by rw [zSize0_4]; omega),zSize0_4,
        show (640+i)-512=128+i by omega]
    _ = ((zz_512 ++ zz_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_640)[i]? := by
      rw [Array.getElem?_append_right (by rw [zSize4_1]; omega),zSize4_1,
        show (128+i)-128=i by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zChunk5 (u : Fin 8) :
    ∀ j : Fin 16, (zz_640[16*u.val+j.val]?.getD 0) =
      fastZ ⟨40+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem zLookup6 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[768+i]? = zz_768[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[256+i]? := by
      rw [Array.getElem?_append_right (by rw [zSize0_4]; omega),zSize0_4,
        show (768+i)-512=256+i by omega]
    _ = ((zz_768 ++ zz_896))[i]? := by
      rw [Array.getElem?_append_right (by rw [zSize4_2]; omega),zSize4_2,
        show (256+i)-256=i by omega]
    _ = (zz_768)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize6_1]; omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zChunk6 (u : Fin 8) :
    ∀ j : Fin 16, (zz_768[16*u.val+j.val]?.getD 0) =
      fastZ ⟨48+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem zLookup7 (i : ℕ) (hi : i < 128) :
    (d3.factors.zz)[896+i]? = zz_896[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[384+i]? := by
      rw [Array.getElem?_append_right (by rw [zSize0_4]; omega),zSize0_4,
        show (896+i)-512=384+i by omega]
    _ = ((zz_768 ++ zz_896))[128+i]? := by
      rw [Array.getElem?_append_right (by rw [zSize4_2]; omega),zSize4_2,
        show (384+i)-256=128+i by omega]
    _ = (zz_896)[i]? := by
      rw [Array.getElem?_append_right (by rw [zSize6_1]; omega),zSize6_1,
        show (128+i)-128=i by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zChunk7 (u : Fin 8) :
    ∀ j : Fin 16, (zz_896[16*u.val+j.val]?.getD 0) =
      fastZ ⟨56+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem zFlat : flat fastZ=d3.factors.zz := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact zSize0_8
  · intro t j
    fin_cases t
    · change ((d3.factors.zz)[j.val]?.getD 0)=fastZ 0 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_0[j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (j.val) hi)
        _ = _ := zChunk0 0 j
    · change ((d3.factors.zz)[16+j.val]?.getD 0)=fastZ 1 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_0[16+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (16+j.val) hi)
        _ = _ := zChunk0 1 j
    · change ((d3.factors.zz)[32+j.val]?.getD 0)=fastZ 2 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_0[32+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (32+j.val) hi)
        _ = _ := zChunk0 2 j
    · change ((d3.factors.zz)[48+j.val]?.getD 0)=fastZ 3 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_0[48+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (48+j.val) hi)
        _ = _ := zChunk0 3 j
    · change ((d3.factors.zz)[64+j.val]?.getD 0)=fastZ 4 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_0[64+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (64+j.val) hi)
        _ = _ := zChunk0 4 j
    · change ((d3.factors.zz)[80+j.val]?.getD 0)=fastZ 5 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_0[80+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (80+j.val) hi)
        _ = _ := zChunk0 5 j
    · change ((d3.factors.zz)[96+j.val]?.getD 0)=fastZ 6 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_0[96+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (96+j.val) hi)
        _ = _ := zChunk0 6 j
    · change ((d3.factors.zz)[112+j.val]?.getD 0)=fastZ 7 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_0[112+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (112+j.val) hi)
        _ = _ := zChunk0 7 j
    · change ((d3.factors.zz)[128+j.val]?.getD 0)=fastZ 8 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_128[j.val]?.getD 0) := by
          rw [show 128+j.val=128+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (j.val) hi)
        _ = _ := zChunk1 0 j
    · change ((d3.factors.zz)[144+j.val]?.getD 0)=fastZ 9 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_128[16+j.val]?.getD 0) := by
          rw [show 144+j.val=128+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (16+j.val) hi)
        _ = _ := zChunk1 1 j
    · change ((d3.factors.zz)[160+j.val]?.getD 0)=fastZ 10 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_128[32+j.val]?.getD 0) := by
          rw [show 160+j.val=128+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (32+j.val) hi)
        _ = _ := zChunk1 2 j
    · change ((d3.factors.zz)[176+j.val]?.getD 0)=fastZ 11 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_128[48+j.val]?.getD 0) := by
          rw [show 176+j.val=128+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (48+j.val) hi)
        _ = _ := zChunk1 3 j
    · change ((d3.factors.zz)[192+j.val]?.getD 0)=fastZ 12 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_128[64+j.val]?.getD 0) := by
          rw [show 192+j.val=128+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (64+j.val) hi)
        _ = _ := zChunk1 4 j
    · change ((d3.factors.zz)[208+j.val]?.getD 0)=fastZ 13 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_128[80+j.val]?.getD 0) := by
          rw [show 208+j.val=128+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (80+j.val) hi)
        _ = _ := zChunk1 5 j
    · change ((d3.factors.zz)[224+j.val]?.getD 0)=fastZ 14 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_128[96+j.val]?.getD 0) := by
          rw [show 224+j.val=128+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (96+j.val) hi)
        _ = _ := zChunk1 6 j
    · change ((d3.factors.zz)[240+j.val]?.getD 0)=fastZ 15 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_128[112+j.val]?.getD 0) := by
          rw [show 240+j.val=128+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (112+j.val) hi)
        _ = _ := zChunk1 7 j
    · change ((d3.factors.zz)[256+j.val]?.getD 0)=fastZ 16 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_256[j.val]?.getD 0) := by
          rw [show 256+j.val=256+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (j.val) hi)
        _ = _ := zChunk2 0 j
    · change ((d3.factors.zz)[272+j.val]?.getD 0)=fastZ 17 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_256[16+j.val]?.getD 0) := by
          rw [show 272+j.val=256+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (16+j.val) hi)
        _ = _ := zChunk2 1 j
    · change ((d3.factors.zz)[288+j.val]?.getD 0)=fastZ 18 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_256[32+j.val]?.getD 0) := by
          rw [show 288+j.val=256+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (32+j.val) hi)
        _ = _ := zChunk2 2 j
    · change ((d3.factors.zz)[304+j.val]?.getD 0)=fastZ 19 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_256[48+j.val]?.getD 0) := by
          rw [show 304+j.val=256+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (48+j.val) hi)
        _ = _ := zChunk2 3 j
    · change ((d3.factors.zz)[320+j.val]?.getD 0)=fastZ 20 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_256[64+j.val]?.getD 0) := by
          rw [show 320+j.val=256+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (64+j.val) hi)
        _ = _ := zChunk2 4 j
    · change ((d3.factors.zz)[336+j.val]?.getD 0)=fastZ 21 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_256[80+j.val]?.getD 0) := by
          rw [show 336+j.val=256+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (80+j.val) hi)
        _ = _ := zChunk2 5 j
    · change ((d3.factors.zz)[352+j.val]?.getD 0)=fastZ 22 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_256[96+j.val]?.getD 0) := by
          rw [show 352+j.val=256+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (96+j.val) hi)
        _ = _ := zChunk2 6 j
    · change ((d3.factors.zz)[368+j.val]?.getD 0)=fastZ 23 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_256[112+j.val]?.getD 0) := by
          rw [show 368+j.val=256+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (112+j.val) hi)
        _ = _ := zChunk2 7 j
    · change ((d3.factors.zz)[384+j.val]?.getD 0)=fastZ 24 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_384[j.val]?.getD 0) := by
          rw [show 384+j.val=384+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (j.val) hi)
        _ = _ := zChunk3 0 j
    · change ((d3.factors.zz)[400+j.val]?.getD 0)=fastZ 25 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_384[16+j.val]?.getD 0) := by
          rw [show 400+j.val=384+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (16+j.val) hi)
        _ = _ := zChunk3 1 j
    · change ((d3.factors.zz)[416+j.val]?.getD 0)=fastZ 26 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_384[32+j.val]?.getD 0) := by
          rw [show 416+j.val=384+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (32+j.val) hi)
        _ = _ := zChunk3 2 j
    · change ((d3.factors.zz)[432+j.val]?.getD 0)=fastZ 27 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_384[48+j.val]?.getD 0) := by
          rw [show 432+j.val=384+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (48+j.val) hi)
        _ = _ := zChunk3 3 j
    · change ((d3.factors.zz)[448+j.val]?.getD 0)=fastZ 28 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_384[64+j.val]?.getD 0) := by
          rw [show 448+j.val=384+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (64+j.val) hi)
        _ = _ := zChunk3 4 j
    · change ((d3.factors.zz)[464+j.val]?.getD 0)=fastZ 29 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_384[80+j.val]?.getD 0) := by
          rw [show 464+j.val=384+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (80+j.val) hi)
        _ = _ := zChunk3 5 j
    · change ((d3.factors.zz)[480+j.val]?.getD 0)=fastZ 30 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_384[96+j.val]?.getD 0) := by
          rw [show 480+j.val=384+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (96+j.val) hi)
        _ = _ := zChunk3 6 j
    · change ((d3.factors.zz)[496+j.val]?.getD 0)=fastZ 31 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_384[112+j.val]?.getD 0) := by
          rw [show 496+j.val=384+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (112+j.val) hi)
        _ = _ := zChunk3 7 j
    · change ((d3.factors.zz)[512+j.val]?.getD 0)=fastZ 32 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_512[j.val]?.getD 0) := by
          rw [show 512+j.val=512+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (j.val) hi)
        _ = _ := zChunk4 0 j
    · change ((d3.factors.zz)[528+j.val]?.getD 0)=fastZ 33 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_512[16+j.val]?.getD 0) := by
          rw [show 528+j.val=512+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (16+j.val) hi)
        _ = _ := zChunk4 1 j
    · change ((d3.factors.zz)[544+j.val]?.getD 0)=fastZ 34 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_512[32+j.val]?.getD 0) := by
          rw [show 544+j.val=512+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (32+j.val) hi)
        _ = _ := zChunk4 2 j
    · change ((d3.factors.zz)[560+j.val]?.getD 0)=fastZ 35 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_512[48+j.val]?.getD 0) := by
          rw [show 560+j.val=512+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (48+j.val) hi)
        _ = _ := zChunk4 3 j
    · change ((d3.factors.zz)[576+j.val]?.getD 0)=fastZ 36 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_512[64+j.val]?.getD 0) := by
          rw [show 576+j.val=512+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (64+j.val) hi)
        _ = _ := zChunk4 4 j
    · change ((d3.factors.zz)[592+j.val]?.getD 0)=fastZ 37 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_512[80+j.val]?.getD 0) := by
          rw [show 592+j.val=512+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (80+j.val) hi)
        _ = _ := zChunk4 5 j
    · change ((d3.factors.zz)[608+j.val]?.getD 0)=fastZ 38 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_512[96+j.val]?.getD 0) := by
          rw [show 608+j.val=512+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (96+j.val) hi)
        _ = _ := zChunk4 6 j
    · change ((d3.factors.zz)[624+j.val]?.getD 0)=fastZ 39 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_512[112+j.val]?.getD 0) := by
          rw [show 624+j.val=512+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (112+j.val) hi)
        _ = _ := zChunk4 7 j
    · change ((d3.factors.zz)[640+j.val]?.getD 0)=fastZ 40 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_640[j.val]?.getD 0) := by
          rw [show 640+j.val=640+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (j.val) hi)
        _ = _ := zChunk5 0 j
    · change ((d3.factors.zz)[656+j.val]?.getD 0)=fastZ 41 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_640[16+j.val]?.getD 0) := by
          rw [show 656+j.val=640+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (16+j.val) hi)
        _ = _ := zChunk5 1 j
    · change ((d3.factors.zz)[672+j.val]?.getD 0)=fastZ 42 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_640[32+j.val]?.getD 0) := by
          rw [show 672+j.val=640+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (32+j.val) hi)
        _ = _ := zChunk5 2 j
    · change ((d3.factors.zz)[688+j.val]?.getD 0)=fastZ 43 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_640[48+j.val]?.getD 0) := by
          rw [show 688+j.val=640+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (48+j.val) hi)
        _ = _ := zChunk5 3 j
    · change ((d3.factors.zz)[704+j.val]?.getD 0)=fastZ 44 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_640[64+j.val]?.getD 0) := by
          rw [show 704+j.val=640+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (64+j.val) hi)
        _ = _ := zChunk5 4 j
    · change ((d3.factors.zz)[720+j.val]?.getD 0)=fastZ 45 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_640[80+j.val]?.getD 0) := by
          rw [show 720+j.val=640+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (80+j.val) hi)
        _ = _ := zChunk5 5 j
    · change ((d3.factors.zz)[736+j.val]?.getD 0)=fastZ 46 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_640[96+j.val]?.getD 0) := by
          rw [show 736+j.val=640+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (96+j.val) hi)
        _ = _ := zChunk5 6 j
    · change ((d3.factors.zz)[752+j.val]?.getD 0)=fastZ 47 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_640[112+j.val]?.getD 0) := by
          rw [show 752+j.val=640+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (112+j.val) hi)
        _ = _ := zChunk5 7 j
    · change ((d3.factors.zz)[768+j.val]?.getD 0)=fastZ 48 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_768[j.val]?.getD 0) := by
          rw [show 768+j.val=768+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (j.val) hi)
        _ = _ := zChunk6 0 j
    · change ((d3.factors.zz)[784+j.val]?.getD 0)=fastZ 49 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_768[16+j.val]?.getD 0) := by
          rw [show 784+j.val=768+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (16+j.val) hi)
        _ = _ := zChunk6 1 j
    · change ((d3.factors.zz)[800+j.val]?.getD 0)=fastZ 50 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_768[32+j.val]?.getD 0) := by
          rw [show 800+j.val=768+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (32+j.val) hi)
        _ = _ := zChunk6 2 j
    · change ((d3.factors.zz)[816+j.val]?.getD 0)=fastZ 51 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_768[48+j.val]?.getD 0) := by
          rw [show 816+j.val=768+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (48+j.val) hi)
        _ = _ := zChunk6 3 j
    · change ((d3.factors.zz)[832+j.val]?.getD 0)=fastZ 52 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_768[64+j.val]?.getD 0) := by
          rw [show 832+j.val=768+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (64+j.val) hi)
        _ = _ := zChunk6 4 j
    · change ((d3.factors.zz)[848+j.val]?.getD 0)=fastZ 53 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_768[80+j.val]?.getD 0) := by
          rw [show 848+j.val=768+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (80+j.val) hi)
        _ = _ := zChunk6 5 j
    · change ((d3.factors.zz)[864+j.val]?.getD 0)=fastZ 54 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_768[96+j.val]?.getD 0) := by
          rw [show 864+j.val=768+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (96+j.val) hi)
        _ = _ := zChunk6 6 j
    · change ((d3.factors.zz)[880+j.val]?.getD 0)=fastZ 55 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_768[112+j.val]?.getD 0) := by
          rw [show 880+j.val=768+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (112+j.val) hi)
        _ = _ := zChunk6 7 j
    · change ((d3.factors.zz)[896+j.val]?.getD 0)=fastZ 56 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_896[j.val]?.getD 0) := by
          rw [show 896+j.val=896+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (j.val) hi)
        _ = _ := zChunk7 0 j
    · change ((d3.factors.zz)[912+j.val]?.getD 0)=fastZ 57 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_896[16+j.val]?.getD 0) := by
          rw [show 912+j.val=896+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (16+j.val) hi)
        _ = _ := zChunk7 1 j
    · change ((d3.factors.zz)[928+j.val]?.getD 0)=fastZ 58 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_896[32+j.val]?.getD 0) := by
          rw [show 928+j.val=896+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (32+j.val) hi)
        _ = _ := zChunk7 2 j
    · change ((d3.factors.zz)[944+j.val]?.getD 0)=fastZ 59 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_896[48+j.val]?.getD 0) := by
          rw [show 944+j.val=896+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (48+j.val) hi)
        _ = _ := zChunk7 3 j
    · change ((d3.factors.zz)[960+j.val]?.getD 0)=fastZ 60 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_896[64+j.val]?.getD 0) := by
          rw [show 960+j.val=896+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (64+j.val) hi)
        _ = _ := zChunk7 4 j
    · change ((d3.factors.zz)[976+j.val]?.getD 0)=fastZ 61 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_896[80+j.val]?.getD 0) := by
          rw [show 976+j.val=896+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (80+j.val) hi)
        _ = _ := zChunk7 5 j
    · change ((d3.factors.zz)[992+j.val]?.getD 0)=fastZ 62 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_896[96+j.val]?.getD 0) := by
          rw [show 992+j.val=896+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (96+j.val) hi)
        _ = _ := zChunk7 6 j
    · change ((d3.factors.zz)[1008+j.val]?.getD 0)=fastZ 63 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_896[112+j.val]?.getD 0) := by
          rw [show 1008+j.val=896+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (112+j.val) hi)
        _ = _ := zChunk7 7 j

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
