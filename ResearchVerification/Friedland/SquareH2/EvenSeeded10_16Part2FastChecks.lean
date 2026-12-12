import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16FastLayout
import ResearchVerification.Friedland.SquareH2.ReducedFactorLookupTransport
import ResearchVerification.Friedland.SquareH2.PackedChunkedRows1009
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2PackedData

/-! Same retained matrix, re-encoded once. Every row equality still
checks the original coefficient expression in bounded coordinate groups. -/
namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009
open EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

private def fastYRows : Array ℕ := #[
700512970038924086357002179764617993780882583746,
319938568263690864401451140700839636284053049382,
500789254140174345557458119907036515964000338606,
404954669635192195323504818912882664926548480686,
842382385958549130698736919775520991322106585183,
1087705227745455793277107319559162202209508709081,
816350879788726901180299950446045810387650010199,
752882654199568359553419574085968693384240648332,
118247637908577533956187929997619387007031266246,
114005545757493726377905444783295651913317801077,
550527286484851611299630575025876835529713612269,
392309725943151152022837139325159667435847155530,
441370896374789709075393910245748407935468003948,
455790813258290190495016367334164336240460886121,
508880620039565584817671592772738518550741162016,
2221883283298328764014730764105868913746382004,
309080153815946154790591452430528730609502581058,
1020955363336927400847535575790093912818142774572,
520486218090009588016398221779096290300735175833,
423403524070404830476303227946070009630211273030,
1083483665906531540842438790902837404504056425464,
832639259360758413831426846112250521530579164741,
356690104485167241763352652615686118739196015447,
254451155495187554566954905171313797156314837365,
665896703141521580320314946248680959119406650621,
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
1049877699103616436055683297628676431697040636299,
20053548417085382080561310539108366736451213405,
754454569754035882724699905010514631041403776461,
679550826255779014226946902740495239594767878070,
113936043682147169706938441277454632840772400561,
985913828685502097227282317138858416948816531075,
982335153919862761296777539414616444172771771050,
157518245798517215044941731469751787520890842071,
553789041263069297999993251773828211831416600372,
881417821251934659180682250149645913023418679141,
1109673986117725581399896352195570408093254120480,
815692235348290934808931426337054414675486239977,
792654123232264854088298662492885771498024364338,
959743954736578509071733272127702986642366566061,
85974042518884225284229403564417692718211495845,
558412272399804799259837610994976417294855968234,
259924453717349343806842834111341468118383624065,
1062169531496666607840649036572102685118191918522,
660525647271227076042923242656456825585088974151,
253033114342374385417071684420805948513936475421,
808670411796860618579028446363368393532853312153,
817635242860226098250503123548134784213012751812,
265656645242986658543818249023708746535281221074,
516692992292226369010423312139644746627505488918,
475096603256717118895516265399156111418346753873,
776132479526610942123920375831797361354037973892
]
private def fastZRows : Array ℕ := #[
459907353676211293014249382429790509146440290300,
620145322390125534585523928830454001375501238157,
386745107212865059149772614630193755845184994532,
429361404273765424746968563201654625045570638055,
524278909416026927805495051953835976124011800688,
1119108196673321734392176041775764253591946260512,
442191707167450413759943201729985152608588318600,
1134256571784461122365508006154827786617300969979,
285584321009815295466173583444084595082118428615,
85129580669007413139637167504537941271594240903,
1042909987285845046496824002328761052127544932065,
420209904987286845467959033507816505888088980347,
1050826292340824328537604653409073366528800302942,
817542296115900196813275596939529268614882341394,
234641398529120841684583268938981265556340651774,
935004738147970264887281097369041391122912648533,
35847975594427297386503852632547144892598046931,
429297469396426696943126838366517550950082866054,
56883179593963679042847064699411781546982823055,
549704627380983908286170295881589895389137181583,
529866407608566646373822411367640498674973362759,
533401090624280171584010792347505328404626227211,
577236804300423191224752700177999136353319983630,
39195316188606022833821621593286132989936697463,
549111210550638824194758958300317703624056142456,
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
727433669489782406294978440667423264019472064503,
733083205721117141535250782109639715374235927066,
136988523799329935036550764660039915509188014176,
470883417299091205660882542615672508479264698230,
281511591567118718262412181868168767681793366144,
880529073993329993713422755212693505258040089586,
432731260153106311707207925344924221415275954222,
1009859388817190780193297347974211205650362031259,
735530056540701009298017985586730071116825730006,
48126683439862629448793385741141478616440863445,
283984270727054385757499024521398374094067161869,
576604626978892237411354292665165301206816310353,
1073848120698345921998978087957000719900225489161,
1015386498705070087568035880982453912309356059858,
43107754776335034478563127417865051574491467374,
367734204024121513741801621923329666912884124327,
958827203116086560617693075270188455831072420374,
56715669897575814137502084685038225177476774946,
417273305541816444537002326586854367748706446778,
103624563544770945565684426604268839570971382651,
753240613126206897389794563475832338443320640777,
428069157849946834116250288040942833765661293418,
540233542399469136721959294587628130610392751996,
692124310188636144909648688066029992724022957174,
566777954147262022047447081021095085494999825015,
376399588100330969195412914851097945279935425662
]
private def fastY : Fin 64 → Fin 16 → ℤ := packedFactor fastYRows
private def fastZ : Fin 64 → Fin 16 → ℤ := packedFactor fastZRows
private def fastData : ReducedData :=
  ⟨⟨rx_0,sx_0,#[],#[],columns_0,pivots_0⟩,own_0,coords_0⟩

def fastA : Matrix (Fin 114) (Fin 114) ℤ :=
  fastMinor literalLayout fastData 2 (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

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
    (d2.factors.yy)[i]? = yy_0[i]? := by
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
    (d2.factors.yy)[128+i]? = yy_128[i]? := by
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
    (d2.factors.yy)[256+i]? = yy_256[i]? := by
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
    (d2.factors.yy)[384+i]? = yy_384[i]? := by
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
    (d2.factors.yy)[512+i]? = yy_512[i]? := by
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
    (d2.factors.yy)[640+i]? = yy_640[i]? := by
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
    (d2.factors.yy)[768+i]? = yy_768[i]? := by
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
    (d2.factors.yy)[896+i]? = yy_896[i]? := by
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

private theorem yFlat : flat fastY=d2.factors.yy := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact ySize0_8
  · intro t j
    fin_cases t
    · change ((d2.factors.yy)[j.val]?.getD 0)=fastY 0 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_0[j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (j.val) hi)
        _ = _ := yChunk0 0 j
    · change ((d2.factors.yy)[16+j.val]?.getD 0)=fastY 1 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_0[16+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (16+j.val) hi)
        _ = _ := yChunk0 1 j
    · change ((d2.factors.yy)[32+j.val]?.getD 0)=fastY 2 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_0[32+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (32+j.val) hi)
        _ = _ := yChunk0 2 j
    · change ((d2.factors.yy)[48+j.val]?.getD 0)=fastY 3 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_0[48+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (48+j.val) hi)
        _ = _ := yChunk0 3 j
    · change ((d2.factors.yy)[64+j.val]?.getD 0)=fastY 4 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_0[64+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (64+j.val) hi)
        _ = _ := yChunk0 4 j
    · change ((d2.factors.yy)[80+j.val]?.getD 0)=fastY 5 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_0[80+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (80+j.val) hi)
        _ = _ := yChunk0 5 j
    · change ((d2.factors.yy)[96+j.val]?.getD 0)=fastY 6 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_0[96+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (96+j.val) hi)
        _ = _ := yChunk0 6 j
    · change ((d2.factors.yy)[112+j.val]?.getD 0)=fastY 7 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_0[112+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (112+j.val) hi)
        _ = _ := yChunk0 7 j
    · change ((d2.factors.yy)[128+j.val]?.getD 0)=fastY 8 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_128[j.val]?.getD 0) := by
          rw [show 128+j.val=128+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (j.val) hi)
        _ = _ := yChunk1 0 j
    · change ((d2.factors.yy)[144+j.val]?.getD 0)=fastY 9 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_128[16+j.val]?.getD 0) := by
          rw [show 144+j.val=128+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (16+j.val) hi)
        _ = _ := yChunk1 1 j
    · change ((d2.factors.yy)[160+j.val]?.getD 0)=fastY 10 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_128[32+j.val]?.getD 0) := by
          rw [show 160+j.val=128+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (32+j.val) hi)
        _ = _ := yChunk1 2 j
    · change ((d2.factors.yy)[176+j.val]?.getD 0)=fastY 11 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_128[48+j.val]?.getD 0) := by
          rw [show 176+j.val=128+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (48+j.val) hi)
        _ = _ := yChunk1 3 j
    · change ((d2.factors.yy)[192+j.val]?.getD 0)=fastY 12 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_128[64+j.val]?.getD 0) := by
          rw [show 192+j.val=128+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (64+j.val) hi)
        _ = _ := yChunk1 4 j
    · change ((d2.factors.yy)[208+j.val]?.getD 0)=fastY 13 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_128[80+j.val]?.getD 0) := by
          rw [show 208+j.val=128+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (80+j.val) hi)
        _ = _ := yChunk1 5 j
    · change ((d2.factors.yy)[224+j.val]?.getD 0)=fastY 14 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_128[96+j.val]?.getD 0) := by
          rw [show 224+j.val=128+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (96+j.val) hi)
        _ = _ := yChunk1 6 j
    · change ((d2.factors.yy)[240+j.val]?.getD 0)=fastY 15 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_128[112+j.val]?.getD 0) := by
          rw [show 240+j.val=128+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (112+j.val) hi)
        _ = _ := yChunk1 7 j
    · change ((d2.factors.yy)[256+j.val]?.getD 0)=fastY 16 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_256[j.val]?.getD 0) := by
          rw [show 256+j.val=256+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (j.val) hi)
        _ = _ := yChunk2 0 j
    · change ((d2.factors.yy)[272+j.val]?.getD 0)=fastY 17 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_256[16+j.val]?.getD 0) := by
          rw [show 272+j.val=256+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (16+j.val) hi)
        _ = _ := yChunk2 1 j
    · change ((d2.factors.yy)[288+j.val]?.getD 0)=fastY 18 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_256[32+j.val]?.getD 0) := by
          rw [show 288+j.val=256+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (32+j.val) hi)
        _ = _ := yChunk2 2 j
    · change ((d2.factors.yy)[304+j.val]?.getD 0)=fastY 19 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_256[48+j.val]?.getD 0) := by
          rw [show 304+j.val=256+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (48+j.val) hi)
        _ = _ := yChunk2 3 j
    · change ((d2.factors.yy)[320+j.val]?.getD 0)=fastY 20 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_256[64+j.val]?.getD 0) := by
          rw [show 320+j.val=256+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (64+j.val) hi)
        _ = _ := yChunk2 4 j
    · change ((d2.factors.yy)[336+j.val]?.getD 0)=fastY 21 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_256[80+j.val]?.getD 0) := by
          rw [show 336+j.val=256+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (80+j.val) hi)
        _ = _ := yChunk2 5 j
    · change ((d2.factors.yy)[352+j.val]?.getD 0)=fastY 22 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_256[96+j.val]?.getD 0) := by
          rw [show 352+j.val=256+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (96+j.val) hi)
        _ = _ := yChunk2 6 j
    · change ((d2.factors.yy)[368+j.val]?.getD 0)=fastY 23 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_256[112+j.val]?.getD 0) := by
          rw [show 368+j.val=256+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (112+j.val) hi)
        _ = _ := yChunk2 7 j
    · change ((d2.factors.yy)[384+j.val]?.getD 0)=fastY 24 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_384[j.val]?.getD 0) := by
          rw [show 384+j.val=384+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (j.val) hi)
        _ = _ := yChunk3 0 j
    · change ((d2.factors.yy)[400+j.val]?.getD 0)=fastY 25 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_384[16+j.val]?.getD 0) := by
          rw [show 400+j.val=384+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (16+j.val) hi)
        _ = _ := yChunk3 1 j
    · change ((d2.factors.yy)[416+j.val]?.getD 0)=fastY 26 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_384[32+j.val]?.getD 0) := by
          rw [show 416+j.val=384+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (32+j.val) hi)
        _ = _ := yChunk3 2 j
    · change ((d2.factors.yy)[432+j.val]?.getD 0)=fastY 27 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_384[48+j.val]?.getD 0) := by
          rw [show 432+j.val=384+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (48+j.val) hi)
        _ = _ := yChunk3 3 j
    · change ((d2.factors.yy)[448+j.val]?.getD 0)=fastY 28 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_384[64+j.val]?.getD 0) := by
          rw [show 448+j.val=384+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (64+j.val) hi)
        _ = _ := yChunk3 4 j
    · change ((d2.factors.yy)[464+j.val]?.getD 0)=fastY 29 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_384[80+j.val]?.getD 0) := by
          rw [show 464+j.val=384+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (80+j.val) hi)
        _ = _ := yChunk3 5 j
    · change ((d2.factors.yy)[480+j.val]?.getD 0)=fastY 30 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_384[96+j.val]?.getD 0) := by
          rw [show 480+j.val=384+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (96+j.val) hi)
        _ = _ := yChunk3 6 j
    · change ((d2.factors.yy)[496+j.val]?.getD 0)=fastY 31 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_384[112+j.val]?.getD 0) := by
          rw [show 496+j.val=384+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (112+j.val) hi)
        _ = _ := yChunk3 7 j
    · change ((d2.factors.yy)[512+j.val]?.getD 0)=fastY 32 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_512[j.val]?.getD 0) := by
          rw [show 512+j.val=512+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (j.val) hi)
        _ = _ := yChunk4 0 j
    · change ((d2.factors.yy)[528+j.val]?.getD 0)=fastY 33 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_512[16+j.val]?.getD 0) := by
          rw [show 528+j.val=512+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (16+j.val) hi)
        _ = _ := yChunk4 1 j
    · change ((d2.factors.yy)[544+j.val]?.getD 0)=fastY 34 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_512[32+j.val]?.getD 0) := by
          rw [show 544+j.val=512+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (32+j.val) hi)
        _ = _ := yChunk4 2 j
    · change ((d2.factors.yy)[560+j.val]?.getD 0)=fastY 35 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_512[48+j.val]?.getD 0) := by
          rw [show 560+j.val=512+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (48+j.val) hi)
        _ = _ := yChunk4 3 j
    · change ((d2.factors.yy)[576+j.val]?.getD 0)=fastY 36 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_512[64+j.val]?.getD 0) := by
          rw [show 576+j.val=512+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (64+j.val) hi)
        _ = _ := yChunk4 4 j
    · change ((d2.factors.yy)[592+j.val]?.getD 0)=fastY 37 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_512[80+j.val]?.getD 0) := by
          rw [show 592+j.val=512+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (80+j.val) hi)
        _ = _ := yChunk4 5 j
    · change ((d2.factors.yy)[608+j.val]?.getD 0)=fastY 38 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_512[96+j.val]?.getD 0) := by
          rw [show 608+j.val=512+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (96+j.val) hi)
        _ = _ := yChunk4 6 j
    · change ((d2.factors.yy)[624+j.val]?.getD 0)=fastY 39 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_512[112+j.val]?.getD 0) := by
          rw [show 624+j.val=512+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (112+j.val) hi)
        _ = _ := yChunk4 7 j
    · change ((d2.factors.yy)[640+j.val]?.getD 0)=fastY 40 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_640[j.val]?.getD 0) := by
          rw [show 640+j.val=640+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (j.val) hi)
        _ = _ := yChunk5 0 j
    · change ((d2.factors.yy)[656+j.val]?.getD 0)=fastY 41 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_640[16+j.val]?.getD 0) := by
          rw [show 656+j.val=640+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (16+j.val) hi)
        _ = _ := yChunk5 1 j
    · change ((d2.factors.yy)[672+j.val]?.getD 0)=fastY 42 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_640[32+j.val]?.getD 0) := by
          rw [show 672+j.val=640+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (32+j.val) hi)
        _ = _ := yChunk5 2 j
    · change ((d2.factors.yy)[688+j.val]?.getD 0)=fastY 43 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_640[48+j.val]?.getD 0) := by
          rw [show 688+j.val=640+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (48+j.val) hi)
        _ = _ := yChunk5 3 j
    · change ((d2.factors.yy)[704+j.val]?.getD 0)=fastY 44 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_640[64+j.val]?.getD 0) := by
          rw [show 704+j.val=640+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (64+j.val) hi)
        _ = _ := yChunk5 4 j
    · change ((d2.factors.yy)[720+j.val]?.getD 0)=fastY 45 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_640[80+j.val]?.getD 0) := by
          rw [show 720+j.val=640+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (80+j.val) hi)
        _ = _ := yChunk5 5 j
    · change ((d2.factors.yy)[736+j.val]?.getD 0)=fastY 46 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_640[96+j.val]?.getD 0) := by
          rw [show 736+j.val=640+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (96+j.val) hi)
        _ = _ := yChunk5 6 j
    · change ((d2.factors.yy)[752+j.val]?.getD 0)=fastY 47 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_640[112+j.val]?.getD 0) := by
          rw [show 752+j.val=640+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (112+j.val) hi)
        _ = _ := yChunk5 7 j
    · change ((d2.factors.yy)[768+j.val]?.getD 0)=fastY 48 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_768[j.val]?.getD 0) := by
          rw [show 768+j.val=768+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (j.val) hi)
        _ = _ := yChunk6 0 j
    · change ((d2.factors.yy)[784+j.val]?.getD 0)=fastY 49 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_768[16+j.val]?.getD 0) := by
          rw [show 784+j.val=768+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (16+j.val) hi)
        _ = _ := yChunk6 1 j
    · change ((d2.factors.yy)[800+j.val]?.getD 0)=fastY 50 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_768[32+j.val]?.getD 0) := by
          rw [show 800+j.val=768+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (32+j.val) hi)
        _ = _ := yChunk6 2 j
    · change ((d2.factors.yy)[816+j.val]?.getD 0)=fastY 51 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_768[48+j.val]?.getD 0) := by
          rw [show 816+j.val=768+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (48+j.val) hi)
        _ = _ := yChunk6 3 j
    · change ((d2.factors.yy)[832+j.val]?.getD 0)=fastY 52 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_768[64+j.val]?.getD 0) := by
          rw [show 832+j.val=768+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (64+j.val) hi)
        _ = _ := yChunk6 4 j
    · change ((d2.factors.yy)[848+j.val]?.getD 0)=fastY 53 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_768[80+j.val]?.getD 0) := by
          rw [show 848+j.val=768+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (80+j.val) hi)
        _ = _ := yChunk6 5 j
    · change ((d2.factors.yy)[864+j.val]?.getD 0)=fastY 54 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_768[96+j.val]?.getD 0) := by
          rw [show 864+j.val=768+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (96+j.val) hi)
        _ = _ := yChunk6 6 j
    · change ((d2.factors.yy)[880+j.val]?.getD 0)=fastY 55 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_768[112+j.val]?.getD 0) := by
          rw [show 880+j.val=768+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (112+j.val) hi)
        _ = _ := yChunk6 7 j
    · change ((d2.factors.yy)[896+j.val]?.getD 0)=fastY 56 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_896[j.val]?.getD 0) := by
          rw [show 896+j.val=896+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (j.val) hi)
        _ = _ := yChunk7 0 j
    · change ((d2.factors.yy)[912+j.val]?.getD 0)=fastY 57 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_896[16+j.val]?.getD 0) := by
          rw [show 912+j.val=896+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (16+j.val) hi)
        _ = _ := yChunk7 1 j
    · change ((d2.factors.yy)[928+j.val]?.getD 0)=fastY 58 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_896[32+j.val]?.getD 0) := by
          rw [show 928+j.val=896+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (32+j.val) hi)
        _ = _ := yChunk7 2 j
    · change ((d2.factors.yy)[944+j.val]?.getD 0)=fastY 59 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_896[48+j.val]?.getD 0) := by
          rw [show 944+j.val=896+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (48+j.val) hi)
        _ = _ := yChunk7 3 j
    · change ((d2.factors.yy)[960+j.val]?.getD 0)=fastY 60 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_896[64+j.val]?.getD 0) := by
          rw [show 960+j.val=896+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (64+j.val) hi)
        _ = _ := yChunk7 4 j
    · change ((d2.factors.yy)[976+j.val]?.getD 0)=fastY 61 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_896[80+j.val]?.getD 0) := by
          rw [show 976+j.val=896+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (80+j.val) hi)
        _ = _ := yChunk7 5 j
    · change ((d2.factors.yy)[992+j.val]?.getD 0)=fastY 62 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_896[96+j.val]?.getD 0) := by
          rw [show 992+j.val=896+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (96+j.val) hi)
        _ = _ := yChunk7 6 j
    · change ((d2.factors.yy)[1008+j.val]?.getD 0)=fastY 63 j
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
    (d2.factors.zz)[i]? = zz_0[i]? := by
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
    (d2.factors.zz)[128+i]? = zz_128[i]? := by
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
    (d2.factors.zz)[256+i]? = zz_256[i]? := by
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
    (d2.factors.zz)[384+i]? = zz_384[i]? := by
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
    (d2.factors.zz)[512+i]? = zz_512[i]? := by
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
    (d2.factors.zz)[640+i]? = zz_640[i]? := by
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
    (d2.factors.zz)[768+i]? = zz_768[i]? := by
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
    (d2.factors.zz)[896+i]? = zz_896[i]? := by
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

private theorem zFlat : flat fastZ=d2.factors.zz := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact zSize0_8
  · intro t j
    fin_cases t
    · change ((d2.factors.zz)[j.val]?.getD 0)=fastZ 0 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_0[j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (j.val) hi)
        _ = _ := zChunk0 0 j
    · change ((d2.factors.zz)[16+j.val]?.getD 0)=fastZ 1 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_0[16+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (16+j.val) hi)
        _ = _ := zChunk0 1 j
    · change ((d2.factors.zz)[32+j.val]?.getD 0)=fastZ 2 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_0[32+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (32+j.val) hi)
        _ = _ := zChunk0 2 j
    · change ((d2.factors.zz)[48+j.val]?.getD 0)=fastZ 3 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_0[48+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (48+j.val) hi)
        _ = _ := zChunk0 3 j
    · change ((d2.factors.zz)[64+j.val]?.getD 0)=fastZ 4 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_0[64+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (64+j.val) hi)
        _ = _ := zChunk0 4 j
    · change ((d2.factors.zz)[80+j.val]?.getD 0)=fastZ 5 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_0[80+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (80+j.val) hi)
        _ = _ := zChunk0 5 j
    · change ((d2.factors.zz)[96+j.val]?.getD 0)=fastZ 6 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_0[96+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (96+j.val) hi)
        _ = _ := zChunk0 6 j
    · change ((d2.factors.zz)[112+j.val]?.getD 0)=fastZ 7 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_0[112+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (112+j.val) hi)
        _ = _ := zChunk0 7 j
    · change ((d2.factors.zz)[128+j.val]?.getD 0)=fastZ 8 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_128[j.val]?.getD 0) := by
          rw [show 128+j.val=128+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (j.val) hi)
        _ = _ := zChunk1 0 j
    · change ((d2.factors.zz)[144+j.val]?.getD 0)=fastZ 9 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_128[16+j.val]?.getD 0) := by
          rw [show 144+j.val=128+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (16+j.val) hi)
        _ = _ := zChunk1 1 j
    · change ((d2.factors.zz)[160+j.val]?.getD 0)=fastZ 10 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_128[32+j.val]?.getD 0) := by
          rw [show 160+j.val=128+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (32+j.val) hi)
        _ = _ := zChunk1 2 j
    · change ((d2.factors.zz)[176+j.val]?.getD 0)=fastZ 11 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_128[48+j.val]?.getD 0) := by
          rw [show 176+j.val=128+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (48+j.val) hi)
        _ = _ := zChunk1 3 j
    · change ((d2.factors.zz)[192+j.val]?.getD 0)=fastZ 12 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_128[64+j.val]?.getD 0) := by
          rw [show 192+j.val=128+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (64+j.val) hi)
        _ = _ := zChunk1 4 j
    · change ((d2.factors.zz)[208+j.val]?.getD 0)=fastZ 13 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_128[80+j.val]?.getD 0) := by
          rw [show 208+j.val=128+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (80+j.val) hi)
        _ = _ := zChunk1 5 j
    · change ((d2.factors.zz)[224+j.val]?.getD 0)=fastZ 14 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_128[96+j.val]?.getD 0) := by
          rw [show 224+j.val=128+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (96+j.val) hi)
        _ = _ := zChunk1 6 j
    · change ((d2.factors.zz)[240+j.val]?.getD 0)=fastZ 15 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_128[112+j.val]?.getD 0) := by
          rw [show 240+j.val=128+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (112+j.val) hi)
        _ = _ := zChunk1 7 j
    · change ((d2.factors.zz)[256+j.val]?.getD 0)=fastZ 16 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_256[j.val]?.getD 0) := by
          rw [show 256+j.val=256+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (j.val) hi)
        _ = _ := zChunk2 0 j
    · change ((d2.factors.zz)[272+j.val]?.getD 0)=fastZ 17 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_256[16+j.val]?.getD 0) := by
          rw [show 272+j.val=256+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (16+j.val) hi)
        _ = _ := zChunk2 1 j
    · change ((d2.factors.zz)[288+j.val]?.getD 0)=fastZ 18 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_256[32+j.val]?.getD 0) := by
          rw [show 288+j.val=256+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (32+j.val) hi)
        _ = _ := zChunk2 2 j
    · change ((d2.factors.zz)[304+j.val]?.getD 0)=fastZ 19 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_256[48+j.val]?.getD 0) := by
          rw [show 304+j.val=256+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (48+j.val) hi)
        _ = _ := zChunk2 3 j
    · change ((d2.factors.zz)[320+j.val]?.getD 0)=fastZ 20 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_256[64+j.val]?.getD 0) := by
          rw [show 320+j.val=256+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (64+j.val) hi)
        _ = _ := zChunk2 4 j
    · change ((d2.factors.zz)[336+j.val]?.getD 0)=fastZ 21 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_256[80+j.val]?.getD 0) := by
          rw [show 336+j.val=256+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (80+j.val) hi)
        _ = _ := zChunk2 5 j
    · change ((d2.factors.zz)[352+j.val]?.getD 0)=fastZ 22 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_256[96+j.val]?.getD 0) := by
          rw [show 352+j.val=256+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (96+j.val) hi)
        _ = _ := zChunk2 6 j
    · change ((d2.factors.zz)[368+j.val]?.getD 0)=fastZ 23 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_256[112+j.val]?.getD 0) := by
          rw [show 368+j.val=256+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (112+j.val) hi)
        _ = _ := zChunk2 7 j
    · change ((d2.factors.zz)[384+j.val]?.getD 0)=fastZ 24 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_384[j.val]?.getD 0) := by
          rw [show 384+j.val=384+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (j.val) hi)
        _ = _ := zChunk3 0 j
    · change ((d2.factors.zz)[400+j.val]?.getD 0)=fastZ 25 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_384[16+j.val]?.getD 0) := by
          rw [show 400+j.val=384+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (16+j.val) hi)
        _ = _ := zChunk3 1 j
    · change ((d2.factors.zz)[416+j.val]?.getD 0)=fastZ 26 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_384[32+j.val]?.getD 0) := by
          rw [show 416+j.val=384+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (32+j.val) hi)
        _ = _ := zChunk3 2 j
    · change ((d2.factors.zz)[432+j.val]?.getD 0)=fastZ 27 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_384[48+j.val]?.getD 0) := by
          rw [show 432+j.val=384+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (48+j.val) hi)
        _ = _ := zChunk3 3 j
    · change ((d2.factors.zz)[448+j.val]?.getD 0)=fastZ 28 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_384[64+j.val]?.getD 0) := by
          rw [show 448+j.val=384+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (64+j.val) hi)
        _ = _ := zChunk3 4 j
    · change ((d2.factors.zz)[464+j.val]?.getD 0)=fastZ 29 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_384[80+j.val]?.getD 0) := by
          rw [show 464+j.val=384+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (80+j.val) hi)
        _ = _ := zChunk3 5 j
    · change ((d2.factors.zz)[480+j.val]?.getD 0)=fastZ 30 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_384[96+j.val]?.getD 0) := by
          rw [show 480+j.val=384+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (96+j.val) hi)
        _ = _ := zChunk3 6 j
    · change ((d2.factors.zz)[496+j.val]?.getD 0)=fastZ 31 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_384[112+j.val]?.getD 0) := by
          rw [show 496+j.val=384+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (112+j.val) hi)
        _ = _ := zChunk3 7 j
    · change ((d2.factors.zz)[512+j.val]?.getD 0)=fastZ 32 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_512[j.val]?.getD 0) := by
          rw [show 512+j.val=512+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (j.val) hi)
        _ = _ := zChunk4 0 j
    · change ((d2.factors.zz)[528+j.val]?.getD 0)=fastZ 33 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_512[16+j.val]?.getD 0) := by
          rw [show 528+j.val=512+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (16+j.val) hi)
        _ = _ := zChunk4 1 j
    · change ((d2.factors.zz)[544+j.val]?.getD 0)=fastZ 34 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_512[32+j.val]?.getD 0) := by
          rw [show 544+j.val=512+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (32+j.val) hi)
        _ = _ := zChunk4 2 j
    · change ((d2.factors.zz)[560+j.val]?.getD 0)=fastZ 35 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_512[48+j.val]?.getD 0) := by
          rw [show 560+j.val=512+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (48+j.val) hi)
        _ = _ := zChunk4 3 j
    · change ((d2.factors.zz)[576+j.val]?.getD 0)=fastZ 36 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_512[64+j.val]?.getD 0) := by
          rw [show 576+j.val=512+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (64+j.val) hi)
        _ = _ := zChunk4 4 j
    · change ((d2.factors.zz)[592+j.val]?.getD 0)=fastZ 37 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_512[80+j.val]?.getD 0) := by
          rw [show 592+j.val=512+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (80+j.val) hi)
        _ = _ := zChunk4 5 j
    · change ((d2.factors.zz)[608+j.val]?.getD 0)=fastZ 38 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_512[96+j.val]?.getD 0) := by
          rw [show 608+j.val=512+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (96+j.val) hi)
        _ = _ := zChunk4 6 j
    · change ((d2.factors.zz)[624+j.val]?.getD 0)=fastZ 39 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_512[112+j.val]?.getD 0) := by
          rw [show 624+j.val=512+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (112+j.val) hi)
        _ = _ := zChunk4 7 j
    · change ((d2.factors.zz)[640+j.val]?.getD 0)=fastZ 40 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_640[j.val]?.getD 0) := by
          rw [show 640+j.val=640+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (j.val) hi)
        _ = _ := zChunk5 0 j
    · change ((d2.factors.zz)[656+j.val]?.getD 0)=fastZ 41 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_640[16+j.val]?.getD 0) := by
          rw [show 656+j.val=640+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (16+j.val) hi)
        _ = _ := zChunk5 1 j
    · change ((d2.factors.zz)[672+j.val]?.getD 0)=fastZ 42 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_640[32+j.val]?.getD 0) := by
          rw [show 672+j.val=640+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (32+j.val) hi)
        _ = _ := zChunk5 2 j
    · change ((d2.factors.zz)[688+j.val]?.getD 0)=fastZ 43 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_640[48+j.val]?.getD 0) := by
          rw [show 688+j.val=640+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (48+j.val) hi)
        _ = _ := zChunk5 3 j
    · change ((d2.factors.zz)[704+j.val]?.getD 0)=fastZ 44 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_640[64+j.val]?.getD 0) := by
          rw [show 704+j.val=640+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (64+j.val) hi)
        _ = _ := zChunk5 4 j
    · change ((d2.factors.zz)[720+j.val]?.getD 0)=fastZ 45 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_640[80+j.val]?.getD 0) := by
          rw [show 720+j.val=640+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (80+j.val) hi)
        _ = _ := zChunk5 5 j
    · change ((d2.factors.zz)[736+j.val]?.getD 0)=fastZ 46 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_640[96+j.val]?.getD 0) := by
          rw [show 736+j.val=640+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (96+j.val) hi)
        _ = _ := zChunk5 6 j
    · change ((d2.factors.zz)[752+j.val]?.getD 0)=fastZ 47 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_640[112+j.val]?.getD 0) := by
          rw [show 752+j.val=640+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (112+j.val) hi)
        _ = _ := zChunk5 7 j
    · change ((d2.factors.zz)[768+j.val]?.getD 0)=fastZ 48 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_768[j.val]?.getD 0) := by
          rw [show 768+j.val=768+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (j.val) hi)
        _ = _ := zChunk6 0 j
    · change ((d2.factors.zz)[784+j.val]?.getD 0)=fastZ 49 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_768[16+j.val]?.getD 0) := by
          rw [show 784+j.val=768+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (16+j.val) hi)
        _ = _ := zChunk6 1 j
    · change ((d2.factors.zz)[800+j.val]?.getD 0)=fastZ 50 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_768[32+j.val]?.getD 0) := by
          rw [show 800+j.val=768+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (32+j.val) hi)
        _ = _ := zChunk6 2 j
    · change ((d2.factors.zz)[816+j.val]?.getD 0)=fastZ 51 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_768[48+j.val]?.getD 0) := by
          rw [show 816+j.val=768+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (48+j.val) hi)
        _ = _ := zChunk6 3 j
    · change ((d2.factors.zz)[832+j.val]?.getD 0)=fastZ 52 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_768[64+j.val]?.getD 0) := by
          rw [show 832+j.val=768+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (64+j.val) hi)
        _ = _ := zChunk6 4 j
    · change ((d2.factors.zz)[848+j.val]?.getD 0)=fastZ 53 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_768[80+j.val]?.getD 0) := by
          rw [show 848+j.val=768+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (80+j.val) hi)
        _ = _ := zChunk6 5 j
    · change ((d2.factors.zz)[864+j.val]?.getD 0)=fastZ 54 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_768[96+j.val]?.getD 0) := by
          rw [show 864+j.val=768+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (96+j.val) hi)
        _ = _ := zChunk6 6 j
    · change ((d2.factors.zz)[880+j.val]?.getD 0)=fastZ 55 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_768[112+j.val]?.getD 0) := by
          rw [show 880+j.val=768+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (112+j.val) hi)
        _ = _ := zChunk6 7 j
    · change ((d2.factors.zz)[896+j.val]?.getD 0)=fastZ 56 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_896[j.val]?.getD 0) := by
          rw [show 896+j.val=896+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (j.val) hi)
        _ = _ := zChunk7 0 j
    · change ((d2.factors.zz)[912+j.val]?.getD 0)=fastZ 57 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_896[16+j.val]?.getD 0) := by
          rw [show 912+j.val=896+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (16+j.val) hi)
        _ = _ := zChunk7 1 j
    · change ((d2.factors.zz)[928+j.val]?.getD 0)=fastZ 58 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_896[32+j.val]?.getD 0) := by
          rw [show 928+j.val=896+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (32+j.val) hi)
        _ = _ := zChunk7 2 j
    · change ((d2.factors.zz)[944+j.val]?.getD 0)=fastZ 59 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_896[48+j.val]?.getD 0) := by
          rw [show 944+j.val=896+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (48+j.val) hi)
        _ = _ := zChunk7 3 j
    · change ((d2.factors.zz)[960+j.val]?.getD 0)=fastZ 60 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_896[64+j.val]?.getD 0) := by
          rw [show 960+j.val=896+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (64+j.val) hi)
        _ = _ := zChunk7 4 j
    · change ((d2.factors.zz)[976+j.val]?.getD 0)=fastZ 61 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_896[80+j.val]?.getD 0) := by
          rw [show 976+j.val=896+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (80+j.val) hi)
        _ = _ := zChunk7 5 j
    · change ((d2.factors.zz)[992+j.val]?.getD 0)=fastZ 62 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_896[96+j.val]?.getD 0) := by
          rw [show 992+j.val=896+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (96+j.val) hi)
        _ = _ := zChunk7 6 j
    · change ((d2.factors.zz)[1008+j.val]?.getD 0)=fastZ 63 j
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
  have hy : flat fastY=d2.factors.yy := yFlat
  have hz : flat fastZ=d2.factors.zz := zFlat
  have hd : withFactors fastData fastY fastZ=d2 := by
    change withFactors d2 fastY fastZ=d2
    exact withFactors_eq d2 fastY fastZ hy hz
  unfold A
  rw [layout_eq]
  change EvenReducedCertificate.minor literalLayout d2 2
    (by decide : 0 < 64) (by decide : 0 < 16)=fastA
  rw [← hd]
  exact minor_eq literalLayout fastData 2
    (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

def fastChunk (b : Fin 8) (k : Fin 16) : Fin 114 :=
  ⟨(16*b.val+k.val)%114,Nat.mod_lt _ (by decide)⟩

theorem fastCode_of_chunks (c : ℕ) (f g : Fin 114 → ℕ)
    (hc : c=PackedProduct.packNat (base 114) g)
    (h : ∀ b : Fin 8,∀ k : Fin 16,f (fastChunk b k)=g (fastChunk b k)) :
    c=PackedProduct.packNat (base 114) f := by
  have he : f=g := by
    funext j
    let b : Fin 8 := ⟨j.val/16,by have hj := j.isLt; omega⟩
    let k : Fin 16 := ⟨j.val%16,Nat.mod_lt _ (by decide)⟩
    have H : fastChunk b k=j := by
      apply Fin.ext
      change (16*(j.val/16)+j.val%16)%114=j.val
      rw [Nat.div_add_mod,Nat.mod_eq_of_lt j.isLt]
    simpa only [H] using h b k
  rw [he]
  exact hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastCode_list : List.ofFn code=codes.toList :=
  PackedChunkedRows1009.ofFn_getD 114 codes (by decide +kernel)

#print axioms fastA_eq
#print axioms fastCode_of_chunks
#print axioms fastCode_list
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
