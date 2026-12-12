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

private def yLocalRows0 : Array ℕ := #[700512970038924086357002179764617993780882583746,319938568263690864401451140700839636284053049382,500789254140174345557458119907036515964000338606,404954669635192195323504818912882664926548480686,842382385958549130698736919775520991322106585183,1087705227745455793277107319559162202209508709081,816350879788726901180299950446045810387650010199,752882654199568359553419574085968693384240648332]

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
    (d2.factors.yy)[128+i]? = yy_128[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_0 ++ yy_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_2]; omega)
    _ = (yy_128)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_1 (by omega) (by omega)

private def yLocalRows1 : Array ℕ := #[118247637908577533956187929997619387007031266246,114005545757493726377905444783295651913317801077,550527286484851611299630575025876835529713612269,392309725943151152022837139325159667435847155530,441370896374789709075393910245748407935468003948,455790813258290190495016367334164336240460886121,508880620039565584817671592772738518550741162016,2221883283298328764014730764105868913746382004]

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
    (d2.factors.yy)[256+i]? = yy_256[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_2 (by omega) (by omega)
    _ = (yy_256)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize2_1]; omega)

private def yLocalRows2 : Array ℕ := #[309080153815946154790591452430528730609502581058,1020955363336927400847535575790093912818142774572,520486218090009588016398221779096290300735175833,423403524070404830476303227946070009630211273030,1083483665906531540842438790902837404504056425464,832639259360758413831426846112250521530579164741,356690104485167241763352652615686118739196015447,254451155495187554566954905171313797156314837365]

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
    (d2.factors.yy)[384+i]? = yy_384[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_2 (by omega) (by omega)
    _ = (yy_384)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize2_1 (by omega) (by omega)

private def yLocalRows3 : Array ℕ := #[665896703141521580320314946248680959119406650621,1,1009,1018081,1027243729,1036488922561,1045817322864049,1055229678769825441]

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
    (d2.factors.yy)[512+i]? = yy_512[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_512 ++ yy_640))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_512)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_1]; omega)

private def yLocalRows4 : Array ℕ := #[1064726745878753869969,1074309286591662654798721,1083978070170987618691909489,1093733872802526507260136674401,1103577477657749245825477904470609,1113509674956668989037907205610844481,1049877699103616436055683297628676431697040636299,20053548417085382080561310539108366736451213405]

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
    (d2.factors.yy)[640+i]? = yy_640[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_512 ++ yy_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_640)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_1 (by omega) (by omega)

private def yLocalRows5 : Array ℕ := #[754454569754035882724699905010514631041403776461,679550826255779014226946902740495239594767878070,113936043682147169706938441277454632840772400561,985913828685502097227282317138858416948816531075,982335153919862761296777539414616444172771771050,157518245798517215044941731469751787520890842071,553789041263069297999993251773828211831416600372,881417821251934659180682250149645913023418679141]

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
    (d2.factors.yy)[768+i]? = yy_768[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[256+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_768 ++ yy_896))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_2 (by omega) (by omega)
    _ = (yy_768)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize6_1]; omega)

private def yLocalRows6 : Array ℕ := #[1109673986117725581399896352195570408093254120480,815692235348290934808931426337054414675486239977,792654123232264854088298662492885771498024364338,959743954736578509071733272127702986642366566061,85974042518884225284229403564417692718211495845,558412272399804799259837610994976417294855968234,259924453717349343806842834111341468118383624065,1062169531496666607840649036572102685118191918522]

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
    (d2.factors.yy)[896+i]? = yy_896[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[384+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_768 ++ yy_896))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_2 (by omega) (by omega)
    _ = (yy_896)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize6_1 (by omega) (by omega)

private def yLocalRows7 : Array ℕ := #[660525647271227076042923242656456825585088974151,253033114342374385417071684420805948513936475421,808670411796860618579028446363368393532853312153,817635242860226098250503123548134784213012751812,265656645242986658543818249023708746535281221074,516692992292226369010423312139644746627505488918,475096603256717118895516265399156111418346753873,776132479526610942123920375831797361354037973892]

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
    valueAt d2.factors.yy 16 (8*b.val+u.val) j.val =
      fastY ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j := by
  have hi : 16*u.val+j.val < 128 := by
    have hu := u.isLt
    have hj := j.isLt
    omega
  fin_cases b
  · calc
      _ = (yy_0[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.yy)[(8*0+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*0+u.val)*16+j.val=0+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (16*u.val+j.val) hi)
      _ = _ := yChunk0 u j
  · calc
      _ = (yy_128[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.yy)[(8*1+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*1+u.val)*16+j.val=128+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (16*u.val+j.val) hi)
      _ = _ := yChunk1 u j
  · calc
      _ = (yy_256[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.yy)[(8*2+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*2+u.val)*16+j.val=256+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (16*u.val+j.val) hi)
      _ = _ := yChunk2 u j
  · calc
      _ = (yy_384[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.yy)[(8*3+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*3+u.val)*16+j.val=384+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (16*u.val+j.val) hi)
      _ = _ := yChunk3 u j
  · calc
      _ = (yy_512[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.yy)[(8*4+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*4+u.val)*16+j.val=512+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (16*u.val+j.val) hi)
      _ = _ := yChunk4 u j
  · calc
      _ = (yy_640[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.yy)[(8*5+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*5+u.val)*16+j.val=640+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (16*u.val+j.val) hi)
      _ = _ := yChunk5 u j
  · calc
      _ = (yy_768[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.yy)[(8*6+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*6+u.val)*16+j.val=768+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (16*u.val+j.val) hi)
      _ = _ := yChunk6 u j
  · calc
      _ = (yy_896[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.yy)[(8*7+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*7+u.val)*16+j.val=896+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (16*u.val+j.val) hi)
      _ = _ := yChunk7 u j

private theorem yFlat : flat fastY=d2.factors.yy := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact ySize0_8
  · intro t j
    let b : Fin 8 := ⟨t.val/8,by have ht := t.isLt; omega⟩
    let u : Fin 8 := ⟨t.val%8,Nat.mod_lt _ (by decide)⟩
    have he : 8*b.val+u.val=t.val := by
      change 8*(t.val/8)+t.val%8=t.val
      exact Nat.div_add_mod t.val 8
    calc
      valueAt d2.factors.yy 16 t.val j.val =
          valueAt d2.factors.yy 16 (8*b.val+u.val) j.val :=
        congrArg (fun n : ℕ => valueAt d2.factors.yy 16 n j.val) he.symm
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
    (d2.factors.zz)[i]? = zz_0[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_0 ++ zz_128))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_2]; omega)
    _ = (zz_0)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_1]; omega)

private def zLocalRows0 : Array ℕ := #[459907353676211293014249382429790509146440290300,620145322390125534585523928830454001375501238157,386745107212865059149772614630193755845184994532,429361404273765424746968563201654625045570638055,524278909416026927805495051953835976124011800688,1119108196673321734392176041775764253591946260512,442191707167450413759943201729985152608588318600,1134256571784461122365508006154827786617300969979]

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
    (d2.factors.zz)[128+i]? = zz_128[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_0 ++ zz_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_2]; omega)
    _ = (zz_128)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_1 (by omega) (by omega)

private def zLocalRows1 : Array ℕ := #[285584321009815295466173583444084595082118428615,85129580669007413139637167504537941271594240903,1042909987285845046496824002328761052127544932065,420209904987286845467959033507816505888088980347,1050826292340824328537604653409073366528800302942,817542296115900196813275596939529268614882341394,234641398529120841684583268938981265556340651774,935004738147970264887281097369041391122912648533]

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
    (d2.factors.zz)[256+i]? = zz_256[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_2 (by omega) (by omega)
    _ = (zz_256)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize2_1]; omega)

private def zLocalRows2 : Array ℕ := #[35847975594427297386503852632547144892598046931,429297469396426696943126838366517550950082866054,56883179593963679042847064699411781546982823055,549704627380983908286170295881589895389137181583,529866407608566646373822411367640498674973362759,533401090624280171584010792347505328404626227211,577236804300423191224752700177999136353319983630,39195316188606022833821621593286132989936697463]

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
    (d2.factors.zz)[384+i]? = zz_384[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_2 (by omega) (by omega)
    _ = (zz_384)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize2_1 (by omega) (by omega)

private def zLocalRows3 : Array ℕ := #[549111210550638824194758958300317703624056142456,1,1009,1018081,1027243729,1036488922561,1045817322864049,1055229678769825441]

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
    (d2.factors.zz)[512+i]? = zz_512[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_512 ++ zz_640))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_512)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_1]; omega)

private def zLocalRows4 : Array ℕ := #[1064726745878753869969,1074309286591662654798721,1083978070170987618691909489,1093733872802526507260136674401,1103577477657749245825477904470609,1113509674956668989037907205610844481,727433669489782406294978440667423264019472064503,733083205721117141535250782109639715374235927066]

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
    (d2.factors.zz)[640+i]? = zz_640[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_512 ++ zz_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_640)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_1 (by omega) (by omega)

private def zLocalRows5 : Array ℕ := #[136988523799329935036550764660039915509188014176,470883417299091205660882542615672508479264698230,281511591567118718262412181868168767681793366144,880529073993329993713422755212693505258040089586,432731260153106311707207925344924221415275954222,1009859388817190780193297347974211205650362031259,735530056540701009298017985586730071116825730006,48126683439862629448793385741141478616440863445]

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
    (d2.factors.zz)[768+i]? = zz_768[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[256+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_768 ++ zz_896))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_2 (by omega) (by omega)
    _ = (zz_768)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize6_1]; omega)

private def zLocalRows6 : Array ℕ := #[283984270727054385757499024521398374094067161869,576604626978892237411354292665165301206816310353,1073848120698345921998978087957000719900225489161,1015386498705070087568035880982453912309356059858,43107754776335034478563127417865051574491467374,367734204024121513741801621923329666912884124327,958827203116086560617693075270188455831072420374,56715669897575814137502084685038225177476774946]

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
    (d2.factors.zz)[896+i]? = zz_896[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[384+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_768 ++ zz_896))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_2 (by omega) (by omega)
    _ = (zz_896)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize6_1 (by omega) (by omega)

private def zLocalRows7 : Array ℕ := #[417273305541816444537002326586854367748706446778,103624563544770945565684426604268839570971382651,753240613126206897389794563475832338443320640777,428069157849946834116250288040942833765661293418,540233542399469136721959294587628130610392751996,692124310188636144909648688066029992724022957174,566777954147262022047447081021095085494999825015,376399588100330969195412914851097945279935425662]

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
    valueAt d2.factors.zz 16 (8*b.val+u.val) j.val =
      fastZ ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j := by
  have hi : 16*u.val+j.val < 128 := by
    have hu := u.isLt
    have hj := j.isLt
    omega
  fin_cases b
  · calc
      _ = (zz_0[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.zz)[(8*0+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*0+u.val)*16+j.val=0+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (16*u.val+j.val) hi)
      _ = _ := zChunk0 u j
  · calc
      _ = (zz_128[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.zz)[(8*1+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*1+u.val)*16+j.val=128+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (16*u.val+j.val) hi)
      _ = _ := zChunk1 u j
  · calc
      _ = (zz_256[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.zz)[(8*2+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*2+u.val)*16+j.val=256+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (16*u.val+j.val) hi)
      _ = _ := zChunk2 u j
  · calc
      _ = (zz_384[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.zz)[(8*3+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*3+u.val)*16+j.val=384+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (16*u.val+j.val) hi)
      _ = _ := zChunk3 u j
  · calc
      _ = (zz_512[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.zz)[(8*4+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*4+u.val)*16+j.val=512+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (16*u.val+j.val) hi)
      _ = _ := zChunk4 u j
  · calc
      _ = (zz_640[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.zz)[(8*5+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*5+u.val)*16+j.val=640+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (16*u.val+j.val) hi)
      _ = _ := zChunk5 u j
  · calc
      _ = (zz_768[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.zz)[(8*6+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*6+u.val)*16+j.val=768+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (16*u.val+j.val) hi)
      _ = _ := zChunk6 u j
  · calc
      _ = (zz_896[16*u.val+j.val]?.getD 0) := by
        change ((d2.factors.zz)[(8*7+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*7+u.val)*16+j.val=896+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (16*u.val+j.val) hi)
      _ = _ := zChunk7 u j

private theorem zFlat : flat fastZ=d2.factors.zz := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact zSize0_8
  · intro t j
    let b : Fin 8 := ⟨t.val/8,by have ht := t.isLt; omega⟩
    let u : Fin 8 := ⟨t.val%8,Nat.mod_lt _ (by decide)⟩
    have he : 8*b.val+u.val=t.val := by
      change 8*(t.val/8)+t.val%8=t.val
      exact Nat.div_add_mod t.val 8
    calc
      valueAt d2.factors.zz 16 t.val j.val =
          valueAt d2.factors.zz 16 (8*b.val+u.val) j.val :=
        congrArg (fun n : ℕ => valueAt d2.factors.zz 16 n j.val) he.symm
      _ = fastZ ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j :=
        zGrouped b u j
      _ = fastZ t j := congrArg (fun t' : Fin 64 => fastZ t' j) (Fin.ext he)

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
