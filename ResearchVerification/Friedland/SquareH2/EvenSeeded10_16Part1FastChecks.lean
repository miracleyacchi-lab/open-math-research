import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16FastLayout
import ResearchVerification.Friedland.SquareH2.ReducedFactorLookupTransport
import ResearchVerification.Friedland.SquareH2.PackedChunkedRows1009
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1PackedData

/-! Same retained matrix, re-encoded once. Every row equality still
checks the original coefficient expression in bounded coordinate groups. -/
namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009
open EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

private def fastYRows : Array ℕ := #[
956358506978509448961421542603139259796619145520,
942430466445536940342226469626104248202764280765,
15891312283597074947757414058211776148063227626,
423798527017085387899671127524696644710841882367,
871965487148492501005313076866853921542081695604,
1053039101144394841916111140521873208086912301540,
671013348206485583826883942176217054736352985509,
611178158593920884504011548766937254792178837418,
1051724308762376215067556506429973592413818301126,
763549224054967730626927686707411270169138729886,
571411468053015466406439931760390196931373505413,
398850023285629962478591769996272474971223628402,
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
412107169010151070460480555172705772345084981175,
199534666598070924852233702007946019782183801726,
902332141055680832174266301867281334131960328303,
510593797695366708586696656326413852001412957471,
786724245620248557066994793929678345727385790947,
963474116394022178773593081556535425529179165171,
968322798956263445106122380471727243083103876217,
227754625617298922941167842139808506965112293417,
132829669525255340012163308563854056566805226843,
55770955968551031027719533700054795353647615617,
1006086616639541639680630950796228805625581158938,
194849297404383113650306215731672585641705087456,
71494176389195213191923805329006034101138580428,
540475456770853069194333536007881768508570106037,
465138773334168990445367533675438856039819887751,
614369515918036628278163631322862385433188622849,
409048811578433228278477849640183300449948735738,
435819464229257860079534993832316419323198806296,
982953379263679336486157055808419013193183330416,
878110244528818558109553823311337580127586931228,
997841295958236636020134713427513123036718592202,
681641071720390937978461523286066712920935276446,
45621232842232567577955366112622932831868272667,
264322504096282296854614779669563286364976069485,
514308999013208435694135298714605648184995182029,
157493330231029728358354366991657124338263330885,
894701350772085055155282120363758584644876385504,
414711660031419481903234234643372817245601974782,
980796323742574059274181111780697641513564418234,
228362466952055110906140080227191882872190111555,
544175634746773154421776616695538789344295284660,
617530791023185044731843770040381574193566965456,
1014883846632964076786443809082154921388859357766,
796128758523184032266270343701831883854492932575,
458563897137215372549212526362407589820454819872,
287545182152458906474853094955099493344610232678,
389450484442118490652895894301831612797868474200,
869270356578752288359627613147355182962308245016,
165481799039167830690698050874702577207536921331
]
private def fastZRows : Array ℕ := #[
78598727396595555521214242171735658148215312440,
946909401299269433643731895754366222030420868759,
737108006463273527578979817132518595573277558685,
30667251024936777289162565898421275011327334403,
1087069065654913286961340998431227724694497283865,
576798665142011655244836262110140874324248285386,
319507265661055090119576813523020371655536121601,
39420057964660393012403651502784743513604616969,
852130962484322734930958684519600876412969842099,
425464041421899966229104323445002543520665840073,
841227140573206404255189890469359738390991258197,
175025856072558149811160534736354301170073115296,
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
954458556765458771018873407352042872853670114748,
188663720261148935213606212409078741925994925540,
529251982457192369906013650470861445952887514952,
440477068652431607941474681622713927957085406006,
899042285428116710306731369959355096385059655882,
1125236550139405544025073237574232872873117523272,
397841393063008845856149344395076484713344851258,
768033115465901082397548978957798299593250029618,
416859269479866396384265120100085745104603376141,
1128223140615861112837660269144367593102293655811,
924543434004483026137046281488430389941184620833,
600771973601385233625287786396960520287398976012,
305612143555653579143341720679437533369480336836,
5113013499505861851051211010581897628020082212,
788169186577982307124631325991092779506499576831,
190895172731245749261849737919417186033624201663,
648414099869308427835482639421517953245296896546,
687471685286391689533859215005633158457637286599,
162560413251679302083765956396075863186883539569,
125506283907133512402010565064548289476352848293,
616859486778455151281588493304554240445272781161,
89384378171332375918767191490020686674163278347,
2029115012946827015531961725871122183165272112,
267362282876977892620066749616941274646761730394,
232858870857489873003964293984583706423224730700,
671990724733065458500185276805697410647083814534,
110136190664520187741876191423746795750722746011,
1068475523258475199766204992995586700747005298353,
1037991011300253732395950648247759927894292256994,
348972448822081301202957519024159958896472428972,
363948754987312724824060093719011886967119966162,
9624608244079411718987459293031023371801918022,
407549121842100875621082668995862741502388058146,
590150963993399543489456983957208709033701385766,
69132349906157258187268219292865922512460961802,
684446724856499075831972162843882029348262407647,
859577911980766690641915484526553912546990575804,
141421174050135092650362893941732451071388017599,
1114229967738249739231500434177810673737666840059
]
private def fastY : Fin 64 → Fin 16 → ℤ := packedFactor fastYRows
private def fastZ : Fin 64 → Fin 16 → ℤ := packedFactor fastZRows
private def fastData : ReducedData :=
  ⟨⟨rx_0,sx_0,#[],#[],columns_0,pivots_0⟩,own_0,coords_0⟩

def fastA : Matrix (Fin 120) (Fin 120) ℤ :=
  fastMinor literalLayout fastData 1 (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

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
    (d1.factors.yy)[i]? = yy_0[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_0 ++ yy_128))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_2]; omega)
    _ = (yy_0)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_1]; omega)

private def yLocalRows0 : Array ℕ := #[956358506978509448961421542603139259796619145520,942430466445536940342226469626104248202764280765,15891312283597074947757414058211776148063227626,423798527017085387899671127524696644710841882367,871965487148492501005313076866853921542081695604,1053039101144394841916111140521873208086912301540,671013348206485583826883942176217054736352985509,611178158593920884504011548766937254792178837418]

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
    (d1.factors.yy)[128+i]? = yy_128[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_0 ++ yy_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_2]; omega)
    _ = (yy_128)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_1 (by omega) (by omega)

private def yLocalRows1 : Array ℕ := #[1051724308762376215067556506429973592413818301126,763549224054967730626927686707411270169138729886,571411468053015466406439931760390196931373505413,398850023285629962478591769996272474971223628402,1,1009,1018081,1027243729]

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
    (d1.factors.yy)[256+i]? = yy_256[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_2 (by omega) (by omega)
    _ = (yy_256)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize2_1]; omega)

private def yLocalRows2 : Array ℕ := #[1036488922561,1045817322864049,1055229678769825441,1064726745878753869969,1074309286591662654798721,1083978070170987618691909489,1093733872802526507260136674401,1103577477657749245825477904470609]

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
    (d1.factors.yy)[384+i]? = yy_384[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_2 (by omega) (by omega)
    _ = (yy_384)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize2_1 (by omega) (by omega)

private def yLocalRows3 : Array ℕ := #[1113509674956668989037907205610844481,412107169010151070460480555172705772345084981175,199534666598070924852233702007946019782183801726,902332141055680832174266301867281334131960328303,510593797695366708586696656326413852001412957471,786724245620248557066994793929678345727385790947,963474116394022178773593081556535425529179165171,968322798956263445106122380471727243083103876217]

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
    (d1.factors.yy)[512+i]? = yy_512[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_512 ++ yy_640))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_512)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_1]; omega)

private def yLocalRows4 : Array ℕ := #[227754625617298922941167842139808506965112293417,132829669525255340012163308563854056566805226843,55770955968551031027719533700054795353647615617,1006086616639541639680630950796228805625581158938,194849297404383113650306215731672585641705087456,71494176389195213191923805329006034101138580428,540475456770853069194333536007881768508570106037,465138773334168990445367533675438856039819887751]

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
    (d1.factors.yy)[640+i]? = yy_640[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_512 ++ yy_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_640)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_1 (by omega) (by omega)

private def yLocalRows5 : Array ℕ := #[614369515918036628278163631322862385433188622849,409048811578433228278477849640183300449948735738,435819464229257860079534993832316419323198806296,982953379263679336486157055808419013193183330416,878110244528818558109553823311337580127586931228,997841295958236636020134713427513123036718592202,681641071720390937978461523286066712920935276446,45621232842232567577955366112622932831868272667]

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
    (d1.factors.yy)[768+i]? = yy_768[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[256+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_768 ++ yy_896))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_2 (by omega) (by omega)
    _ = (yy_768)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize6_1]; omega)

private def yLocalRows6 : Array ℕ := #[264322504096282296854614779669563286364976069485,514308999013208435694135298714605648184995182029,157493330231029728358354366991657124338263330885,894701350772085055155282120363758584644876385504,414711660031419481903234234643372817245601974782,980796323742574059274181111780697641513564418234,228362466952055110906140080227191882872190111555,544175634746773154421776616695538789344295284660]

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
    (d1.factors.yy)[896+i]? = yy_896[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[384+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_768 ++ yy_896))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_2 (by omega) (by omega)
    _ = (yy_896)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize6_1 (by omega) (by omega)

private def yLocalRows7 : Array ℕ := #[617530791023185044731843770040381574193566965456,1014883846632964076786443809082154921388859357766,796128758523184032266270343701831883854492932575,458563897137215372549212526362407589820454819872,287545182152458906474853094955099493344610232678,389450484442118490652895894301831612797868474200,869270356578752288359627613147355182962308245016,165481799039167830690698050874702577207536921331]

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
    valueAt d1.factors.yy 16 (8*b.val+u.val) j.val =
      fastY ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j := by
  have hi : 16*u.val+j.val < 128 := by
    have hu := u.isLt
    have hj := j.isLt
    omega
  fin_cases b
  · calc
      _ = (yy_0[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.yy)[(8*0+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*0+u.val)*16+j.val=0+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (16*u.val+j.val) hi)
      _ = _ := yChunk0 u j
  · calc
      _ = (yy_128[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.yy)[(8*1+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*1+u.val)*16+j.val=128+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (16*u.val+j.val) hi)
      _ = _ := yChunk1 u j
  · calc
      _ = (yy_256[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.yy)[(8*2+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*2+u.val)*16+j.val=256+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (16*u.val+j.val) hi)
      _ = _ := yChunk2 u j
  · calc
      _ = (yy_384[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.yy)[(8*3+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*3+u.val)*16+j.val=384+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (16*u.val+j.val) hi)
      _ = _ := yChunk3 u j
  · calc
      _ = (yy_512[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.yy)[(8*4+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*4+u.val)*16+j.val=512+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (16*u.val+j.val) hi)
      _ = _ := yChunk4 u j
  · calc
      _ = (yy_640[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.yy)[(8*5+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*5+u.val)*16+j.val=640+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (16*u.val+j.val) hi)
      _ = _ := yChunk5 u j
  · calc
      _ = (yy_768[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.yy)[(8*6+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*6+u.val)*16+j.val=768+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (16*u.val+j.val) hi)
      _ = _ := yChunk6 u j
  · calc
      _ = (yy_896[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.yy)[(8*7+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*7+u.val)*16+j.val=896+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (16*u.val+j.val) hi)
      _ = _ := yChunk7 u j

private theorem yFlat : flat fastY=d1.factors.yy := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact ySize0_8
  · intro t j
    let b : Fin 8 := ⟨t.val/8,by have ht := t.isLt; omega⟩
    let u : Fin 8 := ⟨t.val%8,Nat.mod_lt _ (by decide)⟩
    have he : 8*b.val+u.val=t.val := by
      change 8*(t.val/8)+t.val%8=t.val
      exact Nat.div_add_mod t.val 8
    calc
      valueAt d1.factors.yy 16 t.val j.val =
          valueAt d1.factors.yy 16 (8*b.val+u.val) j.val :=
        congrArg (fun n : ℕ => valueAt d1.factors.yy 16 n j.val) he.symm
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
    (d1.factors.zz)[i]? = zz_0[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_0 ++ zz_128))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_2]; omega)
    _ = (zz_0)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_1]; omega)

private def zLocalRows0 : Array ℕ := #[78598727396595555521214242171735658148215312440,946909401299269433643731895754366222030420868759,737108006463273527578979817132518595573277558685,30667251024936777289162565898421275011327334403,1087069065654913286961340998431227724694497283865,576798665142011655244836262110140874324248285386,319507265661055090119576813523020371655536121601,39420057964660393012403651502784743513604616969]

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
    (d1.factors.zz)[128+i]? = zz_128[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_0 ++ zz_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_2]; omega)
    _ = (zz_128)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_1 (by omega) (by omega)

private def zLocalRows1 : Array ℕ := #[852130962484322734930958684519600876412969842099,425464041421899966229104323445002543520665840073,841227140573206404255189890469359738390991258197,175025856072558149811160534736354301170073115296,1,1009,1018081,1027243729]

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
    (d1.factors.zz)[256+i]? = zz_256[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_2 (by omega) (by omega)
    _ = (zz_256)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize2_1]; omega)

private def zLocalRows2 : Array ℕ := #[1036488922561,1045817322864049,1055229678769825441,1064726745878753869969,1074309286591662654798721,1083978070170987618691909489,1093733872802526507260136674401,1103577477657749245825477904470609]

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
    (d1.factors.zz)[384+i]? = zz_384[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_2 (by omega) (by omega)
    _ = (zz_384)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize2_1 (by omega) (by omega)

private def zLocalRows3 : Array ℕ := #[1113509674956668989037907205610844481,954458556765458771018873407352042872853670114748,188663720261148935213606212409078741925994925540,529251982457192369906013650470861445952887514952,440477068652431607941474681622713927957085406006,899042285428116710306731369959355096385059655882,1125236550139405544025073237574232872873117523272,397841393063008845856149344395076484713344851258]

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
    (d1.factors.zz)[512+i]? = zz_512[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_512 ++ zz_640))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_512)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_1]; omega)

private def zLocalRows4 : Array ℕ := #[768033115465901082397548978957798299593250029618,416859269479866396384265120100085745104603376141,1128223140615861112837660269144367593102293655811,924543434004483026137046281488430389941184620833,600771973601385233625287786396960520287398976012,305612143555653579143341720679437533369480336836,5113013499505861851051211010581897628020082212,788169186577982307124631325991092779506499576831]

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
    (d1.factors.zz)[640+i]? = zz_640[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_512 ++ zz_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_640)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_1 (by omega) (by omega)

private def zLocalRows5 : Array ℕ := #[190895172731245749261849737919417186033624201663,648414099869308427835482639421517953245296896546,687471685286391689533859215005633158457637286599,162560413251679302083765956396075863186883539569,125506283907133512402010565064548289476352848293,616859486778455151281588493304554240445272781161,89384378171332375918767191490020686674163278347,2029115012946827015531961725871122183165272112]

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
    (d1.factors.zz)[768+i]? = zz_768[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[256+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_768 ++ zz_896))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_2 (by omega) (by omega)
    _ = (zz_768)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize6_1]; omega)

private def zLocalRows6 : Array ℕ := #[267362282876977892620066749616941274646761730394,232858870857489873003964293984583706423224730700,671990724733065458500185276805697410647083814534,110136190664520187741876191423746795750722746011,1068475523258475199766204992995586700747005298353,1037991011300253732395950648247759927894292256994,348972448822081301202957519024159958896472428972,363948754987312724824060093719011886967119966162]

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
    (d1.factors.zz)[896+i]? = zz_896[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[384+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_768 ++ zz_896))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_2 (by omega) (by omega)
    _ = (zz_896)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize6_1 (by omega) (by omega)

private def zLocalRows7 : Array ℕ := #[9624608244079411718987459293031023371801918022,407549121842100875621082668995862741502388058146,590150963993399543489456983957208709033701385766,69132349906157258187268219292865922512460961802,684446724856499075831972162843882029348262407647,859577911980766690641915484526553912546990575804,141421174050135092650362893941732451071388017599,1114229967738249739231500434177810673737666840059]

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
    valueAt d1.factors.zz 16 (8*b.val+u.val) j.val =
      fastZ ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j := by
  have hi : 16*u.val+j.val < 128 := by
    have hu := u.isLt
    have hj := j.isLt
    omega
  fin_cases b
  · calc
      _ = (zz_0[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.zz)[(8*0+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*0+u.val)*16+j.val=0+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (16*u.val+j.val) hi)
      _ = _ := zChunk0 u j
  · calc
      _ = (zz_128[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.zz)[(8*1+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*1+u.val)*16+j.val=128+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (16*u.val+j.val) hi)
      _ = _ := zChunk1 u j
  · calc
      _ = (zz_256[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.zz)[(8*2+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*2+u.val)*16+j.val=256+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (16*u.val+j.val) hi)
      _ = _ := zChunk2 u j
  · calc
      _ = (zz_384[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.zz)[(8*3+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*3+u.val)*16+j.val=384+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (16*u.val+j.val) hi)
      _ = _ := zChunk3 u j
  · calc
      _ = (zz_512[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.zz)[(8*4+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*4+u.val)*16+j.val=512+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (16*u.val+j.val) hi)
      _ = _ := zChunk4 u j
  · calc
      _ = (zz_640[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.zz)[(8*5+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*5+u.val)*16+j.val=640+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (16*u.val+j.val) hi)
      _ = _ := zChunk5 u j
  · calc
      _ = (zz_768[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.zz)[(8*6+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*6+u.val)*16+j.val=768+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (16*u.val+j.val) hi)
      _ = _ := zChunk6 u j
  · calc
      _ = (zz_896[16*u.val+j.val]?.getD 0) := by
        change ((d1.factors.zz)[(8*7+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*7+u.val)*16+j.val=896+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (16*u.val+j.val) hi)
      _ = _ := zChunk7 u j

private theorem zFlat : flat fastZ=d1.factors.zz := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact zSize0_8
  · intro t j
    let b : Fin 8 := ⟨t.val/8,by have ht := t.isLt; omega⟩
    let u : Fin 8 := ⟨t.val%8,Nat.mod_lt _ (by decide)⟩
    have he : 8*b.val+u.val=t.val := by
      change 8*(t.val/8)+t.val%8=t.val
      exact Nat.div_add_mod t.val 8
    calc
      valueAt d1.factors.zz 16 t.val j.val =
          valueAt d1.factors.zz 16 (8*b.val+u.val) j.val :=
        congrArg (fun n : ℕ => valueAt d1.factors.zz 16 n j.val) he.symm
      _ = fastZ ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j :=
        zGrouped b u j
      _ = fastZ t j := congrArg (fun t' : Fin 64 => fastZ t' j) (Fin.ext he)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastA_eq : A=fastA := by
  have hy : flat fastY=d1.factors.yy := yFlat
  have hz : flat fastZ=d1.factors.zz := zFlat
  have hd : withFactors fastData fastY fastZ=d1 := by
    change withFactors d1 fastY fastZ=d1
    exact withFactors_eq d1 fastY fastZ hy hz
  unfold A
  rw [layout_eq]
  change EvenReducedCertificate.minor literalLayout d1 1
    (by decide : 0 < 64) (by decide : 0 < 16)=fastA
  rw [← hd]
  exact minor_eq literalLayout fastData 1
    (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

def fastChunk (b : Fin 8) (k : Fin 16) : Fin 120 :=
  ⟨(16*b.val+k.val)%120,Nat.mod_lt _ (by decide)⟩

theorem fastCode_of_chunks (c : ℕ) (f g : Fin 120 → ℕ)
    (hc : c=PackedProduct.packNat (base 120) g)
    (h : ∀ b : Fin 8,∀ k : Fin 16,f (fastChunk b k)=g (fastChunk b k)) :
    c=PackedProduct.packNat (base 120) f := by
  have he : f=g := by
    funext j
    let b : Fin 8 := ⟨j.val/16,by have hj := j.isLt; omega⟩
    let k : Fin 16 := ⟨j.val%16,Nat.mod_lt _ (by decide)⟩
    have H : fastChunk b k=j := by
      apply Fin.ext
      change (16*(j.val/16)+j.val%16)%120=j.val
      rw [Nat.div_add_mod,Nat.mod_eq_of_lt j.isLt]
    simpa only [H] using h b k
  rw [he]
  exact hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastCode_list : List.ofFn code=codes.toList :=
  PackedChunkedRows1009.ofFn_getD 120 codes (by decide +kernel)

#print axioms fastA_eq
#print axioms fastCode_of_chunks
#print axioms fastCode_list
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
