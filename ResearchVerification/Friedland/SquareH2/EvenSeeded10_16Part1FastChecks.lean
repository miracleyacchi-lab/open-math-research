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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yChunk0 (u : Fin 8) :
    ∀ j : Fin 16, (yy_0[16*u.val+j.val]?.getD 0) =
      fastY ⟨0+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem yLookup1 (i : ℕ) (hi : i < 128) :
    (d1.factors.yy)[128+i]? = yy_128[i]? := by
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
    (d1.factors.yy)[256+i]? = yy_256[i]? := by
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
    (d1.factors.yy)[384+i]? = yy_384[i]? := by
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
    (d1.factors.yy)[512+i]? = yy_512[i]? := by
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
    (d1.factors.yy)[640+i]? = yy_640[i]? := by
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
    (d1.factors.yy)[768+i]? = yy_768[i]? := by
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
    (d1.factors.yy)[896+i]? = yy_896[i]? := by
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

private theorem yFlat : flat fastY=d1.factors.yy := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact ySize0_8
  · intro t j
    fin_cases t
    · change ((d1.factors.yy)[j.val]?.getD 0)=fastY 0 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_0[j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (j.val) hi)
        _ = _ := yChunk0 0 j
    · change ((d1.factors.yy)[16+j.val]?.getD 0)=fastY 1 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_0[16+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (16+j.val) hi)
        _ = _ := yChunk0 1 j
    · change ((d1.factors.yy)[32+j.val]?.getD 0)=fastY 2 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_0[32+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (32+j.val) hi)
        _ = _ := yChunk0 2 j
    · change ((d1.factors.yy)[48+j.val]?.getD 0)=fastY 3 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_0[48+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (48+j.val) hi)
        _ = _ := yChunk0 3 j
    · change ((d1.factors.yy)[64+j.val]?.getD 0)=fastY 4 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_0[64+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (64+j.val) hi)
        _ = _ := yChunk0 4 j
    · change ((d1.factors.yy)[80+j.val]?.getD 0)=fastY 5 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_0[80+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (80+j.val) hi)
        _ = _ := yChunk0 5 j
    · change ((d1.factors.yy)[96+j.val]?.getD 0)=fastY 6 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_0[96+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (96+j.val) hi)
        _ = _ := yChunk0 6 j
    · change ((d1.factors.yy)[112+j.val]?.getD 0)=fastY 7 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_0[112+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (112+j.val) hi)
        _ = _ := yChunk0 7 j
    · change ((d1.factors.yy)[128+j.val]?.getD 0)=fastY 8 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_128[j.val]?.getD 0) := by
          rw [show 128+j.val=128+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (j.val) hi)
        _ = _ := yChunk1 0 j
    · change ((d1.factors.yy)[144+j.val]?.getD 0)=fastY 9 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_128[16+j.val]?.getD 0) := by
          rw [show 144+j.val=128+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (16+j.val) hi)
        _ = _ := yChunk1 1 j
    · change ((d1.factors.yy)[160+j.val]?.getD 0)=fastY 10 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_128[32+j.val]?.getD 0) := by
          rw [show 160+j.val=128+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (32+j.val) hi)
        _ = _ := yChunk1 2 j
    · change ((d1.factors.yy)[176+j.val]?.getD 0)=fastY 11 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_128[48+j.val]?.getD 0) := by
          rw [show 176+j.val=128+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (48+j.val) hi)
        _ = _ := yChunk1 3 j
    · change ((d1.factors.yy)[192+j.val]?.getD 0)=fastY 12 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_128[64+j.val]?.getD 0) := by
          rw [show 192+j.val=128+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (64+j.val) hi)
        _ = _ := yChunk1 4 j
    · change ((d1.factors.yy)[208+j.val]?.getD 0)=fastY 13 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_128[80+j.val]?.getD 0) := by
          rw [show 208+j.val=128+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (80+j.val) hi)
        _ = _ := yChunk1 5 j
    · change ((d1.factors.yy)[224+j.val]?.getD 0)=fastY 14 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_128[96+j.val]?.getD 0) := by
          rw [show 224+j.val=128+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (96+j.val) hi)
        _ = _ := yChunk1 6 j
    · change ((d1.factors.yy)[240+j.val]?.getD 0)=fastY 15 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_128[112+j.val]?.getD 0) := by
          rw [show 240+j.val=128+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (112+j.val) hi)
        _ = _ := yChunk1 7 j
    · change ((d1.factors.yy)[256+j.val]?.getD 0)=fastY 16 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_256[j.val]?.getD 0) := by
          rw [show 256+j.val=256+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (j.val) hi)
        _ = _ := yChunk2 0 j
    · change ((d1.factors.yy)[272+j.val]?.getD 0)=fastY 17 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_256[16+j.val]?.getD 0) := by
          rw [show 272+j.val=256+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (16+j.val) hi)
        _ = _ := yChunk2 1 j
    · change ((d1.factors.yy)[288+j.val]?.getD 0)=fastY 18 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_256[32+j.val]?.getD 0) := by
          rw [show 288+j.val=256+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (32+j.val) hi)
        _ = _ := yChunk2 2 j
    · change ((d1.factors.yy)[304+j.val]?.getD 0)=fastY 19 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_256[48+j.val]?.getD 0) := by
          rw [show 304+j.val=256+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (48+j.val) hi)
        _ = _ := yChunk2 3 j
    · change ((d1.factors.yy)[320+j.val]?.getD 0)=fastY 20 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_256[64+j.val]?.getD 0) := by
          rw [show 320+j.val=256+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (64+j.val) hi)
        _ = _ := yChunk2 4 j
    · change ((d1.factors.yy)[336+j.val]?.getD 0)=fastY 21 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_256[80+j.val]?.getD 0) := by
          rw [show 336+j.val=256+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (80+j.val) hi)
        _ = _ := yChunk2 5 j
    · change ((d1.factors.yy)[352+j.val]?.getD 0)=fastY 22 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_256[96+j.val]?.getD 0) := by
          rw [show 352+j.val=256+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (96+j.val) hi)
        _ = _ := yChunk2 6 j
    · change ((d1.factors.yy)[368+j.val]?.getD 0)=fastY 23 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_256[112+j.val]?.getD 0) := by
          rw [show 368+j.val=256+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (112+j.val) hi)
        _ = _ := yChunk2 7 j
    · change ((d1.factors.yy)[384+j.val]?.getD 0)=fastY 24 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_384[j.val]?.getD 0) := by
          rw [show 384+j.val=384+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (j.val) hi)
        _ = _ := yChunk3 0 j
    · change ((d1.factors.yy)[400+j.val]?.getD 0)=fastY 25 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_384[16+j.val]?.getD 0) := by
          rw [show 400+j.val=384+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (16+j.val) hi)
        _ = _ := yChunk3 1 j
    · change ((d1.factors.yy)[416+j.val]?.getD 0)=fastY 26 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_384[32+j.val]?.getD 0) := by
          rw [show 416+j.val=384+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (32+j.val) hi)
        _ = _ := yChunk3 2 j
    · change ((d1.factors.yy)[432+j.val]?.getD 0)=fastY 27 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_384[48+j.val]?.getD 0) := by
          rw [show 432+j.val=384+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (48+j.val) hi)
        _ = _ := yChunk3 3 j
    · change ((d1.factors.yy)[448+j.val]?.getD 0)=fastY 28 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_384[64+j.val]?.getD 0) := by
          rw [show 448+j.val=384+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (64+j.val) hi)
        _ = _ := yChunk3 4 j
    · change ((d1.factors.yy)[464+j.val]?.getD 0)=fastY 29 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_384[80+j.val]?.getD 0) := by
          rw [show 464+j.val=384+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (80+j.val) hi)
        _ = _ := yChunk3 5 j
    · change ((d1.factors.yy)[480+j.val]?.getD 0)=fastY 30 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_384[96+j.val]?.getD 0) := by
          rw [show 480+j.val=384+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (96+j.val) hi)
        _ = _ := yChunk3 6 j
    · change ((d1.factors.yy)[496+j.val]?.getD 0)=fastY 31 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_384[112+j.val]?.getD 0) := by
          rw [show 496+j.val=384+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (112+j.val) hi)
        _ = _ := yChunk3 7 j
    · change ((d1.factors.yy)[512+j.val]?.getD 0)=fastY 32 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_512[j.val]?.getD 0) := by
          rw [show 512+j.val=512+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (j.val) hi)
        _ = _ := yChunk4 0 j
    · change ((d1.factors.yy)[528+j.val]?.getD 0)=fastY 33 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_512[16+j.val]?.getD 0) := by
          rw [show 528+j.val=512+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (16+j.val) hi)
        _ = _ := yChunk4 1 j
    · change ((d1.factors.yy)[544+j.val]?.getD 0)=fastY 34 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_512[32+j.val]?.getD 0) := by
          rw [show 544+j.val=512+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (32+j.val) hi)
        _ = _ := yChunk4 2 j
    · change ((d1.factors.yy)[560+j.val]?.getD 0)=fastY 35 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_512[48+j.val]?.getD 0) := by
          rw [show 560+j.val=512+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (48+j.val) hi)
        _ = _ := yChunk4 3 j
    · change ((d1.factors.yy)[576+j.val]?.getD 0)=fastY 36 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_512[64+j.val]?.getD 0) := by
          rw [show 576+j.val=512+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (64+j.val) hi)
        _ = _ := yChunk4 4 j
    · change ((d1.factors.yy)[592+j.val]?.getD 0)=fastY 37 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_512[80+j.val]?.getD 0) := by
          rw [show 592+j.val=512+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (80+j.val) hi)
        _ = _ := yChunk4 5 j
    · change ((d1.factors.yy)[608+j.val]?.getD 0)=fastY 38 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_512[96+j.val]?.getD 0) := by
          rw [show 608+j.val=512+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (96+j.val) hi)
        _ = _ := yChunk4 6 j
    · change ((d1.factors.yy)[624+j.val]?.getD 0)=fastY 39 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_512[112+j.val]?.getD 0) := by
          rw [show 624+j.val=512+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (112+j.val) hi)
        _ = _ := yChunk4 7 j
    · change ((d1.factors.yy)[640+j.val]?.getD 0)=fastY 40 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_640[j.val]?.getD 0) := by
          rw [show 640+j.val=640+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (j.val) hi)
        _ = _ := yChunk5 0 j
    · change ((d1.factors.yy)[656+j.val]?.getD 0)=fastY 41 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_640[16+j.val]?.getD 0) := by
          rw [show 656+j.val=640+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (16+j.val) hi)
        _ = _ := yChunk5 1 j
    · change ((d1.factors.yy)[672+j.val]?.getD 0)=fastY 42 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_640[32+j.val]?.getD 0) := by
          rw [show 672+j.val=640+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (32+j.val) hi)
        _ = _ := yChunk5 2 j
    · change ((d1.factors.yy)[688+j.val]?.getD 0)=fastY 43 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_640[48+j.val]?.getD 0) := by
          rw [show 688+j.val=640+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (48+j.val) hi)
        _ = _ := yChunk5 3 j
    · change ((d1.factors.yy)[704+j.val]?.getD 0)=fastY 44 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_640[64+j.val]?.getD 0) := by
          rw [show 704+j.val=640+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (64+j.val) hi)
        _ = _ := yChunk5 4 j
    · change ((d1.factors.yy)[720+j.val]?.getD 0)=fastY 45 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_640[80+j.val]?.getD 0) := by
          rw [show 720+j.val=640+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (80+j.val) hi)
        _ = _ := yChunk5 5 j
    · change ((d1.factors.yy)[736+j.val]?.getD 0)=fastY 46 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_640[96+j.val]?.getD 0) := by
          rw [show 736+j.val=640+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (96+j.val) hi)
        _ = _ := yChunk5 6 j
    · change ((d1.factors.yy)[752+j.val]?.getD 0)=fastY 47 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_640[112+j.val]?.getD 0) := by
          rw [show 752+j.val=640+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (112+j.val) hi)
        _ = _ := yChunk5 7 j
    · change ((d1.factors.yy)[768+j.val]?.getD 0)=fastY 48 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_768[j.val]?.getD 0) := by
          rw [show 768+j.val=768+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (j.val) hi)
        _ = _ := yChunk6 0 j
    · change ((d1.factors.yy)[784+j.val]?.getD 0)=fastY 49 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_768[16+j.val]?.getD 0) := by
          rw [show 784+j.val=768+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (16+j.val) hi)
        _ = _ := yChunk6 1 j
    · change ((d1.factors.yy)[800+j.val]?.getD 0)=fastY 50 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_768[32+j.val]?.getD 0) := by
          rw [show 800+j.val=768+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (32+j.val) hi)
        _ = _ := yChunk6 2 j
    · change ((d1.factors.yy)[816+j.val]?.getD 0)=fastY 51 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_768[48+j.val]?.getD 0) := by
          rw [show 816+j.val=768+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (48+j.val) hi)
        _ = _ := yChunk6 3 j
    · change ((d1.factors.yy)[832+j.val]?.getD 0)=fastY 52 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_768[64+j.val]?.getD 0) := by
          rw [show 832+j.val=768+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (64+j.val) hi)
        _ = _ := yChunk6 4 j
    · change ((d1.factors.yy)[848+j.val]?.getD 0)=fastY 53 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_768[80+j.val]?.getD 0) := by
          rw [show 848+j.val=768+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (80+j.val) hi)
        _ = _ := yChunk6 5 j
    · change ((d1.factors.yy)[864+j.val]?.getD 0)=fastY 54 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_768[96+j.val]?.getD 0) := by
          rw [show 864+j.val=768+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (96+j.val) hi)
        _ = _ := yChunk6 6 j
    · change ((d1.factors.yy)[880+j.val]?.getD 0)=fastY 55 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_768[112+j.val]?.getD 0) := by
          rw [show 880+j.val=768+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (112+j.val) hi)
        _ = _ := yChunk6 7 j
    · change ((d1.factors.yy)[896+j.val]?.getD 0)=fastY 56 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_896[j.val]?.getD 0) := by
          rw [show 896+j.val=896+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (j.val) hi)
        _ = _ := yChunk7 0 j
    · change ((d1.factors.yy)[912+j.val]?.getD 0)=fastY 57 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_896[16+j.val]?.getD 0) := by
          rw [show 912+j.val=896+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (16+j.val) hi)
        _ = _ := yChunk7 1 j
    · change ((d1.factors.yy)[928+j.val]?.getD 0)=fastY 58 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_896[32+j.val]?.getD 0) := by
          rw [show 928+j.val=896+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (32+j.val) hi)
        _ = _ := yChunk7 2 j
    · change ((d1.factors.yy)[944+j.val]?.getD 0)=fastY 59 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_896[48+j.val]?.getD 0) := by
          rw [show 944+j.val=896+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (48+j.val) hi)
        _ = _ := yChunk7 3 j
    · change ((d1.factors.yy)[960+j.val]?.getD 0)=fastY 60 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_896[64+j.val]?.getD 0) := by
          rw [show 960+j.val=896+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (64+j.val) hi)
        _ = _ := yChunk7 4 j
    · change ((d1.factors.yy)[976+j.val]?.getD 0)=fastY 61 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_896[80+j.val]?.getD 0) := by
          rw [show 976+j.val=896+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (80+j.val) hi)
        _ = _ := yChunk7 5 j
    · change ((d1.factors.yy)[992+j.val]?.getD 0)=fastY 62 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_896[96+j.val]?.getD 0) := by
          rw [show 992+j.val=896+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (96+j.val) hi)
        _ = _ := yChunk7 6 j
    · change ((d1.factors.yy)[1008+j.val]?.getD 0)=fastY 63 j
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
    (d1.factors.zz)[i]? = zz_0[i]? := by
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
    (d1.factors.zz)[128+i]? = zz_128[i]? := by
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
    (d1.factors.zz)[256+i]? = zz_256[i]? := by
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
    (d1.factors.zz)[384+i]? = zz_384[i]? := by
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
    (d1.factors.zz)[512+i]? = zz_512[i]? := by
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
    (d1.factors.zz)[640+i]? = zz_640[i]? := by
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
    (d1.factors.zz)[768+i]? = zz_768[i]? := by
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
    (d1.factors.zz)[896+i]? = zz_896[i]? := by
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

private theorem zFlat : flat fastZ=d1.factors.zz := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact zSize0_8
  · intro t j
    fin_cases t
    · change ((d1.factors.zz)[j.val]?.getD 0)=fastZ 0 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_0[j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (j.val) hi)
        _ = _ := zChunk0 0 j
    · change ((d1.factors.zz)[16+j.val]?.getD 0)=fastZ 1 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_0[16+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (16+j.val) hi)
        _ = _ := zChunk0 1 j
    · change ((d1.factors.zz)[32+j.val]?.getD 0)=fastZ 2 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_0[32+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (32+j.val) hi)
        _ = _ := zChunk0 2 j
    · change ((d1.factors.zz)[48+j.val]?.getD 0)=fastZ 3 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_0[48+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (48+j.val) hi)
        _ = _ := zChunk0 3 j
    · change ((d1.factors.zz)[64+j.val]?.getD 0)=fastZ 4 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_0[64+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (64+j.val) hi)
        _ = _ := zChunk0 4 j
    · change ((d1.factors.zz)[80+j.val]?.getD 0)=fastZ 5 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_0[80+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (80+j.val) hi)
        _ = _ := zChunk0 5 j
    · change ((d1.factors.zz)[96+j.val]?.getD 0)=fastZ 6 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_0[96+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (96+j.val) hi)
        _ = _ := zChunk0 6 j
    · change ((d1.factors.zz)[112+j.val]?.getD 0)=fastZ 7 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_0[112+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (112+j.val) hi)
        _ = _ := zChunk0 7 j
    · change ((d1.factors.zz)[128+j.val]?.getD 0)=fastZ 8 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_128[j.val]?.getD 0) := by
          rw [show 128+j.val=128+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (j.val) hi)
        _ = _ := zChunk1 0 j
    · change ((d1.factors.zz)[144+j.val]?.getD 0)=fastZ 9 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_128[16+j.val]?.getD 0) := by
          rw [show 144+j.val=128+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (16+j.val) hi)
        _ = _ := zChunk1 1 j
    · change ((d1.factors.zz)[160+j.val]?.getD 0)=fastZ 10 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_128[32+j.val]?.getD 0) := by
          rw [show 160+j.val=128+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (32+j.val) hi)
        _ = _ := zChunk1 2 j
    · change ((d1.factors.zz)[176+j.val]?.getD 0)=fastZ 11 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_128[48+j.val]?.getD 0) := by
          rw [show 176+j.val=128+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (48+j.val) hi)
        _ = _ := zChunk1 3 j
    · change ((d1.factors.zz)[192+j.val]?.getD 0)=fastZ 12 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_128[64+j.val]?.getD 0) := by
          rw [show 192+j.val=128+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (64+j.val) hi)
        _ = _ := zChunk1 4 j
    · change ((d1.factors.zz)[208+j.val]?.getD 0)=fastZ 13 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_128[80+j.val]?.getD 0) := by
          rw [show 208+j.val=128+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (80+j.val) hi)
        _ = _ := zChunk1 5 j
    · change ((d1.factors.zz)[224+j.val]?.getD 0)=fastZ 14 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_128[96+j.val]?.getD 0) := by
          rw [show 224+j.val=128+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (96+j.val) hi)
        _ = _ := zChunk1 6 j
    · change ((d1.factors.zz)[240+j.val]?.getD 0)=fastZ 15 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_128[112+j.val]?.getD 0) := by
          rw [show 240+j.val=128+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (112+j.val) hi)
        _ = _ := zChunk1 7 j
    · change ((d1.factors.zz)[256+j.val]?.getD 0)=fastZ 16 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_256[j.val]?.getD 0) := by
          rw [show 256+j.val=256+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (j.val) hi)
        _ = _ := zChunk2 0 j
    · change ((d1.factors.zz)[272+j.val]?.getD 0)=fastZ 17 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_256[16+j.val]?.getD 0) := by
          rw [show 272+j.val=256+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (16+j.val) hi)
        _ = _ := zChunk2 1 j
    · change ((d1.factors.zz)[288+j.val]?.getD 0)=fastZ 18 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_256[32+j.val]?.getD 0) := by
          rw [show 288+j.val=256+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (32+j.val) hi)
        _ = _ := zChunk2 2 j
    · change ((d1.factors.zz)[304+j.val]?.getD 0)=fastZ 19 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_256[48+j.val]?.getD 0) := by
          rw [show 304+j.val=256+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (48+j.val) hi)
        _ = _ := zChunk2 3 j
    · change ((d1.factors.zz)[320+j.val]?.getD 0)=fastZ 20 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_256[64+j.val]?.getD 0) := by
          rw [show 320+j.val=256+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (64+j.val) hi)
        _ = _ := zChunk2 4 j
    · change ((d1.factors.zz)[336+j.val]?.getD 0)=fastZ 21 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_256[80+j.val]?.getD 0) := by
          rw [show 336+j.val=256+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (80+j.val) hi)
        _ = _ := zChunk2 5 j
    · change ((d1.factors.zz)[352+j.val]?.getD 0)=fastZ 22 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_256[96+j.val]?.getD 0) := by
          rw [show 352+j.val=256+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (96+j.val) hi)
        _ = _ := zChunk2 6 j
    · change ((d1.factors.zz)[368+j.val]?.getD 0)=fastZ 23 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_256[112+j.val]?.getD 0) := by
          rw [show 368+j.val=256+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (112+j.val) hi)
        _ = _ := zChunk2 7 j
    · change ((d1.factors.zz)[384+j.val]?.getD 0)=fastZ 24 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_384[j.val]?.getD 0) := by
          rw [show 384+j.val=384+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (j.val) hi)
        _ = _ := zChunk3 0 j
    · change ((d1.factors.zz)[400+j.val]?.getD 0)=fastZ 25 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_384[16+j.val]?.getD 0) := by
          rw [show 400+j.val=384+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (16+j.val) hi)
        _ = _ := zChunk3 1 j
    · change ((d1.factors.zz)[416+j.val]?.getD 0)=fastZ 26 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_384[32+j.val]?.getD 0) := by
          rw [show 416+j.val=384+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (32+j.val) hi)
        _ = _ := zChunk3 2 j
    · change ((d1.factors.zz)[432+j.val]?.getD 0)=fastZ 27 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_384[48+j.val]?.getD 0) := by
          rw [show 432+j.val=384+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (48+j.val) hi)
        _ = _ := zChunk3 3 j
    · change ((d1.factors.zz)[448+j.val]?.getD 0)=fastZ 28 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_384[64+j.val]?.getD 0) := by
          rw [show 448+j.val=384+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (64+j.val) hi)
        _ = _ := zChunk3 4 j
    · change ((d1.factors.zz)[464+j.val]?.getD 0)=fastZ 29 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_384[80+j.val]?.getD 0) := by
          rw [show 464+j.val=384+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (80+j.val) hi)
        _ = _ := zChunk3 5 j
    · change ((d1.factors.zz)[480+j.val]?.getD 0)=fastZ 30 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_384[96+j.val]?.getD 0) := by
          rw [show 480+j.val=384+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (96+j.val) hi)
        _ = _ := zChunk3 6 j
    · change ((d1.factors.zz)[496+j.val]?.getD 0)=fastZ 31 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_384[112+j.val]?.getD 0) := by
          rw [show 496+j.val=384+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (112+j.val) hi)
        _ = _ := zChunk3 7 j
    · change ((d1.factors.zz)[512+j.val]?.getD 0)=fastZ 32 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_512[j.val]?.getD 0) := by
          rw [show 512+j.val=512+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (j.val) hi)
        _ = _ := zChunk4 0 j
    · change ((d1.factors.zz)[528+j.val]?.getD 0)=fastZ 33 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_512[16+j.val]?.getD 0) := by
          rw [show 528+j.val=512+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (16+j.val) hi)
        _ = _ := zChunk4 1 j
    · change ((d1.factors.zz)[544+j.val]?.getD 0)=fastZ 34 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_512[32+j.val]?.getD 0) := by
          rw [show 544+j.val=512+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (32+j.val) hi)
        _ = _ := zChunk4 2 j
    · change ((d1.factors.zz)[560+j.val]?.getD 0)=fastZ 35 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_512[48+j.val]?.getD 0) := by
          rw [show 560+j.val=512+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (48+j.val) hi)
        _ = _ := zChunk4 3 j
    · change ((d1.factors.zz)[576+j.val]?.getD 0)=fastZ 36 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_512[64+j.val]?.getD 0) := by
          rw [show 576+j.val=512+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (64+j.val) hi)
        _ = _ := zChunk4 4 j
    · change ((d1.factors.zz)[592+j.val]?.getD 0)=fastZ 37 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_512[80+j.val]?.getD 0) := by
          rw [show 592+j.val=512+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (80+j.val) hi)
        _ = _ := zChunk4 5 j
    · change ((d1.factors.zz)[608+j.val]?.getD 0)=fastZ 38 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_512[96+j.val]?.getD 0) := by
          rw [show 608+j.val=512+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (96+j.val) hi)
        _ = _ := zChunk4 6 j
    · change ((d1.factors.zz)[624+j.val]?.getD 0)=fastZ 39 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_512[112+j.val]?.getD 0) := by
          rw [show 624+j.val=512+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (112+j.val) hi)
        _ = _ := zChunk4 7 j
    · change ((d1.factors.zz)[640+j.val]?.getD 0)=fastZ 40 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_640[j.val]?.getD 0) := by
          rw [show 640+j.val=640+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (j.val) hi)
        _ = _ := zChunk5 0 j
    · change ((d1.factors.zz)[656+j.val]?.getD 0)=fastZ 41 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_640[16+j.val]?.getD 0) := by
          rw [show 656+j.val=640+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (16+j.val) hi)
        _ = _ := zChunk5 1 j
    · change ((d1.factors.zz)[672+j.val]?.getD 0)=fastZ 42 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_640[32+j.val]?.getD 0) := by
          rw [show 672+j.val=640+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (32+j.val) hi)
        _ = _ := zChunk5 2 j
    · change ((d1.factors.zz)[688+j.val]?.getD 0)=fastZ 43 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_640[48+j.val]?.getD 0) := by
          rw [show 688+j.val=640+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (48+j.val) hi)
        _ = _ := zChunk5 3 j
    · change ((d1.factors.zz)[704+j.val]?.getD 0)=fastZ 44 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_640[64+j.val]?.getD 0) := by
          rw [show 704+j.val=640+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (64+j.val) hi)
        _ = _ := zChunk5 4 j
    · change ((d1.factors.zz)[720+j.val]?.getD 0)=fastZ 45 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_640[80+j.val]?.getD 0) := by
          rw [show 720+j.val=640+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (80+j.val) hi)
        _ = _ := zChunk5 5 j
    · change ((d1.factors.zz)[736+j.val]?.getD 0)=fastZ 46 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_640[96+j.val]?.getD 0) := by
          rw [show 736+j.val=640+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (96+j.val) hi)
        _ = _ := zChunk5 6 j
    · change ((d1.factors.zz)[752+j.val]?.getD 0)=fastZ 47 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_640[112+j.val]?.getD 0) := by
          rw [show 752+j.val=640+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (112+j.val) hi)
        _ = _ := zChunk5 7 j
    · change ((d1.factors.zz)[768+j.val]?.getD 0)=fastZ 48 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_768[j.val]?.getD 0) := by
          rw [show 768+j.val=768+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (j.val) hi)
        _ = _ := zChunk6 0 j
    · change ((d1.factors.zz)[784+j.val]?.getD 0)=fastZ 49 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_768[16+j.val]?.getD 0) := by
          rw [show 784+j.val=768+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (16+j.val) hi)
        _ = _ := zChunk6 1 j
    · change ((d1.factors.zz)[800+j.val]?.getD 0)=fastZ 50 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_768[32+j.val]?.getD 0) := by
          rw [show 800+j.val=768+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (32+j.val) hi)
        _ = _ := zChunk6 2 j
    · change ((d1.factors.zz)[816+j.val]?.getD 0)=fastZ 51 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_768[48+j.val]?.getD 0) := by
          rw [show 816+j.val=768+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (48+j.val) hi)
        _ = _ := zChunk6 3 j
    · change ((d1.factors.zz)[832+j.val]?.getD 0)=fastZ 52 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_768[64+j.val]?.getD 0) := by
          rw [show 832+j.val=768+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (64+j.val) hi)
        _ = _ := zChunk6 4 j
    · change ((d1.factors.zz)[848+j.val]?.getD 0)=fastZ 53 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_768[80+j.val]?.getD 0) := by
          rw [show 848+j.val=768+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (80+j.val) hi)
        _ = _ := zChunk6 5 j
    · change ((d1.factors.zz)[864+j.val]?.getD 0)=fastZ 54 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_768[96+j.val]?.getD 0) := by
          rw [show 864+j.val=768+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (96+j.val) hi)
        _ = _ := zChunk6 6 j
    · change ((d1.factors.zz)[880+j.val]?.getD 0)=fastZ 55 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_768[112+j.val]?.getD 0) := by
          rw [show 880+j.val=768+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (112+j.val) hi)
        _ = _ := zChunk6 7 j
    · change ((d1.factors.zz)[896+j.val]?.getD 0)=fastZ 56 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_896[j.val]?.getD 0) := by
          rw [show 896+j.val=896+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (j.val) hi)
        _ = _ := zChunk7 0 j
    · change ((d1.factors.zz)[912+j.val]?.getD 0)=fastZ 57 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_896[16+j.val]?.getD 0) := by
          rw [show 912+j.val=896+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (16+j.val) hi)
        _ = _ := zChunk7 1 j
    · change ((d1.factors.zz)[928+j.val]?.getD 0)=fastZ 58 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_896[32+j.val]?.getD 0) := by
          rw [show 928+j.val=896+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (32+j.val) hi)
        _ = _ := zChunk7 2 j
    · change ((d1.factors.zz)[944+j.val]?.getD 0)=fastZ 59 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_896[48+j.val]?.getD 0) := by
          rw [show 944+j.val=896+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (48+j.val) hi)
        _ = _ := zChunk7 3 j
    · change ((d1.factors.zz)[960+j.val]?.getD 0)=fastZ 60 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_896[64+j.val]?.getD 0) := by
          rw [show 960+j.val=896+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (64+j.val) hi)
        _ = _ := zChunk7 4 j
    · change ((d1.factors.zz)[976+j.val]?.getD 0)=fastZ 61 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_896[80+j.val]?.getD 0) := by
          rw [show 976+j.val=896+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (80+j.val) hi)
        _ = _ := zChunk7 5 j
    · change ((d1.factors.zz)[992+j.val]?.getD 0)=fastZ 62 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_896[96+j.val]?.getD 0) := by
          rw [show 992+j.val=896+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (96+j.val) hi)
        _ = _ := zChunk7 6 j
    · change ((d1.factors.zz)[1008+j.val]?.getD 0)=fastZ 63 j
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
