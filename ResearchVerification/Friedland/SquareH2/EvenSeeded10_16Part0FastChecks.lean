import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16FastLayout
import ResearchVerification.Friedland.SquareH2.ReducedFactorLookupTransport
import ResearchVerification.Friedland.SquareH2.PackedChunkedRows1009
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedData

/-! Same retained matrix, re-encoded once. Every row equality still
checks the original coefficient expression in bounded coordinate groups. -/
namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009
open EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

private def fastYRows : Array ℕ := #[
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
346713896828192880965935090305969983150921607922,
441574449411675974439394605532442311231923966212,
209258398419308915380470060380281960297000141177,
821413118783372882278910743690716916135209574185,
1518070482077998537781953288247798208634656924,
12216665629414133399046552673264335527296732004,
503747826694125149042223406738509405801599179509,
740568663326055050217306117184002215407940804848,
1079245928532005412501355141864223509745050982324,
923052877798896275913127648743258974817086012342,
37251635688379736188805968222842922648571902157,
429474692079547804542368976679680726217615749300,
806763221080214724882908287838368301711364780211,
218986368069302751189418732614810902809328271615,
642740837335544426720742433453151142114611649283,
77404217251429255676444324074483967200977370474,
149004949672346885623013466356706648336250083020,
868012387009726444049651879094305568526967504030,
103955669976970496394903648414065506603546899877,
1046144541165845498379677240174372145999031759525,
181067931505467119351349417021113786628231093871,
774980363423840589039056751144714685567204793266,
1041077736738147414753616275043475090619527700997,
1072064798672921651654382100850266885720046773980,
988918260480028549258709700478057835286230052805,
321720169338694827919369631411106398220013464419,
33760180807681553903005288325744597251230923152,
157475524327701372210246330041298079497729379019,
394135467716927184168400816911043345446697479165,
548827758307984193724003373085161920960527571209,
136730884699630905901392833061847808034335499481,
861162180614356953359892009669694858147544735505,
335309846025426418358325925508911154875461000857,
556937471792062485208011101324801260284331493175,
193792469043208756021521926334755569438082807128,
244444858022005722830849664261029974919939045029,
211758549311123523703851797313990725037857766137,
24478942315647485497858986498005071058802875668,
444440015093937222048627946059325307834534649705,
59649258485214062890081090420978749591209951706,
867407491115739381229270670682016876632226579786,
1014808891752953762737536712874736423334901343612,
900312748405715940964444588755566874140992702043,
933347063947030748402843752031972827389460881278,
1051852636335617093697939759797403518118503259559,
622255667412861283925834110829949835764263670974,
221534949263089108163500613984959217656186402237,
421867732986387060145466018763682950848289734884,
589159687729947337883109343454748126038367834897,
1128816853404777252393393363760249969926604193669,
492719622677674283659786309905275206873806577882,
994506925275783128150476665850107723845853290369
]
private def fastZRows : Array ℕ := #[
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
556667679263218597938877500408258621307981084940,
857802052706699199108574022232515989153100124235,
181204292869188676851199950444409927690467397392,
685037278467709267992138802613179342901188413514,
451708316816907603986669556007849812303688088499,
1114154103134585956804044684705365461799769424802,
959664495093227393341366647207810190252436260416,
1107711042245137536406411675809136694905982544561,
130306293976036100383070865945475091780652316384,
588273868022861049422645868499327414723986716673,
925027161671048003234103229306640349240849412164,
659549869225312339035025709057838785835377573011,
44124039080627527143400426078446563031882796342,
977515890435724050594040361412141486294373058929,
988949952334514419135514125628166479293225963255,
192832790177319594973891106243853775105829319983,
164188095177386600824649574734995386858999882742,
1093969089108921301067435796270656754955058896357,
852326994338841980525167536471811728842474813423,
1034970399206395267286413733042790872933614916999,
148121147147848964764661450117234556018441616363,
830739918884770051780624819516193972729628912938,
1027343528805594194832012314113128105479757045475,
1118435813477811585476296535818145995737861162771,
878624389951236797743768346896277666749679609848,
65597222522368672303742512571340282690880825393,
117289433519306435262434402588258130935160345227,
204097791802649963925520654928360940651796791828,
799357681572558391476703275477719426400115158235,
565333359949268882883488154301760456620186671967,
89075822955216914643049919703701630521297004008,
401171508062208365390349998436021566769472001414,
360408982397553744893645472283863711684220244646,
92827260206637343188174294743782710050951590053,
671814017440608290596786363438597077711558171949,
7304588355009658438025672860721738684712153051,
344550755527980886432465781615982629727172271978,
825721833560764155239145603579376644369630698969,
935915762969858853933092427925741687707480402801,
292629467978624464069242563805942055839906799846,
873717673178342350112593069330527943304596085324,
429611363892892531177522870275232727466004907116,
875993230124922962150652322671109501960369868065,
689622020211219114970056847011124009657306683898,
160323254261992767916021076589883854556809211263,
57221930579689674147200661801186152204786127068,
780971449673704426853173279541097389051062164787,
61279385807588769175817356146806048810255654605,
25983650217343229358545622651986281310983153933,
765432477404446774977279454599109581334695335227,
1003614087838512668693624326294938839349711088717,
889263742165193989129650738891273977120732442027
]
private def fastY : Fin 64 → Fin 16 → ℤ := packedFactor fastYRows
private def fastZ : Fin 64 → Fin 16 → ℤ := packedFactor fastZRows
private def fastData : ReducedData :=
  ⟨⟨rx_0,sx_0,#[],#[],columns_0,pivots_0⟩,own_0,coords_0⟩

def fastA : Matrix (Fin 128) (Fin 128) ℤ :=
  fastMinor literalLayout fastData 0 (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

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
    (d0.factors.yy)[i]? = yy_0[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_0 ++ yy_128))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_2]; omega)
    _ = (yy_0)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_1]; omega)

private def yLocalRows0 : Array ℕ := #[1,1009,1018081,1027243729,1036488922561,1045817322864049,1055229678769825441,1064726745878753869969]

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
    (d0.factors.yy)[128+i]? = yy_128[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_0 ++ yy_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_2]; omega)
    _ = (yy_128)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_1 (by omega) (by omega)

private def yLocalRows1 : Array ℕ := #[1074309286591662654798721,1083978070170987618691909489,1093733872802526507260136674401,1103577477657749245825477904470609,346713896828192880965935090305969983150921607922,441574449411675974439394605532442311231923966212,209258398419308915380470060380281960297000141177,821413118783372882278910743690716916135209574185]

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
    (d0.factors.yy)[256+i]? = yy_256[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_2 (by omega) (by omega)
    _ = (yy_256)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize2_1]; omega)

private def yLocalRows2 : Array ℕ := #[1518070482077998537781953288247798208634656924,12216665629414133399046552673264335527296732004,503747826694125149042223406738509405801599179509,740568663326055050217306117184002215407940804848,1079245928532005412501355141864223509745050982324,923052877798896275913127648743258974817086012342,37251635688379736188805968222842922648571902157,429474692079547804542368976679680726217615749300]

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
    (d0.factors.yy)[384+i]? = yy_384[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_2 (by omega) (by omega)
    _ = (yy_384)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize2_1 (by omega) (by omega)

private def yLocalRows3 : Array ℕ := #[806763221080214724882908287838368301711364780211,218986368069302751189418732614810902809328271615,642740837335544426720742433453151142114611649283,77404217251429255676444324074483967200977370474,149004949672346885623013466356706648336250083020,868012387009726444049651879094305568526967504030,103955669976970496394903648414065506603546899877,1046144541165845498379677240174372145999031759525]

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
    (d0.factors.yy)[512+i]? = yy_512[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_512 ++ yy_640))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_512)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_1]; omega)

private def yLocalRows4 : Array ℕ := #[181067931505467119351349417021113786628231093871,774980363423840589039056751144714685567204793266,1041077736738147414753616275043475090619527700997,1072064798672921651654382100850266885720046773980,988918260480028549258709700478057835286230052805,321720169338694827919369631411106398220013464419,33760180807681553903005288325744597251230923152,157475524327701372210246330041298079497729379019]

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
    (d0.factors.yy)[640+i]? = yy_640[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_512 ++ yy_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_640)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_1 (by omega) (by omega)

private def yLocalRows5 : Array ℕ := #[394135467716927184168400816911043345446697479165,548827758307984193724003373085161920960527571209,136730884699630905901392833061847808034335499481,861162180614356953359892009669694858147544735505,335309846025426418358325925508911154875461000857,556937471792062485208011101324801260284331493175,193792469043208756021521926334755569438082807128,244444858022005722830849664261029974919939045029]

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
    (d0.factors.yy)[768+i]? = yy_768[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[256+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_768 ++ yy_896))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_2 (by omega) (by omega)
    _ = (yy_768)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize6_1]; omega)

private def yLocalRows6 : Array ℕ := #[211758549311123523703851797313990725037857766137,24478942315647485497858986498005071058802875668,444440015093937222048627946059325307834534649705,59649258485214062890081090420978749591209951706,867407491115739381229270670682016876632226579786,1014808891752953762737536712874736423334901343612,900312748405715940964444588755566874140992702043,933347063947030748402843752031972827389460881278]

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
    (d0.factors.yy)[896+i]? = yy_896[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[384+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_768 ++ yy_896))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_2 (by omega) (by omega)
    _ = (yy_896)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize6_1 (by omega) (by omega)

private def yLocalRows7 : Array ℕ := #[1051852636335617093697939759797403518118503259559,622255667412861283925834110829949835764263670974,221534949263089108163500613984959217656186402237,421867732986387060145466018763682950848289734884,589159687729947337883109343454748126038367834897,1128816853404777252393393363760249969926604193669,492719622677674283659786309905275206873806577882,994506925275783128150476665850107723845853290369]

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
    valueAt d0.factors.yy 16 (8*b.val+u.val) j.val =
      fastY ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j := by
  have hi : 16*u.val+j.val < 128 := by
    have hu := u.isLt
    have hj := j.isLt
    omega
  fin_cases b
  · calc
      _ = (yy_0[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.yy)[(8*0+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*0+u.val)*16+j.val=0+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (16*u.val+j.val) hi)
      _ = _ := yChunk0 u j
  · calc
      _ = (yy_128[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.yy)[(8*1+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*1+u.val)*16+j.val=128+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (16*u.val+j.val) hi)
      _ = _ := yChunk1 u j
  · calc
      _ = (yy_256[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.yy)[(8*2+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*2+u.val)*16+j.val=256+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (16*u.val+j.val) hi)
      _ = _ := yChunk2 u j
  · calc
      _ = (yy_384[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.yy)[(8*3+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*3+u.val)*16+j.val=384+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (16*u.val+j.val) hi)
      _ = _ := yChunk3 u j
  · calc
      _ = (yy_512[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.yy)[(8*4+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*4+u.val)*16+j.val=512+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (16*u.val+j.val) hi)
      _ = _ := yChunk4 u j
  · calc
      _ = (yy_640[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.yy)[(8*5+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*5+u.val)*16+j.val=640+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (16*u.val+j.val) hi)
      _ = _ := yChunk5 u j
  · calc
      _ = (yy_768[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.yy)[(8*6+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*6+u.val)*16+j.val=768+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (16*u.val+j.val) hi)
      _ = _ := yChunk6 u j
  · calc
      _ = (yy_896[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.yy)[(8*7+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*7+u.val)*16+j.val=896+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (16*u.val+j.val) hi)
      _ = _ := yChunk7 u j

private theorem yFlat : flat fastY=d0.factors.yy := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact ySize0_8
  · intro t j
    let b : Fin 8 := ⟨t.val/8,by have ht := t.isLt; omega⟩
    let u : Fin 8 := ⟨t.val%8,Nat.mod_lt _ (by decide)⟩
    have he : 8*b.val+u.val=t.val := by
      change 8*(t.val/8)+t.val%8=t.val
      exact Nat.div_add_mod t.val 8
    calc
      valueAt d0.factors.yy 16 t.val j.val =
          valueAt d0.factors.yy 16 (8*b.val+u.val) j.val :=
        congrArg (fun n : ℕ => valueAt d0.factors.yy 16 n j.val) he.symm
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
    (d0.factors.zz)[i]? = zz_0[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_0 ++ zz_128))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_2]; omega)
    _ = (zz_0)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_1]; omega)

private def zLocalRows0 : Array ℕ := #[1,1009,1018081,1027243729,1036488922561,1045817322864049,1055229678769825441,1064726745878753869969]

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
    (d0.factors.zz)[128+i]? = zz_128[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_0 ++ zz_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_2]; omega)
    _ = (zz_128)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_1 (by omega) (by omega)

private def zLocalRows1 : Array ℕ := #[1074309286591662654798721,1083978070170987618691909489,1093733872802526507260136674401,1103577477657749245825477904470609,556667679263218597938877500408258621307981084940,857802052706699199108574022232515989153100124235,181204292869188676851199950444409927690467397392,685037278467709267992138802613179342901188413514]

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
    (d0.factors.zz)[256+i]? = zz_256[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_2 (by omega) (by omega)
    _ = (zz_256)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize2_1]; omega)

private def zLocalRows2 : Array ℕ := #[451708316816907603986669556007849812303688088499,1114154103134585956804044684705365461799769424802,959664495093227393341366647207810190252436260416,1107711042245137536406411675809136694905982544561,130306293976036100383070865945475091780652316384,588273868022861049422645868499327414723986716673,925027161671048003234103229306640349240849412164,659549869225312339035025709057838785835377573011]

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
    (d0.factors.zz)[384+i]? = zz_384[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_2 (by omega) (by omega)
    _ = (zz_384)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize2_1 (by omega) (by omega)

private def zLocalRows3 : Array ℕ := #[44124039080627527143400426078446563031882796342,977515890435724050594040361412141486294373058929,988949952334514419135514125628166479293225963255,192832790177319594973891106243853775105829319983,164188095177386600824649574734995386858999882742,1093969089108921301067435796270656754955058896357,852326994338841980525167536471811728842474813423,1034970399206395267286413733042790872933614916999]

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
    (d0.factors.zz)[512+i]? = zz_512[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_512 ++ zz_640))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_512)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_1]; omega)

private def zLocalRows4 : Array ℕ := #[148121147147848964764661450117234556018441616363,830739918884770051780624819516193972729628912938,1027343528805594194832012314113128105479757045475,1118435813477811585476296535818145995737861162771,878624389951236797743768346896277666749679609848,65597222522368672303742512571340282690880825393,117289433519306435262434402588258130935160345227,204097791802649963925520654928360940651796791828]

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
    (d0.factors.zz)[640+i]? = zz_640[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_512 ++ zz_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_640)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_1 (by omega) (by omega)

private def zLocalRows5 : Array ℕ := #[799357681572558391476703275477719426400115158235,565333359949268882883488154301760456620186671967,89075822955216914643049919703701630521297004008,401171508062208365390349998436021566769472001414,360408982397553744893645472283863711684220244646,92827260206637343188174294743782710050951590053,671814017440608290596786363438597077711558171949,7304588355009658438025672860721738684712153051]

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
    (d0.factors.zz)[768+i]? = zz_768[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[256+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_768 ++ zz_896))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_2 (by omega) (by omega)
    _ = (zz_768)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize6_1]; omega)

private def zLocalRows6 : Array ℕ := #[344550755527980886432465781615982629727172271978,825721833560764155239145603579376644369630698969,935915762969858853933092427925741687707480402801,292629467978624464069242563805942055839906799846,873717673178342350112593069330527943304596085324,429611363892892531177522870275232727466004907116,875993230124922962150652322671109501960369868065,689622020211219114970056847011124009657306683898]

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
    (d0.factors.zz)[896+i]? = zz_896[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[384+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_768 ++ zz_896))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_2 (by omega) (by omega)
    _ = (zz_896)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize6_1 (by omega) (by omega)

private def zLocalRows7 : Array ℕ := #[160323254261992767916021076589883854556809211263,57221930579689674147200661801186152204786127068,780971449673704426853173279541097389051062164787,61279385807588769175817356146806048810255654605,25983650217343229358545622651986281310983153933,765432477404446774977279454599109581334695335227,1003614087838512668693624326294938839349711088717,889263742165193989129650738891273977120732442027]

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
    valueAt d0.factors.zz 16 (8*b.val+u.val) j.val =
      fastZ ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j := by
  have hi : 16*u.val+j.val < 128 := by
    have hu := u.isLt
    have hj := j.isLt
    omega
  fin_cases b
  · calc
      _ = (zz_0[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.zz)[(8*0+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*0+u.val)*16+j.val=0+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (16*u.val+j.val) hi)
      _ = _ := zChunk0 u j
  · calc
      _ = (zz_128[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.zz)[(8*1+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*1+u.val)*16+j.val=128+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (16*u.val+j.val) hi)
      _ = _ := zChunk1 u j
  · calc
      _ = (zz_256[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.zz)[(8*2+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*2+u.val)*16+j.val=256+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (16*u.val+j.val) hi)
      _ = _ := zChunk2 u j
  · calc
      _ = (zz_384[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.zz)[(8*3+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*3+u.val)*16+j.val=384+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (16*u.val+j.val) hi)
      _ = _ := zChunk3 u j
  · calc
      _ = (zz_512[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.zz)[(8*4+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*4+u.val)*16+j.val=512+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (16*u.val+j.val) hi)
      _ = _ := zChunk4 u j
  · calc
      _ = (zz_640[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.zz)[(8*5+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*5+u.val)*16+j.val=640+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (16*u.val+j.val) hi)
      _ = _ := zChunk5 u j
  · calc
      _ = (zz_768[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.zz)[(8*6+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*6+u.val)*16+j.val=768+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (16*u.val+j.val) hi)
      _ = _ := zChunk6 u j
  · calc
      _ = (zz_896[16*u.val+j.val]?.getD 0) := by
        change ((d0.factors.zz)[(8*7+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*7+u.val)*16+j.val=896+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (16*u.val+j.val) hi)
      _ = _ := zChunk7 u j

private theorem zFlat : flat fastZ=d0.factors.zz := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact zSize0_8
  · intro t j
    let b : Fin 8 := ⟨t.val/8,by have ht := t.isLt; omega⟩
    let u : Fin 8 := ⟨t.val%8,Nat.mod_lt _ (by decide)⟩
    have he : 8*b.val+u.val=t.val := by
      change 8*(t.val/8)+t.val%8=t.val
      exact Nat.div_add_mod t.val 8
    calc
      valueAt d0.factors.zz 16 t.val j.val =
          valueAt d0.factors.zz 16 (8*b.val+u.val) j.val :=
        congrArg (fun n : ℕ => valueAt d0.factors.zz 16 n j.val) he.symm
      _ = fastZ ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j :=
        zGrouped b u j
      _ = fastZ t j := congrArg (fun t' : Fin 64 => fastZ t' j) (Fin.ext he)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastA_eq : A=fastA := by
  have hy : flat fastY=d0.factors.yy := yFlat
  have hz : flat fastZ=d0.factors.zz := zFlat
  have hd : withFactors fastData fastY fastZ=d0 := by
    change withFactors d0 fastY fastZ=d0
    exact withFactors_eq d0 fastY fastZ hy hz
  unfold A
  rw [layout_eq]
  change EvenReducedCertificate.minor literalLayout d0 0
    (by decide : 0 < 64) (by decide : 0 < 16)=fastA
  rw [← hd]
  exact minor_eq literalLayout fastData 0
    (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

def fastChunk (b : Fin 8) (k : Fin 16) : Fin 128 :=
  ⟨(16*b.val+k.val)%128,Nat.mod_lt _ (by decide)⟩

theorem fastCode_of_chunks (c : ℕ) (f g : Fin 128 → ℕ)
    (hc : c=PackedProduct.packNat (base 128) g)
    (h : ∀ b : Fin 8,∀ k : Fin 16,f (fastChunk b k)=g (fastChunk b k)) :
    c=PackedProduct.packNat (base 128) f := by
  have he : f=g := by
    funext j
    let b : Fin 8 := ⟨j.val/16,by have hj := j.isLt; omega⟩
    let k : Fin 16 := ⟨j.val%16,Nat.mod_lt _ (by decide)⟩
    have H : fastChunk b k=j := by
      apply Fin.ext
      change (16*(j.val/16)+j.val%16)%128=j.val
      rw [Nat.div_add_mod,Nat.mod_eq_of_lt j.isLt]
    simpa only [H] using h b k
  rw [he]
  exact hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastCode_list : List.ofFn code=codes.toList :=
  PackedChunkedRows1009.ofFn_getD 128 codes (by decide +kernel)

#print axioms fastA_eq
#print axioms fastCode_of_chunks
#print axioms fastCode_list
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
