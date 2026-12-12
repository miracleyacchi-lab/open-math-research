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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yChunk0 (u : Fin 8) :
    ∀ j : Fin 16, (yy_0[16*u.val+j.val]?.getD 0) =
      fastY ⟨0+u.val,by have hu := u.isLt; omega⟩ j := by
  fin_cases u <;> decide +kernel

private theorem yLookup1 (i : ℕ) (hi : i < 128) :
    (d0.factors.yy)[128+i]? = yy_128[i]? := by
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
    (d0.factors.yy)[256+i]? = yy_256[i]? := by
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
    (d0.factors.yy)[384+i]? = yy_384[i]? := by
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
    (d0.factors.yy)[512+i]? = yy_512[i]? := by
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
    (d0.factors.yy)[640+i]? = yy_640[i]? := by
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
    (d0.factors.yy)[768+i]? = yy_768[i]? := by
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
    (d0.factors.yy)[896+i]? = yy_896[i]? := by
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

private theorem yFlat : flat fastY=d0.factors.yy := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact ySize0_8
  · intro t j
    fin_cases t
    · change ((d0.factors.yy)[j.val]?.getD 0)=fastY 0 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_0[j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (j.val) hi)
        _ = _ := yChunk0 0 j
    · change ((d0.factors.yy)[16+j.val]?.getD 0)=fastY 1 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_0[16+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (16+j.val) hi)
        _ = _ := yChunk0 1 j
    · change ((d0.factors.yy)[32+j.val]?.getD 0)=fastY 2 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_0[32+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (32+j.val) hi)
        _ = _ := yChunk0 2 j
    · change ((d0.factors.yy)[48+j.val]?.getD 0)=fastY 3 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_0[48+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (48+j.val) hi)
        _ = _ := yChunk0 3 j
    · change ((d0.factors.yy)[64+j.val]?.getD 0)=fastY 4 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_0[64+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (64+j.val) hi)
        _ = _ := yChunk0 4 j
    · change ((d0.factors.yy)[80+j.val]?.getD 0)=fastY 5 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_0[80+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (80+j.val) hi)
        _ = _ := yChunk0 5 j
    · change ((d0.factors.yy)[96+j.val]?.getD 0)=fastY 6 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_0[96+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (96+j.val) hi)
        _ = _ := yChunk0 6 j
    · change ((d0.factors.yy)[112+j.val]?.getD 0)=fastY 7 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_0[112+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (112+j.val) hi)
        _ = _ := yChunk0 7 j
    · change ((d0.factors.yy)[128+j.val]?.getD 0)=fastY 8 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_128[j.val]?.getD 0) := by
          rw [show 128+j.val=128+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (j.val) hi)
        _ = _ := yChunk1 0 j
    · change ((d0.factors.yy)[144+j.val]?.getD 0)=fastY 9 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_128[16+j.val]?.getD 0) := by
          rw [show 144+j.val=128+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (16+j.val) hi)
        _ = _ := yChunk1 1 j
    · change ((d0.factors.yy)[160+j.val]?.getD 0)=fastY 10 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_128[32+j.val]?.getD 0) := by
          rw [show 160+j.val=128+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (32+j.val) hi)
        _ = _ := yChunk1 2 j
    · change ((d0.factors.yy)[176+j.val]?.getD 0)=fastY 11 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_128[48+j.val]?.getD 0) := by
          rw [show 176+j.val=128+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (48+j.val) hi)
        _ = _ := yChunk1 3 j
    · change ((d0.factors.yy)[192+j.val]?.getD 0)=fastY 12 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_128[64+j.val]?.getD 0) := by
          rw [show 192+j.val=128+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (64+j.val) hi)
        _ = _ := yChunk1 4 j
    · change ((d0.factors.yy)[208+j.val]?.getD 0)=fastY 13 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_128[80+j.val]?.getD 0) := by
          rw [show 208+j.val=128+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (80+j.val) hi)
        _ = _ := yChunk1 5 j
    · change ((d0.factors.yy)[224+j.val]?.getD 0)=fastY 14 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_128[96+j.val]?.getD 0) := by
          rw [show 224+j.val=128+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (96+j.val) hi)
        _ = _ := yChunk1 6 j
    · change ((d0.factors.yy)[240+j.val]?.getD 0)=fastY 15 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_128[112+j.val]?.getD 0) := by
          rw [show 240+j.val=128+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (112+j.val) hi)
        _ = _ := yChunk1 7 j
    · change ((d0.factors.yy)[256+j.val]?.getD 0)=fastY 16 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_256[j.val]?.getD 0) := by
          rw [show 256+j.val=256+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (j.val) hi)
        _ = _ := yChunk2 0 j
    · change ((d0.factors.yy)[272+j.val]?.getD 0)=fastY 17 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_256[16+j.val]?.getD 0) := by
          rw [show 272+j.val=256+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (16+j.val) hi)
        _ = _ := yChunk2 1 j
    · change ((d0.factors.yy)[288+j.val]?.getD 0)=fastY 18 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_256[32+j.val]?.getD 0) := by
          rw [show 288+j.val=256+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (32+j.val) hi)
        _ = _ := yChunk2 2 j
    · change ((d0.factors.yy)[304+j.val]?.getD 0)=fastY 19 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_256[48+j.val]?.getD 0) := by
          rw [show 304+j.val=256+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (48+j.val) hi)
        _ = _ := yChunk2 3 j
    · change ((d0.factors.yy)[320+j.val]?.getD 0)=fastY 20 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_256[64+j.val]?.getD 0) := by
          rw [show 320+j.val=256+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (64+j.val) hi)
        _ = _ := yChunk2 4 j
    · change ((d0.factors.yy)[336+j.val]?.getD 0)=fastY 21 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_256[80+j.val]?.getD 0) := by
          rw [show 336+j.val=256+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (80+j.val) hi)
        _ = _ := yChunk2 5 j
    · change ((d0.factors.yy)[352+j.val]?.getD 0)=fastY 22 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_256[96+j.val]?.getD 0) := by
          rw [show 352+j.val=256+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (96+j.val) hi)
        _ = _ := yChunk2 6 j
    · change ((d0.factors.yy)[368+j.val]?.getD 0)=fastY 23 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_256[112+j.val]?.getD 0) := by
          rw [show 368+j.val=256+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (112+j.val) hi)
        _ = _ := yChunk2 7 j
    · change ((d0.factors.yy)[384+j.val]?.getD 0)=fastY 24 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_384[j.val]?.getD 0) := by
          rw [show 384+j.val=384+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (j.val) hi)
        _ = _ := yChunk3 0 j
    · change ((d0.factors.yy)[400+j.val]?.getD 0)=fastY 25 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_384[16+j.val]?.getD 0) := by
          rw [show 400+j.val=384+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (16+j.val) hi)
        _ = _ := yChunk3 1 j
    · change ((d0.factors.yy)[416+j.val]?.getD 0)=fastY 26 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_384[32+j.val]?.getD 0) := by
          rw [show 416+j.val=384+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (32+j.val) hi)
        _ = _ := yChunk3 2 j
    · change ((d0.factors.yy)[432+j.val]?.getD 0)=fastY 27 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_384[48+j.val]?.getD 0) := by
          rw [show 432+j.val=384+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (48+j.val) hi)
        _ = _ := yChunk3 3 j
    · change ((d0.factors.yy)[448+j.val]?.getD 0)=fastY 28 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_384[64+j.val]?.getD 0) := by
          rw [show 448+j.val=384+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (64+j.val) hi)
        _ = _ := yChunk3 4 j
    · change ((d0.factors.yy)[464+j.val]?.getD 0)=fastY 29 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_384[80+j.val]?.getD 0) := by
          rw [show 464+j.val=384+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (80+j.val) hi)
        _ = _ := yChunk3 5 j
    · change ((d0.factors.yy)[480+j.val]?.getD 0)=fastY 30 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_384[96+j.val]?.getD 0) := by
          rw [show 480+j.val=384+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (96+j.val) hi)
        _ = _ := yChunk3 6 j
    · change ((d0.factors.yy)[496+j.val]?.getD 0)=fastY 31 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_384[112+j.val]?.getD 0) := by
          rw [show 496+j.val=384+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (112+j.val) hi)
        _ = _ := yChunk3 7 j
    · change ((d0.factors.yy)[512+j.val]?.getD 0)=fastY 32 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_512[j.val]?.getD 0) := by
          rw [show 512+j.val=512+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (j.val) hi)
        _ = _ := yChunk4 0 j
    · change ((d0.factors.yy)[528+j.val]?.getD 0)=fastY 33 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_512[16+j.val]?.getD 0) := by
          rw [show 528+j.val=512+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (16+j.val) hi)
        _ = _ := yChunk4 1 j
    · change ((d0.factors.yy)[544+j.val]?.getD 0)=fastY 34 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_512[32+j.val]?.getD 0) := by
          rw [show 544+j.val=512+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (32+j.val) hi)
        _ = _ := yChunk4 2 j
    · change ((d0.factors.yy)[560+j.val]?.getD 0)=fastY 35 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_512[48+j.val]?.getD 0) := by
          rw [show 560+j.val=512+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (48+j.val) hi)
        _ = _ := yChunk4 3 j
    · change ((d0.factors.yy)[576+j.val]?.getD 0)=fastY 36 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_512[64+j.val]?.getD 0) := by
          rw [show 576+j.val=512+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (64+j.val) hi)
        _ = _ := yChunk4 4 j
    · change ((d0.factors.yy)[592+j.val]?.getD 0)=fastY 37 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_512[80+j.val]?.getD 0) := by
          rw [show 592+j.val=512+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (80+j.val) hi)
        _ = _ := yChunk4 5 j
    · change ((d0.factors.yy)[608+j.val]?.getD 0)=fastY 38 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_512[96+j.val]?.getD 0) := by
          rw [show 608+j.val=512+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (96+j.val) hi)
        _ = _ := yChunk4 6 j
    · change ((d0.factors.yy)[624+j.val]?.getD 0)=fastY 39 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_512[112+j.val]?.getD 0) := by
          rw [show 624+j.val=512+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (112+j.val) hi)
        _ = _ := yChunk4 7 j
    · change ((d0.factors.yy)[640+j.val]?.getD 0)=fastY 40 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_640[j.val]?.getD 0) := by
          rw [show 640+j.val=640+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (j.val) hi)
        _ = _ := yChunk5 0 j
    · change ((d0.factors.yy)[656+j.val]?.getD 0)=fastY 41 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_640[16+j.val]?.getD 0) := by
          rw [show 656+j.val=640+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (16+j.val) hi)
        _ = _ := yChunk5 1 j
    · change ((d0.factors.yy)[672+j.val]?.getD 0)=fastY 42 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_640[32+j.val]?.getD 0) := by
          rw [show 672+j.val=640+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (32+j.val) hi)
        _ = _ := yChunk5 2 j
    · change ((d0.factors.yy)[688+j.val]?.getD 0)=fastY 43 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_640[48+j.val]?.getD 0) := by
          rw [show 688+j.val=640+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (48+j.val) hi)
        _ = _ := yChunk5 3 j
    · change ((d0.factors.yy)[704+j.val]?.getD 0)=fastY 44 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_640[64+j.val]?.getD 0) := by
          rw [show 704+j.val=640+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (64+j.val) hi)
        _ = _ := yChunk5 4 j
    · change ((d0.factors.yy)[720+j.val]?.getD 0)=fastY 45 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_640[80+j.val]?.getD 0) := by
          rw [show 720+j.val=640+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (80+j.val) hi)
        _ = _ := yChunk5 5 j
    · change ((d0.factors.yy)[736+j.val]?.getD 0)=fastY 46 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_640[96+j.val]?.getD 0) := by
          rw [show 736+j.val=640+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (96+j.val) hi)
        _ = _ := yChunk5 6 j
    · change ((d0.factors.yy)[752+j.val]?.getD 0)=fastY 47 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_640[112+j.val]?.getD 0) := by
          rw [show 752+j.val=640+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (112+j.val) hi)
        _ = _ := yChunk5 7 j
    · change ((d0.factors.yy)[768+j.val]?.getD 0)=fastY 48 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_768[j.val]?.getD 0) := by
          rw [show 768+j.val=768+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (j.val) hi)
        _ = _ := yChunk6 0 j
    · change ((d0.factors.yy)[784+j.val]?.getD 0)=fastY 49 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_768[16+j.val]?.getD 0) := by
          rw [show 784+j.val=768+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (16+j.val) hi)
        _ = _ := yChunk6 1 j
    · change ((d0.factors.yy)[800+j.val]?.getD 0)=fastY 50 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_768[32+j.val]?.getD 0) := by
          rw [show 800+j.val=768+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (32+j.val) hi)
        _ = _ := yChunk6 2 j
    · change ((d0.factors.yy)[816+j.val]?.getD 0)=fastY 51 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_768[48+j.val]?.getD 0) := by
          rw [show 816+j.val=768+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (48+j.val) hi)
        _ = _ := yChunk6 3 j
    · change ((d0.factors.yy)[832+j.val]?.getD 0)=fastY 52 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_768[64+j.val]?.getD 0) := by
          rw [show 832+j.val=768+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (64+j.val) hi)
        _ = _ := yChunk6 4 j
    · change ((d0.factors.yy)[848+j.val]?.getD 0)=fastY 53 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_768[80+j.val]?.getD 0) := by
          rw [show 848+j.val=768+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (80+j.val) hi)
        _ = _ := yChunk6 5 j
    · change ((d0.factors.yy)[864+j.val]?.getD 0)=fastY 54 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_768[96+j.val]?.getD 0) := by
          rw [show 864+j.val=768+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (96+j.val) hi)
        _ = _ := yChunk6 6 j
    · change ((d0.factors.yy)[880+j.val]?.getD 0)=fastY 55 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (yy_768[112+j.val]?.getD 0) := by
          rw [show 880+j.val=768+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (112+j.val) hi)
        _ = _ := yChunk6 7 j
    · change ((d0.factors.yy)[896+j.val]?.getD 0)=fastY 56 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (yy_896[j.val]?.getD 0) := by
          rw [show 896+j.val=896+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (j.val) hi)
        _ = _ := yChunk7 0 j
    · change ((d0.factors.yy)[912+j.val]?.getD 0)=fastY 57 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (yy_896[16+j.val]?.getD 0) := by
          rw [show 912+j.val=896+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (16+j.val) hi)
        _ = _ := yChunk7 1 j
    · change ((d0.factors.yy)[928+j.val]?.getD 0)=fastY 58 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (yy_896[32+j.val]?.getD 0) := by
          rw [show 928+j.val=896+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (32+j.val) hi)
        _ = _ := yChunk7 2 j
    · change ((d0.factors.yy)[944+j.val]?.getD 0)=fastY 59 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (yy_896[48+j.val]?.getD 0) := by
          rw [show 944+j.val=896+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (48+j.val) hi)
        _ = _ := yChunk7 3 j
    · change ((d0.factors.yy)[960+j.val]?.getD 0)=fastY 60 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (yy_896[64+j.val]?.getD 0) := by
          rw [show 960+j.val=896+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (64+j.val) hi)
        _ = _ := yChunk7 4 j
    · change ((d0.factors.yy)[976+j.val]?.getD 0)=fastY 61 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (yy_896[80+j.val]?.getD 0) := by
          rw [show 976+j.val=896+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (80+j.val) hi)
        _ = _ := yChunk7 5 j
    · change ((d0.factors.yy)[992+j.val]?.getD 0)=fastY 62 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (yy_896[96+j.val]?.getD 0) := by
          rw [show 992+j.val=896+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (96+j.val) hi)
        _ = _ := yChunk7 6 j
    · change ((d0.factors.yy)[1008+j.val]?.getD 0)=fastY 63 j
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
    (d0.factors.zz)[i]? = zz_0[i]? := by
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
    (d0.factors.zz)[128+i]? = zz_128[i]? := by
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
    (d0.factors.zz)[256+i]? = zz_256[i]? := by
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
    (d0.factors.zz)[384+i]? = zz_384[i]? := by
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
    (d0.factors.zz)[512+i]? = zz_512[i]? := by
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
    (d0.factors.zz)[640+i]? = zz_640[i]? := by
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
    (d0.factors.zz)[768+i]? = zz_768[i]? := by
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
    (d0.factors.zz)[896+i]? = zz_896[i]? := by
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

private theorem zFlat : flat fastZ=d0.factors.zz := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact zSize0_8
  · intro t j
    fin_cases t
    · change ((d0.factors.zz)[j.val]?.getD 0)=fastZ 0 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_0[j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (j.val) hi)
        _ = _ := zChunk0 0 j
    · change ((d0.factors.zz)[16+j.val]?.getD 0)=fastZ 1 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_0[16+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (16+j.val) hi)
        _ = _ := zChunk0 1 j
    · change ((d0.factors.zz)[32+j.val]?.getD 0)=fastZ 2 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_0[32+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (32+j.val) hi)
        _ = _ := zChunk0 2 j
    · change ((d0.factors.zz)[48+j.val]?.getD 0)=fastZ 3 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_0[48+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (48+j.val) hi)
        _ = _ := zChunk0 3 j
    · change ((d0.factors.zz)[64+j.val]?.getD 0)=fastZ 4 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_0[64+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (64+j.val) hi)
        _ = _ := zChunk0 4 j
    · change ((d0.factors.zz)[80+j.val]?.getD 0)=fastZ 5 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_0[80+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (80+j.val) hi)
        _ = _ := zChunk0 5 j
    · change ((d0.factors.zz)[96+j.val]?.getD 0)=fastZ 6 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_0[96+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (96+j.val) hi)
        _ = _ := zChunk0 6 j
    · change ((d0.factors.zz)[112+j.val]?.getD 0)=fastZ 7 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_0[112+j.val]?.getD 0) := by
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (112+j.val) hi)
        _ = _ := zChunk0 7 j
    · change ((d0.factors.zz)[128+j.val]?.getD 0)=fastZ 8 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_128[j.val]?.getD 0) := by
          rw [show 128+j.val=128+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (j.val) hi)
        _ = _ := zChunk1 0 j
    · change ((d0.factors.zz)[144+j.val]?.getD 0)=fastZ 9 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_128[16+j.val]?.getD 0) := by
          rw [show 144+j.val=128+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (16+j.val) hi)
        _ = _ := zChunk1 1 j
    · change ((d0.factors.zz)[160+j.val]?.getD 0)=fastZ 10 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_128[32+j.val]?.getD 0) := by
          rw [show 160+j.val=128+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (32+j.val) hi)
        _ = _ := zChunk1 2 j
    · change ((d0.factors.zz)[176+j.val]?.getD 0)=fastZ 11 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_128[48+j.val]?.getD 0) := by
          rw [show 176+j.val=128+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (48+j.val) hi)
        _ = _ := zChunk1 3 j
    · change ((d0.factors.zz)[192+j.val]?.getD 0)=fastZ 12 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_128[64+j.val]?.getD 0) := by
          rw [show 192+j.val=128+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (64+j.val) hi)
        _ = _ := zChunk1 4 j
    · change ((d0.factors.zz)[208+j.val]?.getD 0)=fastZ 13 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_128[80+j.val]?.getD 0) := by
          rw [show 208+j.val=128+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (80+j.val) hi)
        _ = _ := zChunk1 5 j
    · change ((d0.factors.zz)[224+j.val]?.getD 0)=fastZ 14 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_128[96+j.val]?.getD 0) := by
          rw [show 224+j.val=128+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (96+j.val) hi)
        _ = _ := zChunk1 6 j
    · change ((d0.factors.zz)[240+j.val]?.getD 0)=fastZ 15 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_128[112+j.val]?.getD 0) := by
          rw [show 240+j.val=128+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (112+j.val) hi)
        _ = _ := zChunk1 7 j
    · change ((d0.factors.zz)[256+j.val]?.getD 0)=fastZ 16 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_256[j.val]?.getD 0) := by
          rw [show 256+j.val=256+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (j.val) hi)
        _ = _ := zChunk2 0 j
    · change ((d0.factors.zz)[272+j.val]?.getD 0)=fastZ 17 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_256[16+j.val]?.getD 0) := by
          rw [show 272+j.val=256+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (16+j.val) hi)
        _ = _ := zChunk2 1 j
    · change ((d0.factors.zz)[288+j.val]?.getD 0)=fastZ 18 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_256[32+j.val]?.getD 0) := by
          rw [show 288+j.val=256+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (32+j.val) hi)
        _ = _ := zChunk2 2 j
    · change ((d0.factors.zz)[304+j.val]?.getD 0)=fastZ 19 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_256[48+j.val]?.getD 0) := by
          rw [show 304+j.val=256+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (48+j.val) hi)
        _ = _ := zChunk2 3 j
    · change ((d0.factors.zz)[320+j.val]?.getD 0)=fastZ 20 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_256[64+j.val]?.getD 0) := by
          rw [show 320+j.val=256+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (64+j.val) hi)
        _ = _ := zChunk2 4 j
    · change ((d0.factors.zz)[336+j.val]?.getD 0)=fastZ 21 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_256[80+j.val]?.getD 0) := by
          rw [show 336+j.val=256+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (80+j.val) hi)
        _ = _ := zChunk2 5 j
    · change ((d0.factors.zz)[352+j.val]?.getD 0)=fastZ 22 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_256[96+j.val]?.getD 0) := by
          rw [show 352+j.val=256+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (96+j.val) hi)
        _ = _ := zChunk2 6 j
    · change ((d0.factors.zz)[368+j.val]?.getD 0)=fastZ 23 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_256[112+j.val]?.getD 0) := by
          rw [show 368+j.val=256+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (112+j.val) hi)
        _ = _ := zChunk2 7 j
    · change ((d0.factors.zz)[384+j.val]?.getD 0)=fastZ 24 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_384[j.val]?.getD 0) := by
          rw [show 384+j.val=384+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (j.val) hi)
        _ = _ := zChunk3 0 j
    · change ((d0.factors.zz)[400+j.val]?.getD 0)=fastZ 25 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_384[16+j.val]?.getD 0) := by
          rw [show 400+j.val=384+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (16+j.val) hi)
        _ = _ := zChunk3 1 j
    · change ((d0.factors.zz)[416+j.val]?.getD 0)=fastZ 26 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_384[32+j.val]?.getD 0) := by
          rw [show 416+j.val=384+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (32+j.val) hi)
        _ = _ := zChunk3 2 j
    · change ((d0.factors.zz)[432+j.val]?.getD 0)=fastZ 27 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_384[48+j.val]?.getD 0) := by
          rw [show 432+j.val=384+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (48+j.val) hi)
        _ = _ := zChunk3 3 j
    · change ((d0.factors.zz)[448+j.val]?.getD 0)=fastZ 28 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_384[64+j.val]?.getD 0) := by
          rw [show 448+j.val=384+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (64+j.val) hi)
        _ = _ := zChunk3 4 j
    · change ((d0.factors.zz)[464+j.val]?.getD 0)=fastZ 29 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_384[80+j.val]?.getD 0) := by
          rw [show 464+j.val=384+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (80+j.val) hi)
        _ = _ := zChunk3 5 j
    · change ((d0.factors.zz)[480+j.val]?.getD 0)=fastZ 30 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_384[96+j.val]?.getD 0) := by
          rw [show 480+j.val=384+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (96+j.val) hi)
        _ = _ := zChunk3 6 j
    · change ((d0.factors.zz)[496+j.val]?.getD 0)=fastZ 31 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_384[112+j.val]?.getD 0) := by
          rw [show 496+j.val=384+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (112+j.val) hi)
        _ = _ := zChunk3 7 j
    · change ((d0.factors.zz)[512+j.val]?.getD 0)=fastZ 32 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_512[j.val]?.getD 0) := by
          rw [show 512+j.val=512+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (j.val) hi)
        _ = _ := zChunk4 0 j
    · change ((d0.factors.zz)[528+j.val]?.getD 0)=fastZ 33 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_512[16+j.val]?.getD 0) := by
          rw [show 528+j.val=512+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (16+j.val) hi)
        _ = _ := zChunk4 1 j
    · change ((d0.factors.zz)[544+j.val]?.getD 0)=fastZ 34 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_512[32+j.val]?.getD 0) := by
          rw [show 544+j.val=512+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (32+j.val) hi)
        _ = _ := zChunk4 2 j
    · change ((d0.factors.zz)[560+j.val]?.getD 0)=fastZ 35 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_512[48+j.val]?.getD 0) := by
          rw [show 560+j.val=512+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (48+j.val) hi)
        _ = _ := zChunk4 3 j
    · change ((d0.factors.zz)[576+j.val]?.getD 0)=fastZ 36 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_512[64+j.val]?.getD 0) := by
          rw [show 576+j.val=512+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (64+j.val) hi)
        _ = _ := zChunk4 4 j
    · change ((d0.factors.zz)[592+j.val]?.getD 0)=fastZ 37 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_512[80+j.val]?.getD 0) := by
          rw [show 592+j.val=512+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (80+j.val) hi)
        _ = _ := zChunk4 5 j
    · change ((d0.factors.zz)[608+j.val]?.getD 0)=fastZ 38 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_512[96+j.val]?.getD 0) := by
          rw [show 608+j.val=512+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (96+j.val) hi)
        _ = _ := zChunk4 6 j
    · change ((d0.factors.zz)[624+j.val]?.getD 0)=fastZ 39 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_512[112+j.val]?.getD 0) := by
          rw [show 624+j.val=512+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (112+j.val) hi)
        _ = _ := zChunk4 7 j
    · change ((d0.factors.zz)[640+j.val]?.getD 0)=fastZ 40 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_640[j.val]?.getD 0) := by
          rw [show 640+j.val=640+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (j.val) hi)
        _ = _ := zChunk5 0 j
    · change ((d0.factors.zz)[656+j.val]?.getD 0)=fastZ 41 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_640[16+j.val]?.getD 0) := by
          rw [show 656+j.val=640+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (16+j.val) hi)
        _ = _ := zChunk5 1 j
    · change ((d0.factors.zz)[672+j.val]?.getD 0)=fastZ 42 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_640[32+j.val]?.getD 0) := by
          rw [show 672+j.val=640+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (32+j.val) hi)
        _ = _ := zChunk5 2 j
    · change ((d0.factors.zz)[688+j.val]?.getD 0)=fastZ 43 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_640[48+j.val]?.getD 0) := by
          rw [show 688+j.val=640+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (48+j.val) hi)
        _ = _ := zChunk5 3 j
    · change ((d0.factors.zz)[704+j.val]?.getD 0)=fastZ 44 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_640[64+j.val]?.getD 0) := by
          rw [show 704+j.val=640+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (64+j.val) hi)
        _ = _ := zChunk5 4 j
    · change ((d0.factors.zz)[720+j.val]?.getD 0)=fastZ 45 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_640[80+j.val]?.getD 0) := by
          rw [show 720+j.val=640+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (80+j.val) hi)
        _ = _ := zChunk5 5 j
    · change ((d0.factors.zz)[736+j.val]?.getD 0)=fastZ 46 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_640[96+j.val]?.getD 0) := by
          rw [show 736+j.val=640+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (96+j.val) hi)
        _ = _ := zChunk5 6 j
    · change ((d0.factors.zz)[752+j.val]?.getD 0)=fastZ 47 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_640[112+j.val]?.getD 0) := by
          rw [show 752+j.val=640+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (112+j.val) hi)
        _ = _ := zChunk5 7 j
    · change ((d0.factors.zz)[768+j.val]?.getD 0)=fastZ 48 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_768[j.val]?.getD 0) := by
          rw [show 768+j.val=768+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (j.val) hi)
        _ = _ := zChunk6 0 j
    · change ((d0.factors.zz)[784+j.val]?.getD 0)=fastZ 49 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_768[16+j.val]?.getD 0) := by
          rw [show 784+j.val=768+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (16+j.val) hi)
        _ = _ := zChunk6 1 j
    · change ((d0.factors.zz)[800+j.val]?.getD 0)=fastZ 50 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_768[32+j.val]?.getD 0) := by
          rw [show 800+j.val=768+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (32+j.val) hi)
        _ = _ := zChunk6 2 j
    · change ((d0.factors.zz)[816+j.val]?.getD 0)=fastZ 51 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_768[48+j.val]?.getD 0) := by
          rw [show 816+j.val=768+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (48+j.val) hi)
        _ = _ := zChunk6 3 j
    · change ((d0.factors.zz)[832+j.val]?.getD 0)=fastZ 52 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_768[64+j.val]?.getD 0) := by
          rw [show 832+j.val=768+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (64+j.val) hi)
        _ = _ := zChunk6 4 j
    · change ((d0.factors.zz)[848+j.val]?.getD 0)=fastZ 53 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_768[80+j.val]?.getD 0) := by
          rw [show 848+j.val=768+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (80+j.val) hi)
        _ = _ := zChunk6 5 j
    · change ((d0.factors.zz)[864+j.val]?.getD 0)=fastZ 54 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_768[96+j.val]?.getD 0) := by
          rw [show 864+j.val=768+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (96+j.val) hi)
        _ = _ := zChunk6 6 j
    · change ((d0.factors.zz)[880+j.val]?.getD 0)=fastZ 55 j
      have hj := j.isLt
      have hi : 112+j.val < 128 := by omega
      calc
        _ = (zz_768[112+j.val]?.getD 0) := by
          rw [show 880+j.val=768+(112+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (112+j.val) hi)
        _ = _ := zChunk6 7 j
    · change ((d0.factors.zz)[896+j.val]?.getD 0)=fastZ 56 j
      have hj := j.isLt
      have hi : j.val < 128 := by omega
      calc
        _ = (zz_896[j.val]?.getD 0) := by
          rw [show 896+j.val=896+(j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (j.val) hi)
        _ = _ := zChunk7 0 j
    · change ((d0.factors.zz)[912+j.val]?.getD 0)=fastZ 57 j
      have hj := j.isLt
      have hi : 16+j.val < 128 := by omega
      calc
        _ = (zz_896[16+j.val]?.getD 0) := by
          rw [show 912+j.val=896+(16+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (16+j.val) hi)
        _ = _ := zChunk7 1 j
    · change ((d0.factors.zz)[928+j.val]?.getD 0)=fastZ 58 j
      have hj := j.isLt
      have hi : 32+j.val < 128 := by omega
      calc
        _ = (zz_896[32+j.val]?.getD 0) := by
          rw [show 928+j.val=896+(32+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (32+j.val) hi)
        _ = _ := zChunk7 2 j
    · change ((d0.factors.zz)[944+j.val]?.getD 0)=fastZ 59 j
      have hj := j.isLt
      have hi : 48+j.val < 128 := by omega
      calc
        _ = (zz_896[48+j.val]?.getD 0) := by
          rw [show 944+j.val=896+(48+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (48+j.val) hi)
        _ = _ := zChunk7 3 j
    · change ((d0.factors.zz)[960+j.val]?.getD 0)=fastZ 60 j
      have hj := j.isLt
      have hi : 64+j.val < 128 := by omega
      calc
        _ = (zz_896[64+j.val]?.getD 0) := by
          rw [show 960+j.val=896+(64+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (64+j.val) hi)
        _ = _ := zChunk7 4 j
    · change ((d0.factors.zz)[976+j.val]?.getD 0)=fastZ 61 j
      have hj := j.isLt
      have hi : 80+j.val < 128 := by omega
      calc
        _ = (zz_896[80+j.val]?.getD 0) := by
          rw [show 976+j.val=896+(80+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (80+j.val) hi)
        _ = _ := zChunk7 5 j
    · change ((d0.factors.zz)[992+j.val]?.getD 0)=fastZ 62 j
      have hj := j.isLt
      have hi : 96+j.val < 128 := by omega
      calc
        _ = (zz_896[96+j.val]?.getD 0) := by
          rw [show 992+j.val=896+(96+j.val) by omega]
          exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (96+j.val) hi)
        _ = _ := zChunk7 6 j
    · change ((d0.factors.zz)[1008+j.val]?.getD 0)=fastZ 63 j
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
