import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits64 : ℕ := 1734814723233233810603649109862199049693400322528880827364318539687994954378011011153046929073889397544537401339613059816148073717201334158791987695108622190409322660458325905686363996006094848933954281025141218626554794117733976076700348170728921164024894606362573911288804583982444152874973510633552126442675158702357254071623219462212612403966676267872641298627164479239846700980979

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code64 : code (64 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 64 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits64/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod64 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 64 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[64]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 64

private def fastDigits65 : ℕ := 2074912554494018955036332797518126766386133462379646206022782837444744261952965600057383078326320751111377179925844724259251007444550035525701044101416775554160022527893187146781216523404803793091503875642105319524674251057679459650400346181371210204903768391375969654443030614816540392850278327962706302820393641751313378387239381724430385213385069118835054165949935878204042768799910

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code65 : code (65 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 65 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits65/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod65 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 65 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[65]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 65

private def fastDigits66 : ℕ := 1198147743092119997330468757636269798821782196975712746679975389238730756760057249786539137357899021418027249904941193978004402278290275901052159274773679605622748787682775572169857706914866733876382758600817869626711494367514133013085779463724637857088762331167766860133817490179191755115333336057656358276522885995669621633916389316348172343554581825324702469975638885218152577975090

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code66 : code (66 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 66 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits66/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod66 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 66 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[66]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 66

private def fastDigits67 : ℕ := 489866664623191944883676182822706101133010634226820264079146061214189062709622824552875719804658848108026351401824536427018916948035072788896128001550366454733819467847772623671534588231424522604703619485525106237361165637871718937134131009621073933819766954872665576338395036417631808692832202725189040348787151034970704580321554817048057945994033916641045569103350015033037564232645

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code67 : code (67 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 67 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits67/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod67 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 67 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[67]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 67

private def fastDigits68 : ℕ := 1335432989093749487292567089529957600560718948392931873620352439893370045037734243047632670768216717575622986991402417109912191639272727055580405793671305435744244519638481562996383102041801022070231667264734025077044243730303466562086792585778501612461625601332416336272567158805962265236995435696515994050157753152478349165774711048871960121784845673366989028701370423656366661173329

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code68 : code (68 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 68 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits68/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod68 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 68 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[68]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 68

private def fastDigits69 : ℕ := 580353728178990521534522950177030224100277801303398210281869794311681289754051463681239923263262324918633183994059974921479946764175014527087182546379953232799932740487627914835279606070931174746173330465653857936562897654757826458492400868543067545911850938201232945558106925233284319007666194267188132690452620693141274585581971160140025678481004027008260861648837343526827101822168

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code69 : code (69 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 69 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits69/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod69 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 69 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[69]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 69

private def fastDigits70 : ℕ := 1422799105241732593392736374870546669648268609112004851922135739808100173656772754304844195784589764526465250731045883688877947945824545447851358756626870548912847845839532618100622328983116482865688441417472813128152055765525751984678889401681746441326497009656642941121495350243695609979404223535080758466335702226674773634877822214141728928659112976722080512622434107866905660274521

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code70 : code (70 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 70 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits70/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod70 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 70 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[70]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 70

private def fastDigits71 : ℕ := 2789432634652484674407594433729218143411450684230317780976570420089779089353354648909260910191898537551786003857774702218880378673268948104807622252045278246879648974455035079468662501559470110156620032190215146453289126254251705331120767151278619810179660211857757221733248976955481512400983820621272692579499467944795241453745515818187902357162074299764410113649583781308880332562427

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code71 : code (71 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 71 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits71/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod71 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 71 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[71]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 71

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
