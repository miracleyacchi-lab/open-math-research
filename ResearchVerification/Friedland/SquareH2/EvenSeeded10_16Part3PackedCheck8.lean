import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits64 : ℕ := 1711034418496480345782724861044361344971528823676804713699819243993890468645589908736705486811572869085343235227711215669398589322195935258439185318572327513267126571506038777402341152131428867676114621863230542298998140196087526504554659167295343032958875637279717078894510328487450481337933139870247949600475917309190446777

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code64 : code (64 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 64 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits64/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod64 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 64 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[64]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 64

private def fastDigits65 : ℕ := 2209216992297682190025491304318538949446816330913456765229706513648150599676606797584828886056999767110711521087159660325365339803222070583323178406667806640762455218141455012938828212103897585834549379535231660176993942822492830747450878318103386058770224238466541948039989500016253400165058938949722935063668916307756914366

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code65 : code (65 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 65 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits65/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod65 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 65 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[65]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 65

private def fastDigits66 : ℕ := 1225895585691744610440822050085728702116638734212365622120486410723004021937189299162907924718808002677413228972853262792325195020652962712529185227363432200486376989806788595369348499397500592811390685426065384916583476986806913146669604276494147565269939233867315370889743420005563194720869161820273135348533474789497607762

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code66 : code (66 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 66 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits66/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod66 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 66 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[66]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 66

private def fastDigits67 : ℕ := 1502371667412611632212922221816064418936484761981395583756521835739030477094757176277824649512825680526028770797711892306225764784350630863740180797726880677881214334888049487182214787739610889075897507206284760304462034807768034149382003022028872941577741583195650874232550161890174859512764846777988040837551005228683930073

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code67 : code (67 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 67 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits67/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod67 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 67 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[67]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 67

private def fastDigits68 : ℕ := 2031854073138722865082899624520192650106395110802329303661968972546039162484832137075692938805604700567604123282179882461213832976237627744884625160211811615480083228155685768542533809464844997327940129867527462779285024334065357521277891213723804225433749607218903907134035695825934492344799455766043113660250128488104243453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code68 : code (68 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 68 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits68/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod68 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 68 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[68]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 68

private def fastDigits69 : ℕ := 1893615995130587195011248275173331735774860006029946722397994923666148735361411713599036824558997790202310874540693049452554871614763485256053288826152293478096723616283316867541800198006336554527861758346054019766919887567314346309469255224523331687813830852496008470372337404801457445524940822904703593375836823465340684704

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code69 : code (69 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 69 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits69/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod69 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 69 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[69]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 69

private def fastDigits70 : ℕ := 730319604456875912547355883624073765896572091425000558859835950716255645627779207680897509675549150109092722272104582536092536818467099786588439051458542200234183543319951073295805263473679809575868789994992441877707880603003243601465550300292402337717036562645124593339439059876179976837673575979168860806189564482219734870

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code70 : code (70 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 70 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits70/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod70 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 70 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[70]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 70

private def fastDigits71 : ℕ := 448626650943777538498931175340111049737180037135063411406462013392065591402652859211747918216679214726711310760229072045329563940644146801697122977586126068395815934916766948565475716431955719472587278063537561805008038231432478709197550845098272904535391500183922661793350185543130309703087111192941583172399231696987532201

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code71 : code (71 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 71 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits71/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod71 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 71 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[71]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 71

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
