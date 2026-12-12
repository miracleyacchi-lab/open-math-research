import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits56 : ℕ := 432561848861581253699860603100681304938723437177285968273114970677930415182203276368679242055792290655613954174195024076999906945157491002763615585305279702624834670693151873980007372664396424030553065763624689693579312614516415909063136825578698188376300635989904319202480618737723642960098313834803536930

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code56 : code (56 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 56 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits56/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod56 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 56 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[56]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 56

private def fastDigits57 : ℕ := 1361945996394033658984229829876555357326567640728919083007364807427471711382289986508409964984323286835906442723809171501978237551354915620161421579508796267602610729517031074831675400610738891996588013403829852029335743377711539739813556821621626704863717490677920204655460306936495312531570606818248106309

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code57 : code (57 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 57 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits57/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod57 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 57 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[57]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 57

private def fastDigits58 : ℕ := 1428682837347066583797762719861778703824498208291015596507333793302648725336107651364444296649360373857043827417033371295296843127977529143356623141057953915341291410614795189704333782594519867454937873607821615060623395123718846498758455333335174576972819157076295680445878352649690039023381105071531911363

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code58 : code (58 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 58 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits58/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod58 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 58 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[58]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 58

private def fastDigits59 : ℕ := 899725814929744818094451579951806136163151221226251182567452035245926850689571131139605253219807323720287428373530877035563777947014055287250133424208404486581615076431256814901133047411099656022173262331940929808423179390324945658398744696915505228463011805418710675428609813001738649925388345917343115609

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code59 : code (59 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 59 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits59/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod59 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 59 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[59]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 59

private def fastDigits60 : ℕ := 867593140304374034689310698342611038772872057189007492701876813936114220647681068902977192860929721719279158002130883092765326999890593753760749646890306098918452404672580597479666678193060057766235002571227948470161037706967057553256089218627520179261548128461244986841193451524106999593489975762568197509

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code60 : code (60 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 60 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits60/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod60 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 60 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[60]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 60

private def fastDigits61 : ℕ := 630303023830928621903606632437752787024341957594619430449323754033106798060839848148898881999344628046303995676043525158070463429083369243098364149369811662760691859211022213097326103261462624150896740932334462618967447034686472945874956301718343080149140777414439191305720299684756502162081569188341379556

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code61 : code (61 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 61 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits61/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod61 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 61 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[61]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 61

private def fastDigits62 : ℕ := 1690691364560583870965679418010552343370673627689680265826352377641232846007814463398281061432604427190793544224626363360843974944112053506750438763445410322914765185586621285553074498229246494407859547969595939378489832919624215803299798525706501800166655302981671896100202782570528052679577436489210743654

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code62 : code (62 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 62 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits62/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod62 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 62 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[62]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 62

private def fastDigits63 : ℕ := 1490478069068825610017243795436537103079092908010797080466757218933048378947209922913132799361374736847687780580209179100262982093217401373106724676093922702390356285427943958145509261217097004926864734532938825755512640887207948137944721804715336222402972333624922187984408817081658227534886303084260708696

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code63 : code (63 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 63 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits63/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod63 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 63 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[63]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 63

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
