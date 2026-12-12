import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits8 : ℕ := 659182041878051882736634906011795756788583675272867279298316344867268661076247191045853753738360417733061652983525539222726273708784151821326096118070175740589942229568274568531524653590399324131017010757708931862537343149142661797482297142161507958666216817087115288877622417701928789001588471290362910390976414005610870

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code8 : code (8 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 8 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits8/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod8 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 8 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[8]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 8

private def fastDigits9 : ℕ := 219727042601463082063509413399199634158893942690228498927685278105351195987205328963783176685344313848694581293233470909057499613420670349325241473574671467716451892487922854069491409589483081827375897644108623762385539422631098356670997573675702561810655070559215899659110215843783679608102893863567010411640681213729858

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code9 : code (9 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 9 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits9/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod9 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 9 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[9]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 9

private def fastDigits10 : ℕ := 413603049106945488443792526024101591364988439679052507753316232772461620004458212156052688966806504165176902676414969622652262782920680565147366243752144046733345212936031761185426827395661036489661861162174888786909324897808815716820531782251082724099821177952316318852258758637582719818333925339031714972012781754942397

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code10 : code (10 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 10 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits10/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod10 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 10 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[10]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 10

private def fastDigits11 : ℕ := 480815952170950127669195595676202242619746748613007473849257277798369064850707942882856733958011060294644280543056579485416026522891783957016608341636490766667557767806123666464192876384620721172730753312381883955536151017259001147946607829324026858823760704596984284890166227397688670443162574032467453061017094172570624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code11 : code (11 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 11 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits11/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod11 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 11 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[11]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 11

private def fastDigits12 : ℕ := 586800254980194050315156351353756236733273992615296444524835045173589373727577143700678207321742219224425211542769196933532116386423789372233784953503050311415238177003576396163804743802844327648466822664044945643535681850519422950730108621900796537099103680098849317724145760640825125915912405674906828994731929732750360

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code12 : code (12 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 12 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits12/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod12 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 12 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[12]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 12

private def fastDigits13 : ℕ := 1695772466299782378726921120577451608490634511137762191689901966259778204292430727550214707592853803021011501522391538914458470423609095256994006829090264110221714440586937928739210541564543663101613650390073736227573502232799165974044357377428278068058590538070902173068990461852412423956509613967473035248277494384671744

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code13 : code (13 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 13 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits13/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod13 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 13 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[13]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 13

private def fastDigits14 : ℕ := 2189511389789576407808217565229965606438319267249978310591060096110079744769287993875975850780234037760419062284981186568931212677990912945984175157088564259195123237282146793961193906462407762148511893712322226831160435350872021727530683143823765007861495227765538741133218963535746691010015117732018781834023914377822125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code14 : code (14 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 14 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits14/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod14 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 14 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[14]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 14

private def fastDigits15 : ℕ := 1214960937256437236062104194468689066842163980409290578627236702324967700576347343653668213267609852801828937980901611918222253823370053882284765867201519555739671147770418736275104895554016287399492944057802005599994166777912311447179663646274976190052482674252158949080562265491325504301677899018645760177634117164525754

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code15 : code (15 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 15 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits15/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod15 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 15 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[15]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 15

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
