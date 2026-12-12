import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits24 : ℕ := 1695773878043878924678292010235226005653640264160138984194152585227013019859430761623176955992591905145892816581375779584382218135678582539750231493337480961540588814779439564844461015316683501464431385680543400207438472040359390745663095333219103606643554460045934825883153431579060333516872467070210208289477694951771411

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code24 : code (24 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 24 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits24/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod24 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 24 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[24]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 24

private def fastDigits25 : ℕ := 1931011053266020673255277668862199168765195134039260382043818961660500262269784176790579206339900240211217789679905370649315385418080829629049713031944778292375874839462101719360809364529453707890852999247231003916072123789944424680265511976017805101378198201731108781881855678378380945601890529822664096706354658514200364

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code25 : code (25 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 25 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits25/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod25 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 25 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[25]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 25

private def fastDigits26 : ℕ := 2148152376777140356174145719872161615184239634942284309174343100141437302944486415330917367576619141707675147914129669385793345284861929831082777511444034814396128105010234227337258908525221967701006214276425317431696079559779203050633934009622366415101681719938993660801446259148426301286484582456423257367907121794449017

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code26 : code (26 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 26 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits26/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod26 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 26 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[26]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 26

private def fastDigits27 : ℕ := 2533318266982422805873751191028886513139343707838594915200756143760821300747824502841167190487334486180805364265468752064312337012024895857377955432524618235689535703565760825493002143297751274160738734204403031379615146709300218549200345538370968990328680275846513769665129025561855188117380747542330467691483320944818513

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code27 : code (27 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 27 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits27/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod27 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 27 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[27]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 27

private def fastDigits28 : ℕ := 933192262193037212926859871926777074165609779458542108524587490243761899775004108889768859286712457018824783205693334978960746955841719367467809779826793151518937752689469693943047318613980171828466692636805613820588782155910724174011062405474324237724971435152569658775986949736652731311379747648988668198722591452502601

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code28 : code (28 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 28 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits28/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod28 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 28 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[28]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 28

private def fastDigits29 : ℕ := 1667337437710987041846662384692115728536143987201839539404129412028250653492758302465404137522169265793753982000536103606576773126147822562765382002559428442060297294488395248973700778736979252409269328638696341945145600337460367942299456153950583927298823663069504010652669336283591536998292461995383286841442180627742978

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code29 : code (29 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 29 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits29/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod29 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 29 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[29]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 29

private def fastDigits30 : ℕ := 1101220167817397154838500967878597032416763580700973723461915765041746939269738212255115381546919766238430864165457447878433656284184203502814998251096637994377954929706134911801706229138587951831864253402018867123238679606270465283048040785535572097650181673881334738219965048181714283583378280395874353245081424515515056

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code30 : code (30 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 30 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits30/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod30 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 30 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[30]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 30

private def fastDigits31 : ℕ := 2161075447122093108940158059230281559753715754963648309420523440532356565537787971037718788684742084884390672986588062072966921232232186588245011842433908645903518538510352242139910276848283797867642208144634560898895223055488998317082577950214806368193128466897069767511022076318980074711076833169367455480904625212206299

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code31 : code (31 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 31 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits31/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod31 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 31 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[31]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 31

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
