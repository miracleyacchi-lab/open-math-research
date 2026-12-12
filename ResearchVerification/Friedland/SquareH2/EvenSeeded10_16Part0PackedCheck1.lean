import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits8 : ℕ := 1898696596789981679226885094805768117308579303411584748473990337382479061528910558111759174713201638894184338581833512125514415139852924943785963766848544325453841919950826270881818079020660301233878691304367643012693169755367906771910419310784253821723293199711847038708097215761509137874313253706546969808654539706197217853824557134143681445426616020017661618595279898575966131709

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code8 : code (8 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 8 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits8/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod8 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 8 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[8]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 8

private def fastDigits9 : ℕ := 1836849479999386580737720340226148505551372224688074210588518682360614079138714598879513962629449183651012841335639609376704284836048983792785726984021510646295257810663140230819356631382061008258605780314584716032271490231977891689619511908893064382158871193442753925897785664679612915393833605162696797035904683254955356038164547538142764341972551401559573235170043856560926924401

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code9 : code (9 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 9 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits9/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod9 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 9 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[9]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 9

private def fastDigits10 : ℕ := 1951266326218758223621934089478865741505699954800600732571381090966256828728465160941990223279427310097384837121244641495120012304853406961407207807047977359716783649495641233362144615088656904487382044593693405555990558888068397906395766616515264987628976398970987829884798949631209806602455510379960381770138927396493254826536048679148580773078743255463455562637331537279363034870

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code10 : code (10 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 10 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits10/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod10 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 10 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[10]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 10

private def fastDigits11 : ℕ := 228834394081879629188129179054772833633500211664655030769800523113392800236727192119925182619658613666026526023646733858625800698163187327245580747548858117877745586802007969588007269633025189722619642483553820785033639672086390100022891493871726972955978505443925444410999992449568051876688113516624555409239568640530841316986489340000032053198696210941317656613641048363777047243

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code11 : code (11 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 11 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits11/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod11 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 11 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[11]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 11

private def fastDigits12 : ℕ := 1719340657317377413879584425822391756677269144817756355922923813606275645627528481970779211575609614516567246151704102743379708976125143292997648779994409494378402987727446029294708832170894757260245604435769550815331680925617966237691612751452700395423456237755633131073798177503543461109837646393870002083665332155353848191636371395997375084212825544218882931443848083341571275558

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code12 : code (12 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 12 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits12/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod12 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 12 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[12]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 12

private def fastDigits13 : ℕ := 2056404910301307190325113157818086567769573521202252715660923921957264316856601583894254102134507197832121835564249436897418496227821791839209193879356446737914443402789206794460546296919879986738638461031889425225054364546640341912662579703268076047667484517591664035762880050422478869227230907072463223521008830221377518357142298470581766366951393474018837426364300396517977750744

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code13 : code (13 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 13 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits13/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod13 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 13 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[13]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 13

private def fastDigits14 : ℕ := 1187460597712705646513011045984650024288591750954102203630611382973505149210430807043589583495054082860060991482512769918095115530794991670262081360022302941401051097204370251894633935583171862460442854035994715921917528932473609295864335696145705400165460737896419244689991899449049389885982805082443688057019987722211427235102234352380045771402443872013958576281314218447364155418

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code14 : code (14 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 14 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits14/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod14 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 14 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[14]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 14

private def fastDigits15 : ℕ := 485497189913966248646377035644443812679067117340533032397706706881178616731980246094055486282095710224593861288543979047644539781356452754681605245258689798539212200967149857749635744759106561721578759543590548402723818117666427352270967236003621046826222422512909143982271554015884465105018666205269129050827503967484658295952915449685712414210335763622390338951276309842387849400

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code15 : code (15 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 15 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits15/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod15 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 15 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[15]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 15

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
