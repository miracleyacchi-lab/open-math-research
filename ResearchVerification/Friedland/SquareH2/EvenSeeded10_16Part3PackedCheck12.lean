import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits96 : ℕ := 443410260799141678118458792412970214893752304099017063350563397090192071679122842989736841890597025294013495680809396160430189371497085742329396195489288117603854907993600344578267765092391148101615288822842037823238783399769784994023216463814035371990902363962100077918878770569819538727642608509322213317335680597340229261

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code96 : code (96 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 96 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits96/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod96 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 96 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[96]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 96

private def fastDigits97 : ℕ := 44341041708416176643083423510532142427266762055132907123174373590116624013743427483863704137184680065171857610556584398679074098873474987545017061846979334433185935677987268110708336542647520034227748107981775075621794072643299526016541797135411290373979859382980176860835601352526741596195652018378321841207388851809185704

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code97 : code (97 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 97 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits97/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod97 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 97 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[97]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 97

private def fastDigits98 : ℕ := 2198783002763207945269526979746935927514815975007880182847019659715030658854792428115476179245964953743054717773031759676374279056882882376038125155089767877843379508907429939095509096414065664481268212784491583576884787418820962381944714055968126268246763321065621672233368237374516309401589226637788417595849053288027448072

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code98 : code (98 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 98 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits98/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod98 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 98 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[98]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 98

private def fastDigits99 : ℕ := 2470044667046013653997003586738954527367889519115928792547638332670463263984785957682369602759529598581890250321772759711866643061333753152078464240313140130650320341239719438974629274428444365319976883780542125897601000097825781758311458277106033023851433814376220211045264147553147570325851054992529513681918683575540817921

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code99 : code (99 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 99 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits99/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod99 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 99 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[99]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 99

private def fastDigits100 : ℕ := 1178946150359942201939015637424004682094189319842652452875381414357499760642339810510579726658473565621656478305562785739629296874699667360711454779426981583335616202314322164113945370880507058546015385645479720698883775413122969864963916905562072941650491678099537495784011323331193330485843149732314630615135744815504809563

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code100 : code (100 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 100 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits100/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod100 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 100 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[100]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 100

private def fastDigits101 : ℕ := 1194595699962989104975850234453934153747949477900559677313151076705106869921366696806429729003298794129152658614717680398275959230862641204795517692942021523417612085444092011446526992520946831888324794020579367264304287902450154072808292558278380878717804888015769830804941949196443264336365139921066153583272030988917407474

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code101 : code (101 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 101 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits101/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod101 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 101 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[101]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 101

private def fastDigits102 : ℕ := 192057579860103871977271491020774319445661167608944750848927932366942557631246942366750039377347346091877786052991462932553175568744724461176455474509383801567267987212257983506483059816749354404577788480070839153839160755264766331563115445294605001878115177033268189829770271427541604415343192253725067853405549326743733162

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code102 : code (102 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 102 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits102/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod102 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 102 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[102]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 102

private def fastDigits103 : ℕ := 2084841971932846054946833635506016625007158958991575863561497532354230246824824481907108003777113726791226086799738712259074029433771655779222680613401152448914150043797511891565003111270080543967080770876809636514409432552631696115663267365261592213549080333351421025740293722496029386010365957437521624645044541363444616869

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code103 : code (103 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 103 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits103/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod103 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 103 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[103]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 103

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
