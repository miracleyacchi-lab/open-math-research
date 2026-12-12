import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits24 : ℕ := 1976006648513238816712555814040607976164912851695464032635590520452796829668982257295588035589388873251196478982243451627966692469732970424521789208163520999022334162595923958426980457166508717612828825307040408651249631044647583216007661196143057876556139392454563692662768080512501924545379618569003846028341029851987266013541812484810172371345383658378501698806697852321468170355

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code24 : code (24 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 24 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits24/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod24 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 24 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[24]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 24

private def fastDigits25 : ℕ := 2727444346618015461967126380987583450352538925389199754542911440031042371596617878295554080579952032557092245607015648656148039796821898353931705074292256594440671507912807539455689852002298789020275498471447146869102589768126696746108068785700928765434531719493710292133443177186347821912381859098663629709460107088702202287985621155134321131408566308030100266967165457533307872622

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code25 : code (25 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 25 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits25/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod25 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 25 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[25]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 25

private def fastDigits26 : ℕ := 2906799590523943114799065559052892750422335488215131335136313544898293581452898034305292208254968003321856133674919260850494570958649982721362257110144689124695884103982422366830630224977951250056432782642665209628615938007213662248888456407515944179173568205013333786373502011806222300638619783444370195844421352410619104841109757279222527869722423679317282788432483141883275212251

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code26 : code (26 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 26 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits26/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod26 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 26 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[26]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 26

private def fastDigits27 : ℕ := 525697640569172157042657805365334439596297768357886021421683228223670701681680842255286266456213874263745784360631175035971568242384924949672925132472922900374035172236718810537986081229264679412194769750518555926151209523504327991970436437969874951076358978353238721113940143293531007070853847934584605925205999352842623319938184432956434673410060530400669137252959938927169576550

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code27 : code (27 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 27 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits27/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod27 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 27 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[27]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 27

private def fastDigits28 : ℕ := 3027399994810772956906109473208008544760211503839307433124228389874339807491255424954153286824406355521014758770776759702736829227339771983862076603354731360960905057825683291700124358542259862460519396408364136800764691083572403816532416977785018695213322516890926652318877934173658988159727778642385394518710726083675371506309166429685882695128680544092461022941907683734938424136

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code28 : code (28 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 28 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits28/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod28 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 28 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[28]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 28

private def fastDigits29 : ℕ := 1608016972156472858994196012939385824691086301738758270597859753315505870000683148327137001677406137178066975621902659175704062989306451230587860358072679298214379980247185548494902034759395378614911138066447069041503399390320633727914571690326142969166076146352031326262763986555123480090462426981005221895625731706884645493970502945716692873319148200768040148704386149189158936724

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code29 : code (29 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 29 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits29/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod29 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 29 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[29]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 29

private def fastDigits30 : ℕ := 253574479455735387893683087848231990933951374038590994969992465219133581037481406759792755689081138280362198605767455114726551732878486147814430876760009596291973555070339761564182997758189513344626394735780042157291453250868688928544801744802235273476782910141485096298660429785684311934020874203448688293672186089091665730740035282316544032452731428386512660669155959116746976897

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code30 : code (30 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 30 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits30/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod30 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 30 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[30]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 30

private def fastDigits31 : ℕ := 2659412365673648680553913310065300033121528689003606910307029063728012993416778151205840850113701050371604784178215127789430323608336689083883478209760202264391472159879503189513060177956671059235847512580891896562229599021477970070636232148620266361141423324215073423033591570152469241767736556798386117580676556043549215451229967159728740749594247981799738686920732339422065623702

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code31 : code (31 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 31 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits31/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod31 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 31 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[31]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 31

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
