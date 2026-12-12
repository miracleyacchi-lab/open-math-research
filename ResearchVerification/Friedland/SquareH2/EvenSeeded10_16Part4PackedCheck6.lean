import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits48 : ℕ := 1413491233168539192671254929784963837231682069686002649533130131328251342036821536025551384090351373470591786421778581178789764297794148893478619957425359571325564655391273188383507600406158908221784487053285275008937209931059734108759006608163186410476787448343661760789092594993274501306560962773132672

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code48 : code (48 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 48 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits48/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod48 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 48 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[48]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 48

private def fastDigits49 : ℕ := 360110164830228028295341713583572394074973898937550451574670537070538748820258698055095339346829824419707024600841468602263365319148448859112592292732129545917843709271168748557627416517354252602681963007278483981906652936872385646282295758616543768738091027236666047322370696813153216469571760311117347

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code49 : code (49 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 49 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits49/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod49 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 49 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[49]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 49

private def fastDigits50 : ℕ := 291518316338920528191625002131945261927416301728878897830982875750674877882301903503518605041195695592702094336015050833352113361494014877989713287433007881510813541829476102696140241501678184749402748225664326769385172821250061891987054541091596282219923120448471445818506225127929058572275340637453484

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code50 : code (50 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 50 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits50/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod50 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 50 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[50]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 50

private def fastDigits51 : ℕ := 2128194045736914605501298515969156473577360366553734595477690917371774606537883443595769640464416951008257253936728308794362857701598073512152170087157583583871276080479146109939092685598584429689684618198150499273790203456115145736151515059304409183986957985177392398922669756009954857401449908959012546034

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code51 : code (51 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 51 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits51/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod51 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 51 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[51]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 51

private def fastDigits52 : ℕ := 1774731245259413045847286384712119786320135362176447501825082020825113819589596190501521487492605068292723785922471512817276334255029366521499900408950840937414343092681167520376609204518948656597790858552081959069895434065678565463401730969219394880390914469520038056606508633165541451247026116806873860198

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code52 : code (52 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 52 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits52/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod52 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 52 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[52]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 52

private def fastDigits53 : ℕ := 338632871824101851918324973461265924912352497233387033659682280088593548174053286986698325646725580177715249154212106377380970402467774750265922687218975564986374686493397941394498441253333705917171008614351373051665923440443109851282932397936448810324222416764746787567817402139400372118063040956036542256

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code53 : code (53 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 53 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits53/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod53 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 53 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[53]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 53

private def fastDigits54 : ℕ := 328746509267361808306124707621761320973306883105418906913554934377645153535404273259148357357761875721328904881098565754224212123240628054772699844919058785274466745128218596237230319961313559769553244667657136122026533809556493708962906638834918484742323039363814032223502690620844038976889602934178431603

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code54 : code (54 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 54 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits54/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod54 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 54 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[54]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 54

private def fastDigits55 : ℕ := 1809335719929428164461619358003352255166926403179650625965271033496064579086247203989267046018242893079343683928396746907790413421895445993407841847073411133914124345177892319804135817547031417602407102700868925784837760778293995950316868125026225433981089729582745661108174123333526977307974947577897305557

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code55 : code (55 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 55 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits55/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod55 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 55 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[55]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 55

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
