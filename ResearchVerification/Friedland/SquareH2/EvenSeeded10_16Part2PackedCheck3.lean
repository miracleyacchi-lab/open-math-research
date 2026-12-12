import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits24 : ℕ := 763783326411739905705068814664343062143648683471651374329127645046627869723508226941237928596364133512020246089513848267159149147631516213746002231019880858858496326850331082915065029042886635426170189681533755951689897027027285772562959863335834241743215023681071538636203500502221087926909266721381287265897640221767676869709111020898556

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code24 : code (24 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 24 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits24/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod24 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 24 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[24]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 24

private def fastDigits25 : ℕ := 1753969618639786352150444866513117629601040251591757619394057182150556987621130020462654395211403016068787065414200449549912732594249818886428749312014137023327038721347391590729732713228449221238286641005469263506953298436171961447624848441047180023159834278375723145093902197267693191270495257510628880640280789253346435650991602267406369

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code25 : code (25 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 25 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits25/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod25 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 25 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[25]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 25

private def fastDigits26 : ℕ := 572838094982174669965068166948757224254262022876721552131197754288028090204900972054540307731245072089300903928805219614788592013695665243913117783484715310406436828869973592486055712622851950264534042254937350383979321316366892214736148023930229065673627016832506919186417365329711957375604240879074563904833929847872606250410729453051934

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code26 : code (26 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 26 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits26/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod26 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 26 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[26]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 26

private def fastDigits27 : ℕ := 2228603955344931925896046803298315555892816658614683713250760778158454929890094950957135924824802052013711655956786258537711001181574205073360505116365032468321336929626520539063341908860410896659146085085049004336601589027429412228138749857793599395821812610151908444054703244040816674299206181712573771693948629584086225675071640167594018

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code27 : code (27 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 27 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits27/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod27 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 27 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[27]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 27

private def fastDigits28 : ℕ := 812882227461279234360554870080947185749507134500160542533105053702088454238223323692839989248833721530524116542821998752504417343951779053230842388682401710679422802146558561657213302419417895240728135737077621034102775186918756660769598689585122787506197771579077369565017596247183927337081672987535682875899289190006568245892509085086379

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code28 : code (28 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 28 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits28/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod28 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 28 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[28]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 28

private def fastDigits29 : ℕ := 1421179468843827037300118414025280897938810920474388860720001218876283821237982527744576606087210085763922602334510337812464935282528605637318299443668703011571444071715841228616235542494158512619065964480253727392669113024204515400872600004353792658797738783527358065889564421900754968879614870844413581880064530944949734004783910392162713

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code29 : code (29 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 29 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits29/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod29 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 29 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[29]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 29

private def fastDigits30 : ℕ := 264597852536989567098379878375607455814948579826470270479323313603962008043249176206033644929740039211155896001674923214684149012453592562736435798060148124892813654631014243741341149933374057082972501990493548318351754140716941593562341888370356763026615747427325724778671878108534835922194386211594946527845790966339581938407630177634102

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code30 : code (30 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 30 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits30/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod30 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 30 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[30]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 30

private def fastDigits31 : ℕ := 43646462511134132356473007011926591318320137077833505314737802020934912626464319861494352406403571343131651607951069060557154403119698388564698213227858794349603288650366687972857301534612044796230516552163870216168394082476054286591835862800813496070520927319488720581535511365138751773297516270308049887695614632253365271812250403096602

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code31 : code (31 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 31 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits31/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod31 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 31 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[31]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 31

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
