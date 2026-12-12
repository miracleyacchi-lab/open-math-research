import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits40 : ℕ := 41361635913674935886623242043025391002061505664935953919530468837792390124755065647079206515233672775294945305623922691496319390174083219473656660779430780304818221607591319239441328716272907495679296707466905332448044555353387243229412864136433280327244920332598456811671866121516583102382861351502045063785855295078264

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code40 : code (40 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 40 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits40/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod40 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 40 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[40]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 40

private def fastDigits41 : ℕ := 801357288919403362541199109922675883209584637898953825949144146688173738998670864809585090823821146158788593484930840043170942279422901899780412943122677876391469785417996828926071906243538920544685370752564946563842611476664242905621608828019052248738368267031272020739665937434165591734875713557339734547847231579941154

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code41 : code (41 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 41 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits41/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod41 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 41 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[41]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 41

private def fastDigits42 : ℕ := 23267053754864966879694811446808181099021787917907796300283654950901992246840510638843185786397945432225854703043504699583144748804192703020470103591089017659300547497461038235351996392177019760361095087485172125181072555185862788782639272809142720301854787228636269191296709530805939913101870620777369210207335944339418

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code42 : code (42 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 42 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits42/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod42 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 42 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[42]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 42

private def fastDigits43 : ℕ := 359320013585163873494392175271634743772907292693570894489668201871955303418262996442196992307298770043657611528529581650160404023162482961537773659287328883139527615746179269806950911564535413781490618733607388481721879728166340549364981684989355321744130653968956498499905154399022651190424566223925667374937737712745285

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code43 : code (43 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 43 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits43/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod43 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 43 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[43]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 43

private def fastDigits44 : ℕ := 847887702024854742943416179475906763145855882500418317436604698897800058162980689086362181303291833326501817398627809316115957484165548634705541393726461292948790413630409068622931138832934614236946131501252857827820369715239460689499064503940977760461482132515852551881551347291571453146025968028245611005910503457606295

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code44 : code (44 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 44 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits44/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod44 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 44 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[44]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 44

private def fastDigits45 : ℕ := 439455164320261454949193079715781555754220649024015219768447826574340530948881383032068310734591861596706674633826387559872292585061162090341302094885037800673518555328276385323842679268252383199704772204098058531792589644978481091930627253624534354382069841426865835294975293723191951218050921615509274130718059575712523

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code45 : code (45 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 45 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits45/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod45 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 45 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[45]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 45

private def fastDigits46 : ℕ := 43945531921126383355149738273305735929991163922700771203799035253948538318606965354776837727337697673657782082262496170031643792105976826966505167964450039371604205332453243553201738269598303666601596961514680603423722258007956545175484799501131924059931491319626298267409310804042936259957526818016326285220151957226735

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code46 : code (46 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 46 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits46/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod46 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 46 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[46]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 46

private def fastDigits47 : ℕ := 2179170468546291891483843983902434210361046118946694103721845374853425630364177300174235030115009929846462325577280741076307503901021315431977714439222114295682378062098559079432046403832369677467030141025031525254642767264331817020018924804527572214049279004214665894434660974172318553580069331347589801594592659420744720

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code47 : code (47 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 47 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits47/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod47 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 47 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[47]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 47

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
