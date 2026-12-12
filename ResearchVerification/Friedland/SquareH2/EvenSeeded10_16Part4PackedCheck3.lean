import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits24 : ℕ := 2180252943502604214329210321713618690591483749494884008814397908465029432612874279251066269073529852273976580772028323906729877176613594260582024041983216868996830889430102050033951142039784729200170057083163518703073960877718050337768298164209281049719493542914786557510254178671879741433198108357186156

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code24 : code (24 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 24 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits24/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod24 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 24 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[24]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 24

private def fastDigits25 : ℕ := 940692911357687041592440064936124661005637056182646773299299010478676143489675892625604003460868405178668545488080418835479664083137372088124560295375565250641801542211276775252107712276622097423588871914673789118906922994699389383887450158387753614857692248299128719317279543426523278814525642893323628

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code25 : code (25 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 25 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits25/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod25 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 25 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[25]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 25

private def fastDigits26 : ℕ := 414004235989524325351402919041343069271837573844856444807651679281435788672869153428606770084846473758284819793935744991108554876103261898297772899626375363312188027091582324423267449052340676480510835934235421898758657152747283726616495202282810496488225804049627440889448335448639050058587435595710893

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code26 : code (26 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 26 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits26/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod26 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 26 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[26]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 26

private def fastDigits27 : ℕ := 159232742732817312792450521022411598160781141026544594485019264336085183627755873121418261556734669687209670301776372633361856871641118155890865058323445774080730588527089990375257167759469877261904774871556369415070530968970741713165534748136070072321474713702517982605297321582429806795606664148039681

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code27 : code (27 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 27 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits27/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod27 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 27 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[27]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 27

private def fastDigits28 : ℕ := 2359082881487646326875473715504184549078418037770513055163163316552010312811917697743798461695182454664607961634726616731831953731640329031061129682144391806207080909477937214942830770548831975682961742854287515497064535983172134267711300975329450417029428702434340650399453808958142889524087796375929915

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code28 : code (28 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 28 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits28/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod28 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 28 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[28]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 28

private def fastDigits29 : ℕ := 115138980018855464986775518831045964631168070817348992912144539205333128596076712859851775255984829050386756601595053774763695883227345295852650438340117363038808878030331152177756190363159197576935663119728560329819523428578031688014575027548204013501452629935501590897948112898125772007945169668074362

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code29 : code (29 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 29 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits29/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod29 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 29 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[29]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 29

private def fastDigits30 : ℕ := 1418390836367988409424548167079969694857868995641352927240883583241342511671795932973769935312322003795786380206108290258512841516792924194076753080481872684837253065728604901596557947643443732277809549241767108709761153949815854696242967248153000638804756574498212037561644779766313388790559672264885592

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code30 : code (30 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 30 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits30/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod30 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 30 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[30]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 30

private def fastDigits31 : ℕ := 205777658134046163135817833110032660658646630128696064072716615867101000502864569600736616222246504459582682287178266104037744126115798998261454244641456497346263071227777139404401348857770042583193919148154309923202624996751318572903893478346843836986859657316622763916258222330874988805120156153713335

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code31 : code (31 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 31 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits31/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod31 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 31 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[31]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 31

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
