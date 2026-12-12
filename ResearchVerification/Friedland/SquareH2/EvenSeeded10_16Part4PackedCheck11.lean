import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits88 : ℕ := 2350653522191377746925641337890486521061903153330986805934936947710446424926359793219204306545737738135145996283086499473105595206139803947774675424439602465338553565465873072508759501576005966480595298769762943721202176913767428056995982917653108690986334193703932804870311712628884807663772432629720356308

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code88 : code (88 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 88 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits88/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod88 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 88 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[88]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 88

private def fastDigits89 : ℕ := 1154316596691530920040927435611182900517953657896568676511447407638151843673526548849603734849138981708430918456853321092876868869795388476416298300502832150435205427945247837554031486739912647912123425924246195840578391320477194227434486388823025448678519912047468042546327121031394464810221189804022586816

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code89 : code (89 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 89 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits89/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod89 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 89 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[89]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 89

private def fastDigits90 : ℕ := 447391745952881123531291839550005286892285124800065902411624196076945503405896018595274879523579202634321598474997512119307137262427180300921546580988831418105175341820398108431456047591502688025947383263886524623260868127317324872168065938204339119880836141013048118444310013453188373175740487714025116675

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code90 : code (90 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 90 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits90/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod90 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 90 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[90]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 90

private def fastDigits91 : ℕ := 29663584087624247250674697844399009037995489223431023288081653034674641834727029241126912108647866609310782239456457282116403113618413888402333693373976888946984352022655208678716209572956315741696551872958638646088358381321378587347517456979887733474819072350733718085008737525707268347475214375758383512

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code91 : code (91 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 91 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits91/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod91 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 91 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[91]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 91

private def fastDigits92 : ℕ := 2286387369314461283660553869402083658959828197958100476554743019900727578795478726897423885836365801393264922479982752971020914331695097817809178381630260292157432336504289632535535705793444890271205236210731795959141543359586140263858099400397899390903327622042679006713976739380771551112252773176870725587

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code92 : code (92 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 92 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits92/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod92 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 92 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[92]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 92

private def fastDigits93 : ℕ := 1453401454457859647188418263755193689289545388801511384323240822762068402668166193978532258612833664519096860727026584256775701103846697014063491208420318575455861267180135130739728380323315134282746152314384258207205823415800256896483327866579879163225028013992754897150190016642134534021105647625941830303

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code93 : code (93 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 93 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits93/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod93 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 93 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[93]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 93

private def fastDigits94 : ℕ := 1735183804180185358178559196696639223085847524700520720894732545689115032307741344160940598459644759227705640512632342443781293246494517142771194063353862011842001288747481679224693375757722477399269448675129548657655284143564444570515344886793308469866132441965624816821425281797581069122969789337308099866

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code94 : code (94 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 94 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits94/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod94 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 94 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[94]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 94

private def fastDigits95 : ℕ := 2071342392248628672642911925485215417102812417119240279275964908007319192077026314038047642115942504669586853478357327801298216832434042876102753075559034207126678329753135185907388203351042203679896895120955676017264315809412446188972422661317507618191830298987361177537802671137049620233868574924727576041

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code95 : code (95 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 95 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits95/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod95 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 95 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[95]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 95

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
