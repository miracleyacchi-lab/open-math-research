import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits0 : ℕ := 2109211145428062692233326853459531661556679641335567786069512926143994693321776347380800060237626559706089979765709620819541200860966352520126634845761979740840508833156861510540846239537911716227248425368094942726044939835920667814058025974243169774426402130857679595817975460282381118982704896426446170

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code0 : code (0 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 0 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits0/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod0 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 0 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[0]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 0

private def fastDigits1 : ℕ := 1758901135044019228810721992501282681041889090941610880859388307331101027066064804843928689687830108711577816715505658443341828255312907730538169225591258248484578304205147970639092657283471961031147683776672322206820010286698162548313414037900831855792055837468080623405396976940014156352364083538779960

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code1 : code (1 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 1 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits1/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod1 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 1 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[1]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 1

private def fastDigits2 : ℕ := 335612360578893067351933869824174609857442112976946024975568576185876108737218840665643476361912721766469173701971174918676104665508983699851504227555734309607728509615281781414317690112153548088897505416498760254352469873883849341984573008703582831044635738148000535980923069333264829325096455230537109

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code2 : code (2 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 2 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits2/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod2 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 2 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[2]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 2

private def fastDigits3 : ℕ := 325814181632670069188054858178398779459030488712165673325025297362064467765489787451969428252947904230634602360103569878021983423813777137834309729174498671777054841069059570706090918798234566312128283366199802957643341696367002783656796640166778583326362785973480215529939585372936290979443604281881077

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code3 : code (3 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 3 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits3/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod3 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 3 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[3]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 3

private def fastDigits4 : ℕ := 1793196947402805191605141365598178556904614552346094737193614410707505270857647465940696329981264649569817126322056303724824678799998181396196182574477843713815415467694050695602692438024371095535643997884613678437789071116596559589915900500913729391132250972620349282697267692365510130702369321091444284

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code4 : code (4 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 4 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits4/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod4 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 4 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[4]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 4

private def fastDigits5 : ℕ := 428703517206722569791950365044599781148145068792605365312056606912668310728020749454037986253101271629836541356741792209428009174457345570936501490094460026640683618815084410849640580918297987834641009939002115662841805632546343446201740570028150322570941312861801830846451809229028113791613981381803538

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code5 : code (5 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 5 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits5/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod5 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 5 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[5]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 5

private def fastDigits6 : ℕ := 1349797816049589390179603656847890860135145234392519510782497407667223962986521189807473000068423064027773130282999993685469783983429358830030179207338890711249922064236286615918567778249085588159420952027520021542439673431324785846900304464530268281203461285013177236993300178315628278307415093087853510

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code6 : code (6 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 6 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits6/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod6 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 6 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[6]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 6

private def fastDigits7 : ℕ := 1415939382900958933431606825563349909831716964662593320140823514134108648418752696799257018936124859391889218785984131711556209058254243008859304687529121052418491274130409992050179579815818025944587065676349635090306703744120090271020541183815004931993724101265454695584385531522079327961359537829803404

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code7 : code (7 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 7 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits7/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod7 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 7 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[7]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 7

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
