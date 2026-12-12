import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits96 : ℕ := 27189696076247000630202429876007509410127137358024966257575800767870148264806188478602982150731596558164378943543808865461793730133594973317782056644507382298660911134439277600759850609782292283119421392318159214148097508265388909071935695613878917720816112537784835741536591214484239400566480349901668533

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code96 : code (96 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 96 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits96/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod96 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 96 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[96]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 96

private def fastDigits97 : ℕ := 2180101254238856035533151319313788907256200146847980816955601138841858211910112410095829135508667557279235955649620853297296008434601002442973409542426826334197230560420849600361505104340048215061556424807063201938979375321847155568241487741484270994467047752556043314900603495498490739129207686787134680351

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code97 : code (97 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 97 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits97/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod97 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 97 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[97]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 97

private def fastDigits98 : ℕ := 1710464320323031256411578239998433445274505850862365248462085023667184828721662888478591135409938822175911480493680518249012929583508786718624440692485947287408046150012518127924928809385275072394036243755601805110695173223868461682615048553313668914743687961094430440305628676384032441049756952369991866794

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code98 : code (98 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 98 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits98/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod98 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 98 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[98]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 98

private def fastDigits99 : ℕ := 1426212654267053949661855366387462922714870678865870029416125716958557208370569407593253142809922758813554943166985901377353162291983776394606767923112307009964050727040433294160805599268499408141991615482941652844208984513155511063499345307092313722693718583483714668624771990054247615904976099467018368874

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code99 : code (99 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 99 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits99/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod99 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 99 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[99]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 99

private def fastDigits100 : ℕ := 363351156313699630124529415398187909777889380418046625754286042028287212195697148001953154821035189055688155467303447508576316701770650472882633088255688824200056854817714061117776026474302758488996490066902516223541154099162079018770972461521906739066293126706784715185029702271588242020142322079302181283

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code100 : code (100 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 100 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits100/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod100 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 100 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[100]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 100

private def fastDigits101 : ℕ := 294141981185970263340556159162917703711051528310981615066547425092912900465775255064192290215974247228014917571022268153209596532964637470984571790718204083919468557796007646805556726895216887582972607035963691902806124714708657120308274485145866154210048564243857326384396857582053694720797342008032578296

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code101 : code (101 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 101 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits101/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod101 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 101 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[101]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 101

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
