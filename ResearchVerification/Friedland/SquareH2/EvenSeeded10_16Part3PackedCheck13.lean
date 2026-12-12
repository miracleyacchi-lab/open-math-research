import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits104 : ℕ := 2299685392487853953945808201310131243143507243401292343089306029211751506233832419624398130689489255813481219017700205228351349509718741165994932507477956575702881418158909647549523417549851599107479655264470741153489197952961571585969016299255676636625790432354156675924360848146901116814485981789080886525656216780498636702

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code104 : code (104 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 104 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits104/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod104 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 104 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[104]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 104

private def fastDigits105 : ℕ := 656741550111221113316575974528712314354972907703501624774476369416405592321018824322011404378766802948893042699771516701082623653581751952791732459124883855323613814551247848435148100738464757019853493359982978025651858497478047395531693242226325399227647200577728962015534814851703842647686051572834599681571557422488242948

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code105 : code (105 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 105 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits105/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod105 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 105 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[105]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 105

private def fastDigits106 : ℕ := 1352143942828680802791108444761725516347465838785650649772310413214845249200778898511727197517244896935737503385833980220107817135648036889396218360382117643673965274701248123760490301847578836568211210265238573980069242591178930833755633020075955224993281725834313280547859924586851814676392800488504705525966460262821474683

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code106 : code (106 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 106 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits106/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod106 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 106 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[106]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 106

private def fastDigits107 : ℕ := 1358482400910667914769585990814594919308820616407049350112259220571004236611769163629890072445952279738261516547958786532670448925562291481889205722816391814780183063990044764785904387463971684242639939921891691907438421247078807840368804868560243900086196999791949756102341114523213674532925872720330348897519500700616666302

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code107 : code (107 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 107 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits107/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod107 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 107 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[107]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 107

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
