import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits0 : ℕ := 1561351479401219825751785744195723210187511358858538884304432219654821025364214367109684751288344949340480310016093755856276727246404568251728238225558438436530019508451591900679296092266490352011545907171160776806711927069989122494164892423288518077768954611845226882390454601418996389809776779849889092899726483948878418

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code0 : code (0 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 0 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits0/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod0 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 0 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[0]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 0

private def fastDigits1 : ℕ := 1103803647410699551540855970762540091577557758971744713712851385814996160998547442954759255880263146248176218080991245117973956426106348309237504504428710217917082491801687140467706086536996712363808779427242710544260558178155787379314649633824526033308316021571230281557325633889369971390735833814322832779927153796952758

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code1 : code (1 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 1 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits1/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod1 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 1 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[1]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 1

private def fastDigits2 : ℕ := 584215823221155796129443621940228242863323231725404060140189742852165974680334358039316941803858460679238484981738237824819606353744944120286580691989953718003842188105064293510062118632009300093113653175417468531757983705161862695834324458486485303312062147174787131296655060208947768159200668885427337803120565753657298

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code2 : code (2 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 2 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits2/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod2 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 2 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[2]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 2

private def fastDigits3 : ℕ := 1972371155556889807412075658510569931852617170141123685775702901385399958193803314901009805784337303641394836298974001334288330806619894280253871603380951115732213930296453797584734456573262170680088251890818040259262743115224375988380906089166261253887299760266197660574838294075277149837920003718884447923917445827156619

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code3 : code (3 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 3 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits3/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod3 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 3 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[3]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 3

private def fastDigits4 : ℕ := 10341792158942857777388833547192325899911046326199163206259628194590345193204557221612524032301369048976200128716796077985891796247767394372636571422842262573697141626174838058257529264845966573608456812244736793709868303307638382274209792072199744671451522004323410989082153758833066249184395891848897416690465288097334

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code4 : code (4 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 4 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits4/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod4 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 4 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[4]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 4

private def fastDigits5 : ℕ := 2520394054039806730583238170131649386014220245049258704818009861399507829954373038446295325116430870986395145847245436598892403280112226095025983703289085309652894697828192881248204790296039177596613384481374524997206494881982907990697013058697870250982741924178839919620800443340246092899189753197795434895431893541091103

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code5 : code (5 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 5 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits5/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod5 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 5 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[5]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 5

private def fastDigits6 : ℕ := 2329103147078129513154153516862055886204423515543517459613889499985848041863896331144857368419421656026660122245490785822059579681137586545330607270125117330423282624505608735487444808804467026025184307146959153109033453566711024529117440543849334123935629609829199540730006493976374007031256222162310016699752009285355378

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code6 : code (6 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 6 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits6/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod6 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 6 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[6]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 6

private def fastDigits7 : ℕ := 2385972787839023224965256282541473026939359952500133185649760537046250340568716302920536869694792824499227367554760030408369347764552599164017618269387588101662676810733697581906925342002416563476674884727950059044253972180587807302610235078911966023737693577091493860651818966964323859223202102337101967953117444347632381

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code7 : code (7 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 7 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits7/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod7 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 7 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[7]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 7

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
