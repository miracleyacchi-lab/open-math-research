import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits104 : ℕ := 1715044321219523499099319404427035471465501500708503265554445407703052529278018114537995211626598400259308655998680922466774107375449056668795961478467703356213677701690187089487823684289489904914781007302368341880018828717907543194791914157984583371708684300552964736473620020409575101558154066228930131935912895267853425132498049758098197404426117366349920575

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code104 : code (104 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 104 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits104/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod104 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 104 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[104]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 104

private def fastDigits105 : ℕ := 484990591713751418839674207341793137318628630044322068572080032179159230279169321690695468121994867310970330855723714727523718019969640351122809552778119776904453356120337861182467271062652107627150595049270704419104323214846832133675755669793512717038120739007028679414095193232968207853735567434968119360837610212085881754010697898582010774223222193124123252

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code105 : code (105 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 105 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits105/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod105 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 105 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[105]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 105

private def fastDigits106 : ℕ := 2723035888197084069496555841515348771974012008267587873469632836716385721632735794365372244722666550591493316163336365610298730930807149832567142204500478987651436133626930091703638300956641365696179842609235747667282745711628249820572301602936233389846657524159392509197625478762782842333206891737227984132015073933062375097259501425074560175373605567209538439

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code106 : code (106 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 106 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits106/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod106 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 106 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[106]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 106

private def fastDigits107 : ℕ := 1709200996076664519434738953229297026288993557504613120475829810470094578047906746276724844566004543495524549762164439935355559435305196439021450161165261524524741576750008022970870344474150912369812730102111203094383800860029287074428011240647284848150302525008817514773088539320680432969772949761654001219075864067749035455908918220137061001612826470814120909

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code107 : code (107 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 107 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits107/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod107 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 107 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[107]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 107

private def fastDigits108 : ℕ := 875538517411934609582018678356362385017360736949127907307617978113946938899536271702158491680883586117971899490125131956169833757593152552447939577777007627387919601249677364205030824335058544039748950647439473436553566961381014320821235021843202038294986553910703268008702689461660093048724707475528518511858344037914559522055802482887615662794621168870203637

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code108 : code (108 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 108 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits108/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod108 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 108 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[108]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 108

private def fastDigits109 : ℕ := 144556218969425585339962822678793940543960935322246515734207106697801549289451590025770438351091166685283421867807449074453774384509676305401338798831529317990486376785131870858866345625737042240009260456796033850430294433265114500537654452942012666670257902355448007178307863400602938825782296509736008172846972869410375808227652015475091936553680893589033158

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code109 : code (109 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 109 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits109/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod109 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 109 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[109]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 109

private def fastDigits110 : ℕ := 1283572898159811356306065473647818142435482398719040397964351193715336656867063861120987620139601643551701604160729118544296017173643566140597136262118903086050849744526440689450410718349201575865709104250264520498953089033278582623108816534841744765309129956845166216848008748424140001060111253889682549532582024640594154409693899192309627447088140794279822584

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code110 : code (110 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 110 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits110/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod110 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 110 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[110]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 110

private def fastDigits111 : ℕ := 1079554426796779322193260464926335943536541217106141198735293140778807189980092144143593777332368652358244034189510612891861749898396525486238636071856232598680681229571559980400329977127745836981216332347432955663363810385897404425093468757075832143180033214208792470027290855841069304530642539321115070044384908671368066065591352298976583721370040529217232399

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code111 : code (111 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 111 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits111/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod111 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 111 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[111]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 111

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
