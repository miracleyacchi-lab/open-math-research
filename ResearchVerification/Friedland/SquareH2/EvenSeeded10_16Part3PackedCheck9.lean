import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits72 : ℕ := 213879684365750122258473162081207998357769359281521544081971134027638903877656051097344515551986596043176628081944704403178063947436340602359876910078332977665445111860865544031897505995023865039336879881721100455297170544877796812855782716364786016401401306274094001165532389273319643011357011273229722139407828950145400898

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code72 : code (72 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 72 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits72/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod72 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 72 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[72]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 72

private def fastDigits73 : ℕ := 153890176763483180162084296707561962318006291626091492000525638273425509552662840474038936605972280337840389054207589074510365898768853541412467700426530707997936000904767927983121557011678194123857705756181809591120176202104049142152233867404358908839330876972731115376693479305343027722212517349158662302096808835490708495

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code73 : code (73 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 73 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits73/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod73 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 73 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[73]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 73

private def fastDigits74 : ℕ := 970282061932352821049703154778858802451204575993189426050770951559742287043655666052863291063123196130515497037547742469089297924242064408873319414562779256797810106254484387758330546309956199758038922389168220788720419102935129944638176440987960921106131545033356053454010083506957745768380123203617988564939497375268046395

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code74 : code (74 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 74 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits74/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod74 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 74 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[74]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 74

private def fastDigits75 : ℕ := 1711035842946271722991229641467290891963789540583602130032953780421374647433840373454662803023882995209082116545356385903207565511591284254113233968400085878979336437316798297852054000781131378565739688203455924430590372045563688312150665925868259494634440345610932778789841428984103980433640666544391273008720474124214895109

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code75 : code (75 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 75 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits75/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod75 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 75 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[75]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 75

private def fastDigits76 : ℕ := 1948390152745414579374450068371342016153284741851817895950162316130505110354596007165997309332888519449339417146307410679694216606837013545955178522038290714693821798674293637396576288178509797159840862234908575779952086754480056024059482682961622547088003009939466668143581974971546890094749788179253479589614258391686013988

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code76 : code (76 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 76 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits76/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod76 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 76 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[76]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 76

private def fastDigits77 : ℕ := 2167485748168132420021393957797401900291699722134195709127334360252605234308516563302473125105473133415257270959759993384601017692053306961238526930233337683319310001309068934277910381613620086486567958849699464757901017925753989106469007833971776718826919015856336261974255965052048423013325515965467958624193621342317624688

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code77 : code (77 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 77 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits77/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod77 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 77 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[77]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 77

private def fastDigits78 : ℕ := 2556118131385264278954679663563179168124314515524240050161810028707378684143941652883545738980962940727003858501642833684809652878590564494597631279468228847988705418202681091125888411359782502559312955706979785805556610588162965689572380401290016641755194169406470143316948315005675621482618003336465200569371587576834899529

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code78 : code (78 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 78 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits78/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod78 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 78 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[78]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 78

private def fastDigits79 : ℕ := 941590992552773119273140737516846859535680423217705318339427730873363429534240202356192665197390425352180889480821936517423734157712660109452054907789695055803245324797466662433794672861147677041913061549597675572204729103912919284720480760226780520554055245511843813980128301697605385915579199597279680787539055611453265981

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code79 : code (79 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 79 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits79/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod79 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 79 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[79]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 79

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
