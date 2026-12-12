import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits72 : ℕ := 630277167079606563348334556992497868295641684105083743918160159402899306654500434218821155937718880946930081832164416869997832788252753988672145447444527279613787798836531890842752315509213206494865884529897759344872803269867998757260730212047401911942098380665292167786383468182284699746755788145858509176757372951212763292990374148542863514125265670870639405114843799672561797061512

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code72 : code (72 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 72 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits72/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod72 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 72 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[72]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 72

private def fastDigits73 : ℕ := 371302674495957589528482241323550940291677336479896851156218378970664127505144876687874345721911690835966152662908930370971557858426822915852033181097251135991019029768685396707868168885658893890086762746198300469553425722221983069946520458717552449581852631029865658656848275500926337007404743390009829368952891858881827285342340508967548929877358375107966242555927803692816750359477

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code73 : code (73 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 73 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits73/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod73 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 73 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[73]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 73

private def fastDigits74 : ℕ := 2805033071839119649089916163364440382742385178053596238302171450319074885713402728027636795860632008200665411429766477080491959166651591873998715221675656353310361654689036702619579566418526240009253178232061122687728431567857554285167391212836007422323581354841349262786227139445522081021814321975514445319856132258231631694449425912360085990341049611586854515064513989616237304766292

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code74 : code (74 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 74 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits74/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod74 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 74 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[74]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 74

private def fastDigits75 : ℕ := 892369821204943845954733816308296036725384992084212368509238114153573080421724403709113943754296048566572846909705489344057443413342744297852341732940002924119467451174297420056425372811097924386915698798409288829548156178422666582795383947796918999487091164080304960828188409293371574728212399643885375671291345745765896110396509976167660342767183642950171919907963368851320216332995

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code75 : code (75 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 75 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits75/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod75 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 75 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[75]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 75

private def fastDigits76 : ℕ := 1993790708349857966060490820278743644945430512136909689852080098947365479485154246107337298114000053247181673880059498605835073821040871721161279299682648588179126025065289982182186293189847268235920232671004204654050211860259797899818954966952643395160978481060299402427428112632897637095601581024831307741477720550344348318966642248212586830908845890586554440994038877968818869598800

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code76 : code (76 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 76 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits76/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod76 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 76 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[76]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 76

private def fastDigits77 : ℕ := 2751991345737577601122177566915079738836995130043098695121693341894226662055304771252331654923298243247395375727898280267752711316144982532842858312881275497445274850707850123711116215048777919406112194721669502463497001067309136041697023982181411942816288223614934591689773878600023055453037700587123583574952223354914931203702728439281191601581379095801985727581010705642534314374153

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code77 : code (77 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 77 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits77/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod77 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 77 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[77]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 77

private def fastDigits78 : ℕ := 2932960786838658602832223242456251681580190971198222969888339854635912587631352199911596651617102962699602101603176959831865799204854059851874731397172007844376337330378663621727070722530898025213607285995497338243032039487957065133289529809638673667471805895464471552091320311435418728224920339466529876405006014354881425518544009437253651279018944374110201882530153193740900357818762

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code78 : code (78 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 78 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits78/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod78 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 78 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[78]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 78

private def fastDigits79 : ℕ := 530428919334294706454407536668184787571203103676402752228939388719464432333843612761425652635003305074455411660793711613206800289002503294632617558896192370748899012565814216535466276441912648118425877087841362606928754361822262507930146111676280887098129221328632826719394739335681957991845572782768057339387375016550782854388469558995526401453545683813783517693835475376259397204475

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code79 : code (79 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 79 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits79/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod79 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 79 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[79]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 79

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
