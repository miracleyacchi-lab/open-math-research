import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits16 : ℕ := 223679435271702744739905815360430376163721745868917778745969646477514090911341244534409717716538079410572496407834568739515741057046721429360534014490119535117427477461782762016646938572088390913862905518913290941535849695438317883393541779319874477184728683933141198209746668680785145189361498592523946941777461624714307422203401067081330

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code16 : code (16 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 16 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits16/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod16 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 16 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[16]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 16

private def fastDigits17 : ℕ := 2236786218209565542901330511326578313876307725990453248632832381666562229350542328871743402837501203343821744245806665157863528588495589271394006225791135769673949503911048801621619998049470694068765181449008553317216763299859037450235922240215604093810794313701986053859540227913552121704050095724389901463830094992054038476941322127341931

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code17 : code (17 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 17 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits17/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod17 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 17 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[17]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 17

private def fastDigits18 : ℕ := 2100398143222737037659194230670334915497647937544711594092771241387621793897011227025112666719473848280012921041293315384198994151819620270094457619849444483651502447161097446968073681860737716459356193429171037897216218179743953781500495943494770279083180104838306174118724707439337046350835156377241782838325854710087694627639688719733961

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code18 : code (18 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 18 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits18/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod18 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 18 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[18]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 18

private def fastDigits19 : ℕ := 720137729330964488748936816654731973675600776481685639596635132379162898897677435533611516294202467375863736535123164683012497001409304216381183737179560689881331542561275151146601673854721856049166533392609831084091156203617219835004847139830303694087581149897202544776358508393060033233066677016555055944076871338096424727094981333154770

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code19 : code (19 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 19 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits19/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod19 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 19 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[19]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 19

private def fastDigits20 : ℕ := 1151126565407962786856029005845204836397714673562147329564391301669574495924666609198591443240877940684266672078270123579960745482469965768859524018741233852546936404476096432712347581244336009278272714152905785558448195614180658649242030704340586804747393511984748105187025873803973373375369876279361798299393744571694846966657270985773698

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code20 : code (20 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 20 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits20/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod20 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 20 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[20]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 20

private def fastDigits21 : ℕ := 717410672766106712425220488187241771669111743126465295313839933130247008940240997786602637705753736068569383377271211742656116755242621059424823488279038522963500387755896429393468720575140741946031475028362931581247190154826757018368864913679137248999495897582698790949752779227441034827010980979572543440641675405185653412214265546506063

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code21 : code (21 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 21 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits21/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod21 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 21 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[21]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 21

private def fastDigits22 : ℕ := 777420144498748164131404035172244992723624676401099515995607349331354507051919508795653212618766262753291411160015138080830409137992160800457842912547154232616733515329250675745330767588011972134225128897851162140160885288890069429076712142759082282858236454585656186280943108930611365575674043618200908751883368272455811367483779725859130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code22 : code (22 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 22 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits22/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod22 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 22 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[22]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 22

private def fastDigits23 : ℕ := 1085659829639441534203109698215995084983569593772983737475902513135079903514405999847978088398644699847226169237066581871342906137838522037224781611450838779314748019610079176152042538417881781753007693134671384535956406410755460387986552222678878908013306812134423515184664793868422841309331196143386618960672730904400258619069549758969417

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code23 : code (23 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 23 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits23/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod23 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 23 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[23]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 23

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
