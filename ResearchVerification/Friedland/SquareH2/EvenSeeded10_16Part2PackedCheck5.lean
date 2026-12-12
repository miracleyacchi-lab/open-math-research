import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits40 : ℕ := 690131554657633101159970577380501519388691067127552742698623690180904937938439474098672755682516409575412613038276312897411297235741430376198255173080498806797527888094860518190301730624300527686144724949363929776537825297763724546165703218784296832389137996707778855214786319524949210377178785452420767066280171340997330763378123051053392

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code40 : code (40 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 40 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits40/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod40 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 40 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[40]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 40

private def fastDigits41 : ℕ := 1456639464597988592746783064854745336353938010811909483683504443686913545824577534213406795469358153903927525072810981272732730200801871927662390649746905737057661944808427503919657548713650865574913952864818770004704848410803805354907112520778398390453391537801557496194762972682177574006576337849290892998002018415151738882685832040250882

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code41 : code (41 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 41 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits41/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod41 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 41 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[41]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 41

private def fastDigits42 : ℕ := 182763951883228841180140299225028416736240269629210790967901811130286443574662164705558464922427943229779668416155498099866615466744108464153802469016795762091028522611540935398307757546953148341775205071191159995468335928077323433725908782360777713937183032651447293929056164723746124590300208742286657510099771473760686355838179653417483

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code42 : code (42 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 42 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits42/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod42 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 42 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[42]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 42

private def fastDigits43 : ℕ := 425535856312898916774043564426626156200957707325421502561466585420847657555852290444557720639552123959965805966249305661538187104622948004126039493354259385583562987121257045782104003853225690136136302809664928302130889740302388632075804035703557168231429413845800554125371309287038451597892076501568691372159795611962713113656129616215863

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code43 : code (43 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 43 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits43/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod43 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 43 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[43]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 43

private def fastDigits44 : ℕ := 1961282237340288850548565944363340571938818825726371226700670499914159226433426499933767418760394882152725942960116390244884399133438223266263165852449066781058927423376770341770006936398618860998838812950549421005996398958876317334808981228362953539945285987821236576461855569701843712319552220632666335207002542054284307341166815945572536

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code44 : code (44 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 44 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits44/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod44 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 44 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[44]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 44

private def fastDigits45 : ℕ := 1112939799780138151902772482574119784931156335907901042509330055196859933858005935092280598069636807092550242538908825787545396622209398462181288951906232239494308442761285000449062864988613004747040796816571536137768349812834634681193072467806961432593132304714457072777985153235892502985316347966804742064681649740549560362928472336776714

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code45 : code (45 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 45 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits45/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod45 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 45 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[45]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 45

private def fastDigits46 : ℕ := 1800341221983663089993278766190473508421610438022142645646817750825031706575880667072879769614678672842522479516181774287261670265685928715588672434065625831231086774040105184777045580286434452248004356376931543342825005944044503559811024869842462694012161130971684187281974058297188364913622715813227252546267083332143432005865866237859456

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code46 : code (46 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 46 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits46/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod46 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 46 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[46]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 46

private def fastDigits47 : ℕ := 1451184633404273019180465779262540514689996731619177533008592392593092446919787725132672870675956508477527126523694959690996060915771662544934234401077910475180967427804460018399091217568979553763338996587931938396877816058375838357579959215718787421196550388099632945326677464355466416387877322704929413203607158904994390315300776041894799

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code47 : code (47 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 47 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits47/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod47 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 47 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[47]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 47

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
