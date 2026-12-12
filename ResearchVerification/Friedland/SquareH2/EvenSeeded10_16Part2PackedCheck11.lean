import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits88 : ℕ := 850474911410639861636590678357931386207087140091076725574659803841713014868667167069944443528972746977817862932401259766329843634587827792279451684795571308427238443710022758182744589300271541896869191111594155410289799051904076912492932019921094913632688214844607180025074322238554934162064609410491002481409899361292480537088767981465278647

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code88 : code (88 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 88 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits88/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod88 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 88 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[88]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 88

private def fastDigits89 : ℕ := 1541311781598594478589728444107019222940806232442068287408975823635801855223503953747305597034682806899025053415915600843096077659652430358774100444472980415945959579219714295242530177486269949170998790987855889411840592627171537873400184475002753786779384731916148970921547844633170739073032194895457216144849358300027884989774429271357955470

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code89 : code (89 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 89 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits89/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod89 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 89 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[89]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 89

private def fastDigits90 : ℕ := 2083521147149910272623301919412483961055251255181811111646466037126743242076204538086546360066053173893270019007616774725854973809116188445686956829862569852801692606668872844981312630443194099821087112951944833459804797236449162185340735375675016507759174201185705517281493197476812932593978760149582282811201965993527027426533847605103960655

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code90 : code (90 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 90 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits90/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod90 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 90 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[90]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 90

private def fastDigits91 : ℕ := 696342738649551706926712502379645897283637495566935852062250063797351670042471189949210082204713395238634120189692034912964987682669619326778745147003637182699812253472505855757850121312940864462833932414188555768884287307193295310476223001820918537489801302156487758202241883775800086339525912728044383752704605295893956290733745425084479179

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code91 : code (91 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 91 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits91/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod91 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 91 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[91]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 91

private def fastDigits92 : ℕ := 1469749219779369144914460426650768499090267710465858881095243471075735481528896801230461856017875107334911319972239112793310902876876945161033038872508444790279998368280255656549660751811822548666514631615226971349694020395188073618208701498433876853897346874891522171836109810668974393243726329504109788299180708242827559396809434574023988084

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code92 : code (92 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 92 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits92/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod92 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 92 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[92]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 92

private def fastDigits93 : ℕ := 184408827450177521825203161204640456743781878311387377743310703633064386510935265932186153116773272618239232295079159748173840270767426714859703554418392074658609351447730216847413122797146008063722101583366585765070494888465263798486087320744624236741836711210841977841717819190418257427316291619445545303265312280962513287717659837422677371

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code93 : code (93 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 93 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits93/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod93 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 93 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[93]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 93

private def fastDigits94 : ℕ := 429365679019713815874683067121022462525048934235779015390660929739493164041955696260837846026904636746004141020587777350544443846697083372106530502387905933532008853241410643911722392050711802076672012856696951114734333195122833111013918480850103056101827448386775335777505071645149835635671956846611861430017733098472344891140921445738468340

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code94 : code (94 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 94 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits94/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod94 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 94 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[94]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 94

private def fastDigits95 : ℕ := 1978933777476349919991772940196655942713172327587116730134461904249847078819277106938461421473870410099495260366682971758097481053380607790485432323417146000175417928670432554554717093863064226939590336544675394394522874226391069391502175364881938304028118053646498081052578529204474570229048788193034191817948706899660183046074243338744751680

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code95 : code (95 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 95 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits95/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod95 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 95 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[95]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 95

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
