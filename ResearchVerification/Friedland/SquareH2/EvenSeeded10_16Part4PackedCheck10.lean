import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits80 : ℕ := 116175230839024402421234651159717702922409837595908303456324704669948805494295889680874658435536367817702812122147687871508409468190612993141633142738901717684527839447364875781729335009071605882146649332804229654515188906868508259043028855752717724184379715554809083804701971587486481956978269742363436089

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code80 : code (80 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 80 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits80/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod80 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 80 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[80]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 80

private def fastDigits81 : ℕ := 1431156353895298977777351873995658698917985264221353859295989478979995258077694281219338717762876565504592780851190919198389345496396748709437704052791170907957772292284462705472693848685171909685747816425903332049063984927116505563685246244115489320593791898627520674637329260265073870715074955966251946667

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code81 : code (81 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 81 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits81/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod81 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 81 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[81]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 81

private def fastDigits82 : ℕ := 207629657057252453878075828768184871628327938481577807542787062603838995176756835167544284349146893678242605414861009528467186525984980932330684092364474563407992099296668686360238449610621915225762770304436465921182378194561253985926928853628662499813846397081716652624259716447643132261745197035797073426

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code82 : code (82 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 82 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits82/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod82 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 82 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[82]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 82

private def fastDigits83 : ℕ := 2199874773264140050751577230342164035151042082182847933574912136571604895454789574762435443623644042250914698088739458253107965014301693578848682269185663367000452197292218439822407976507280708336233448843128974460964695820057464971455230575119008851622463128391860114904537246358475751610894192128281349277

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code83 : code (83 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 83 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits83/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod83 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 83 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[83]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 83

private def fastDigits84 : ℕ := 548732915902527172812887789036344757047599012426812160606039037807184175127005026208330974731119369302689673021284824327113526182064287192600447553145393883889912367070114092950074720213872717869907914710548929264626922570862579948928228890681184052010509694882657056759313197950353595266018719152785929307

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code84 : code (84 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 84 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits84/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod84 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 84 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[84]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 84

private def fastDigits85 : ℕ := 1836525595665095624016480044946367201244361182484157797067699862897817907069828517336853202716988145514882547131858451914067080029515259119504705111062434736881733917476439242875610607917066444646429496767428890877045536790173662801833265801656691174142393291946674947485273811406588138903055395379603918042

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code85 : code (85 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 85 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits85/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod85 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 85 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[85]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 85

private def fastDigits86 : ℕ := 1764844834146376322615192715981692168448768837107808483088494146958629991573952550932320643781192292266606135482001355765385111944168922519829336846857938567581254410923872362184143614992801010247940672087604463359124810578602481700843717791561094369562006497576595127707495680827327461539775415542597647631

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code86 : code (86 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 86 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits86/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod86 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 86 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[86]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 86

private def fastDigits87 : ℕ := 1006010402875403188362785287677538765512956485284613650985994979843093443584579530636122960998588847148896673504258002766274316194169557057160573854375065242920554595118501344947409429373978295582057351971580014499243996879487415463352392402896894010104806125747620817706876492349526318658355138172801266837

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code87 : code (87 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 87 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits87/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod87 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 87 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[87]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 87

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
