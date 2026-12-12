import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits104 : ℕ := 1563100949030234624910508404786971522656420395750248440802233312814974075931020249438859077252508669483988269815698349227549328449437902256345407861692294111445917076914225832604904905222116816363992747681923933717028262331358518021974559283426128663605509060166719659217564452065043492062112464979072966863844858425266886667508481506403273874

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code104 : code (104 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 104 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits104/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod104 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 104 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[104]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 104

private def fastDigits105 : ℕ := 666478153910731013935648699731377495487724487244137248877968388801038501354431164553374483749564366785730272970742210067535557211898656250392659209410471800870825453275472896969132959153792213955036596876099665785690058192514619692392145823578767588085584956481962134557149709475372367299064880994830769098317130485638439954988471304098648066

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code105 : code (105 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 105 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits105/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod105 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 105 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[105]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 105

private def fastDigits106 : ℕ := 577248923485947657454803373934731324915363558510025296567425452771639176872904899100781089800538737155547486740677757665427080876011081300002112106606841547170923139135203371497171936668095517843070372181762507383064226831397187926982055717079692899035767100202945947561092339473950460690761830878286569020307584541817243070176910562986620438

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code106 : code (106 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 106 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits106/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod106 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 106 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[106]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 106

private def fastDigits107 : ℕ := 1537269077063342996834267667261071123915090227420253123372412442193607000374041669376259485296641384394182153736401840120171915592619723376679756821187593269064540792001990187855564994232796402270377445423687886709134576147898596396699000976662295429420828046526461324711064744678590178533799632196508035672547946139548277642082145779604320168

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code107 : code (107 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 107 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits107/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod107 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 107 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[107]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 107

private def fastDigits108 : ℕ := 286729856249384768507860178624705962941140329739893627145359548966864483002451217783648119607774009337857887744222887300349712938399655695586414025238900821492802114372522226125856636811021770186930737488666776798017158717680366510323995078000123846608672474199198083058036826640392527924531437414197004613990929193353209084613265309491564289

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code108 : code (108 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 108 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits108/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod108 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 108 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[108]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 108

private def fastDigits109 : ℕ := 582629235143443869066520876433178115926517918529198128531199200365437663253196398798616780151093421461613730011842292092427490086826726158141034969645789538723727957153221116874972479850423468032728202865938996873530678489701518131296476052321853950508661281859536172800963033671291583560482076682402395123393350001252320997223902781991903636

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code109 : code (109 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 109 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits109/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod109 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 109 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[109]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 109

private def fastDigits110 : ℕ := 1213962740212403496273571490377028370843472842307192701438990746802518420690597788419330893359437082542490538462814666827714840241157420588725138249847779894264021950446644484691114470979701620728409761457656984730883391500390663197105796359886907343859037103538760088085135475667933942507032435280228011384283170738192507456323506716474418537

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code110 : code (110 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 110 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits110/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod110 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 110 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[110]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 110

private def fastDigits111 : ℕ := 743298601040323283153434400003711899959396730978334489728571390367274872515651216071544225802189788372957170827762416699822020171670443253179721230864368272895558734717270331649900577402180751393652996787978934986991713375933575044022111033858669989757731530570234563944116400464182914752149698427924095576387081467632090384368401294745921910

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code111 : code (111 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 111 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits111/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod111 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 111 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[111]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 111

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
