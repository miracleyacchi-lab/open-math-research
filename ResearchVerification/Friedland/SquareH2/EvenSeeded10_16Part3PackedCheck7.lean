import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits56 : ℕ := 2543077600526163690679264876868929632592836453523772595734052071117499136842352194461524457534061727643662989252729277415748327151158409902562333979448883705369673253588589869436552886475090162772402013647581933650840789862491749372344816534848963704062576011231380006088250171474867349649485923292888777372063411703299796336

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code56 : code (56 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 56 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits56/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod56 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 56 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[56]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 56

private def fastDigits57 : ℕ := 2350065075401830963114387045019630243896611404583750491064226444902183576574819292657275870486327980212571217249788782712402919633638981207535036066321756780399635613273007743785385850328711298997392264982234692448950326010907660259784662033699415057302793144218596745232220039508681588600773963736525404968701481163137128267

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code57 : code (57 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 57 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits57/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod57 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 57 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[57]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 57

private def fastDigits58 : ℕ := 2407446542929572601224173381461729883282781418770724406627872580755147892068995421654013016652916510486731334982386513919732609357683052120530855014196608296021458162425914681533072268642916240389563693518560014916513067034999599034258600422724124992988154692282538484196589978599458865505143427449383812269383868651286705912

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code58 : code (58 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 58 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits58/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod58 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 58 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[58]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 58

private def fastDigits59 : ℕ := 665114680254951914558367645018347780926591092311875344072704033186933441409921120564798199145625409026753290912177767664703557418982846792367178126402395456188859834049432677853655759339870548039561880942644145442197293421993276089132856032739981189955306551131281543435158341900667706161189134411312927101083902093405493339

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code59 : code (59 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 59 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits59/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod59 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 59 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[59]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 59

private def fastDigits60 : ℕ := 221704585984875563252962835545181742326363827982999165566709835651221175242575182840043878906501737868657128393876586123690163224433128360549704804258871432515181019220414427564677311663246513047030564788099534203765029075176803459520782378684206194765994954315456394370217611366487038694216939119432676099485471421554007153

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code60 : code (60 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 60 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits60/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod60 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 60 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[60]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 60

private def fastDigits61 : ℕ := 417325476548906006129265116204207811471028379427874948990035826940814420943021549533762784232712244392462281870893979796943327758581815434154984065178070458896486861380650782682742119145942880112726222087170238731914984410448431070236115863235077298647980135089679400763519643018064218380411196865514735051174030139354901280

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code61 : code (61 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 61 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits61/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod61 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 61 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[61]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 61

private def fastDigits62 : ℕ := 485143295740486346629489930313028430688902346138414729426785228696783315329301748567495243201663566237693053914256102749903760886903737580465263222383660195518671115110268703132401833698350060256243036082748664438545588643180110597523309691127446911057610293153837581823017724950313539809844048414281712321660560346948564345

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code62 : code (62 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 62 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits62/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod62 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 62 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[62]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 62

private def fastDigits63 : ℕ := 592081457275015058071291246441017054470252692501744389420036006804355740928493913689983400336365355266317268931582644203390925888108098070520063102786918181341709544589152418092454791220337208893876701751843218743719591568107989271769000431683323928960464387561199848969330779169909266652805802476718084068928809272392440356

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code63 : code (63 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 63 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits63/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod63 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 63 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[63]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 63

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
