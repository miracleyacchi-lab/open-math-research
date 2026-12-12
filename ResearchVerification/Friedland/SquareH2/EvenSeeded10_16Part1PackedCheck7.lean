import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits56 : ℕ := 888730807676962152255867351509392993646807557872774430447742931829877528849935120875720271477998685683652233167640305702190697267364192943065063411390212967589692101175506456446955963430594907024432382043975281113655215030866158734768043147173301399012852983087658188292107761480071347615978613458709159292592028151341471769517595014150425795156782221657010222

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code56 : code (56 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 56 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits56/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod56 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 56 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[56]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 56

private def fastDigits57 : ℕ := 2764940170418722254716359349358043698194321235047730238243013118017333960015568630279358142254475819058635568855863379274555316578186414909555758832466116872342957822828752381482288028754565959970940366894779339941326862887246230595162875848954798551139907488146008026480863895729695790273947404462101953048741566612574387043495885754152856885141734710477282846

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code57 : code (57 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 57 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits57/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod57 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 57 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[57]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 57

private def fastDigits58 : ℕ := 990383383196768226074042383392328600581452921484711311347847689100555776831803980706287360719132835460872985820364685545808715863255598020042327428013728681453171675201339871488659257186178254807159663168123056383506907783035260829742153670179736874397786585119970593907511347734772536042128641612596961726868561598171026296730115740454193008726876682816038656

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code58 : code (58 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 58 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits58/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod58 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 58 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[58]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 58

private def fastDigits59 : ℕ := 2483219964900656945117636789347591443306892792348239237043126648408894369216044037846383028561207950693181607291059748947173917841624295069044544194617025589815918824387190035397440642277156101370748482753412895288060847776072548505586672300489818015652470879049384364054970151068947257074672641992524016979223906984433269798358561362639371118094546614982977813

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code59 : code (59 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 59 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits59/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod59 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 59 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[59]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 59

private def fastDigits60 : ℕ := 999097596581201406087995978856833913488133722605025114175410809203302926377486245613331015104881259084842447316363365633279031158981106514344807594817809057152345616062379959257106999487962057235609914007906350767280392865030659331422996295240178630949003619520651030042637597532301852181852611152432882217843566015850183223724655721511957687276396839325933105

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code60 : code (60 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 60 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits60/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod60 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 60 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[60]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 60

private def fastDigits61 : ℕ := 1611915655522125239274030209557969422536882797380241045925518727921748175097963559056104034249490281419559726802888250392865992701977713262405368646061300346224877638493499053834597115342475759522799660857606275462503350239850574496473529888293227348208612676718599501489878364624952053921043255657856745615127425130110127683280368716893041369433347311607059794

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code61 : code (61 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 61 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits61/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod61 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 61 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[61]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 61

private def fastDigits62 : ℕ := 871305658738882695570856492067958525573494229485244264216467100473203767276152176877474972966726340800847578277618103749675126341079608183521841375514037058327365018877843012673101337648740314280327408703916542015544757857960844158327541033928004266151838386001776003979081063606554105512414319439667486032736605011887649959706851547268471179588202191980786554

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code62 : code (62 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 62 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits62/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod62 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 62 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[62]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 62

private def fastDigits63 : ℕ := 1565445748424592554813686269512108155892041424185994306310948660512725124990106051705644089474696819670976102040906750795115269355423149949890799824744869041873430391489525082867643925535585326782612292289851488457111247698014437703487470409912920546693537989595556140493403391430643483127001386518828957920154376279600396934546354242641898504430943020151834291

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code63 : code (63 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 63 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits63/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod63 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 63 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[63]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 63

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
