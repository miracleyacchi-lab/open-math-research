import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits16 : ℕ := 264569871920051896087617689075624884405563206781376995711703671017596901188316120927269505731455437509328705942352721305130589539628676463714034341491685536196539988088517932153949891446833199520495523185455556140693038668011356904019947558227171522271725409215349506063806157897261510180550399681554512

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code16 : code (16 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 16 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits16/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod16 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 16 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[16]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 16

private def fastDigits17 : ℕ := 1271406970498090883613266133969285562662580490834545385170884229812944720968200309534895039843985416431851258176752380126890274655439946442897278681029043016704088634205597456715165151823541432892783299651245772969965338865990506746144079237261281411117559233359550131217652927547812668642820230541292773

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code17 : code (17 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 17 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits17/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod17 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 17 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[17]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 17

private def fastDigits18 : ℕ := 97991075044738703185421069552582452481492947909845852417333647183836230095668074953013153939622795626975255436877764423398441675671898130025816070911367838567418252447616376792197754824359568733981012336548001708749040585701282667344202930744607018617389700286040481882986703326648097205546189681155412

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code18 : code (18 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 18 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits18/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod18 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 18 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[18]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 18

private def fastDigits19 : ℕ := 580584053102178299223427279680479747132752355049700622002975345764711716031887592111388064128839762295798477769154989496456565383085211167719714162030990615268463024020433665628586582760206439347949689248495222022959893279029998016127131063707667778519425959432674024483445494745898897586194343640852699

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code19 : code (19 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 19 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits19/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod19 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 19 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[19]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 19

private def fastDigits20 : ℕ := 1119524427820959316118092113215901497688413148938065826925972564205836379027327380544627915036092232269201832333461906084402235092668487707115474152037445574880068131673727612137552275870286175214954506398232727397155682057912424064167836401397273222516362438239452369633318003964924149263141950802667386

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code20 : code (20 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 20 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits20/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod20 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 20 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[20]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 20

private def fastDigits21 : ℕ := 1161169234718616522513625325521613931909394419395078035892037620434135489197168093456479548203454452616890078553267233827615531268660693386221361659314690472641054055407211250284706309626578046179422487622491012395005143268360316242305225288614367675542968912004929498442648620456438568103130537756988921

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code21 : code (21 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 21 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits21/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod21 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 21 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[21]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 21

private def fastDigits22 : ℕ := 2341934362926066710627133849004926447135483125243353294325346092287628637535053186506761766930938931218956617728232714376996993896080440148103569512303365535000221916370154937302071436476661986612693695760774118929269260667761830153569002300612482345850036757580326355285249636550567853696982804163297708

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code22 : code (22 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 22 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits22/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod22 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 22 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[22]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 22

private def fastDigits23 : ℕ := 597732987936731430916126379553770213087933556915468848303820639738000461311154981485527316959658578322943160180391316484720622026632100684642714758466676533370524455159705214721511930863900790954143555172973169677555089630066289449441394943141396960854952839062710393060349096081261999432429988583143827

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code23 : code (23 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 23 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits23/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod23 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 23 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[23]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 23

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
