import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits40 : ℕ := 29398993149282953097984961911258038248350028200204538772667690104512856954178914513838678606535434006763488949734814894767780078090949496819349375850197106359296189606705358691324563621904504364982602727368473416420107306355671761608575024917665201347660384717079701184045526774517115724660250513682101

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code40 : code (40 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 40 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits40/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod40 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 40 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[40]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 40

private def fastDigits41 : ℕ := 2265993428458337486666503332965133731939867388834929222412835352131981147031960784708170904015266464897040722789275843833300077257395914664085631250824994541708350045075055893165972568053129966103692591193886967841773397742925108995333573331701484109365225012104064393760554415901866960308655868374420761

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code41 : code (41 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 41 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits41/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod41 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 41 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[41]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 41

private def fastDigits42 : ℕ := 1440437516806601464268592660929523452576004368331028691013705149352363751439338333797739163175622714973024439989797783448173664845456982513525807946573931189420760282017126074424884219070380149908081071914345836698370373939755750355265686974812305503644271217260889830501656926408701085063917330540934922

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code42 : code (42 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 42 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits42/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod42 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 42 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[42]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 42

private def fastDigits43 : ℕ := 1719706446164705213773363097950393780184220088777934534848223905935346075295516304478104895174302758752049950182624089268567243947912079891484123412302523230525246908288804891877940260090304637206942445286499289173196624464115182195419409123997649156898698083922509665237831508322011286048677573748722091

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code43 : code (43 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 43 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits43/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod43 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 43 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[43]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 43

private def fastDigits44 : ℕ := 2052866592912417017318557533753843164580264444482100389945634861314705263430624372592508650072923382111499315096196047209172086889069871861988769858495030859533425061487553383912185621244533686463980803474891208581474495781533725131217568535749834163857121913192351056795281354001706506846365713105990833

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code44 : code (44 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 44 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits44/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod44 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 44 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[44]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 44

private def fastDigits45 : ℕ := 26947171532456699106757723882631394499594831997103960505127202335127672534499806864210422657859538397668199353824016973792150183853099919995351615571469311833637250727684701316469968605288355853917526053981723897792635731039725025074406642254369715612919918959292353044612954040647684351889827235117415

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code45 : code (45 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 45 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits45/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod45 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 45 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[45]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 45

private def fastDigits46 : ℕ := 2160655356034546135354329026842570653502050963485134771605548612743849608799372146951406098927979724524300460890793409379630964838123015050854764576444686823549879953856480040980213925302282836534390499469700838960691714978456835792900647099168785707311322903499678184926890366760909100294798612152969319

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code46 : code (46 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 46 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits46/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod46 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 46 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[46]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 46

private def fastDigits47 : ℕ := 1695207453243838437970098742838164038619493719267749686641903721409481476610409713525120395679075656784883981998809243273448644284317550160866132430270939539902708184754892925917563616802012172286603759357800945786237133283262521839741139956632122091124417072128577743211655357969585982305496519115580137

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code47 : code (47 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 47 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits47/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod47 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 47 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[47]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 47

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
