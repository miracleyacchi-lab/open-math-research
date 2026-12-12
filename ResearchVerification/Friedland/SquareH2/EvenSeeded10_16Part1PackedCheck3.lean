import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits24 : ℕ := 1180161929229000087108223777593455593754742668111444235613696522379453962364790123316257853259861956068350039388857629195786281777181128349305733576140755237148442248852292869934604426937041679465917045107249049489254230607403106429697769498677229022019805248886694252879910575530739834523617820963526280655926499986497903325215960927405220855837533790363817

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code24 : code (24 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 24 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits24/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod24 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 24 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[24]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 24

private def fastDigits25 : ℕ := 2530153382344093143770502313190739138943343627399585753705231176807518810277732335577513723289336191283521054371142790600350534957078348642797930475917183663542380500770207190470313018117655548792841599806425457577096684949089081922883072571372162400724874647987900436336105346255688858861888284814868006056830583467751853964758140452484080528287355627737592

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code25 : code (25 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 25 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits25/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod25 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 25 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[25]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 25

private def fastDigits26 : ℕ := 693707369538014204694185427900288650641182403051769470747830552021055910875683560906246128087271483761496704520270466901068588756142067098154112174904890506879433549460557101785152044514770601960824023291402435352544668572292942698325211094576338769428622559230472778516631000259563498251795287766873006903968237039446204648516802800282751551218501198542961

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code26 : code (26 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 26 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits26/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod26 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 26 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[26]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 26

private def fastDigits27 : ℕ := 1007457462685888833009810449300244109935722864516572359201455454127153411215040225776198353724326991145829595070616227604021529277263534320266586890007838878989926251740279768796579354854714151278898682318877195479908615360547562911225833641172799482339730294117809499731871191580990366707646260273955458477057656241716472374406101054385971791491111473437108

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code27 : code (27 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 27 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits27/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod27 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 27 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[27]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 27

private def fastDigits28 : ℕ := 754152046296155849057096763181584183812088127839893208802647646495689763394878565064073586806050944178105365055542394140772481259786651441146906859029964273962848501934260354850996759707404403442166620783221949038749524477635454211714218964998918209382050425493610844394836083493815845688093036990262189384655952955729489267156806966875169021900830199933382

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code28 : code (28 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 28 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits28/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod28 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 28 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[28]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 28

private def fastDigits29 : ℕ := 2725886604858794038564454193883920982216812372439202101420958546909760488535738065913341162469418660262463682055685270201218017101377183145752678275724134323027651261547843751696518189187741386929036077000487828357280498547331227541193376360851904949641911150682068056350786900114076207105860655810005026575782571191446395562732018290902165769084782162295341

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code29 : code (29 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 29 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits29/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod29 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 29 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[29]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 29

private def fastDigits30 : ℕ := 2584843013924992407486005087536163470801524134468952399657530668731324231675134766185066013039449901715771525488188931280807666305026476507661878914237286318455563901038688886622651655116597302594999096774447307552049457050162599163514629588432151566927257281989998766939450317041101357961529822411761429772321393448159246288577265667489842403369343785337802

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code30 : code (30 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 30 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits30/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod30 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 30 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[30]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 30

private def fastDigits31 : ℕ := 2489853536499441805465405675030830265273029485521649731927208267570550815095591045504820379111908927242826648273947030844139410548127936056091018025434761936833051630848178037891129400455866604987001265989826619610428188423040340908520697157766497175103716972693565577174215216315726451136075007936975944558726819856494065615787872626153295928719021834430932

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code31 : code (31 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 31 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits31/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod31 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 31 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[31]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 31

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
