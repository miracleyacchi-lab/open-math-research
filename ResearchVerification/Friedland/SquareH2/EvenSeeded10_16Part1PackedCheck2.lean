import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits16 : ℕ := 2887079991485541583383633392205946043222108572941295946450313416965770341602049864882011320656074643072446859641388276620599999255973497077554336574598413428174882450149833273097903923607267916731936699528541713149823949573590304874873667137253849963341236906870443051758974160482912755205300565036078803706613953101135035351709492785665790430538587682505708

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code16 : code (16 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 16 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits16/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod16 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 16 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[16]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 16

private def fastDigits17 : ℕ := 1850840955581209883809923845210874523046960395127392033781684123369841327505766830906604606472818196580123519683216813024347741026379373636574097378469214859368022785327467831994075678194766595792749229398146245042448404367024079432711338180809469063753660603737755451082203924161930209675060719365827447317121498657411113966372060328354683216979831666279578

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code17 : code (17 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 17 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits17/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod17 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 17 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[17]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 17

private def fastDigits18 : ℕ := 725368279075537437541152889133111493571030893052679545983631159058018310351325754375724295541341402407535613956531219066540713535279848693284175336519283546646978180243699766791073244417858368573490586817203666252607469182004593195110261843788408432499724347314878817414418638059473811393129593017952860768871456285258815148939202165096627692733234113696765

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code18 : code (18 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 18 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits18/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod18 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 18 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[18]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 18

private def fastDigits19 : ℕ := 1433464829303522804602711925188709967787941304489670790104333960837119142717945647751204912181519321549913654213465870854684022454074819002652945023897807080437340739972534653049699654642033475742499967474545343386225541955976979898014037049548281181532652276060993763405840939323810564882859365371909146371460612163912675262582421764073608412898243843258447

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code19 : code (19 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 19 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits19/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod19 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 19 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[19]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 19

private def fastDigits20 : ℕ := 2233672170926727286795543376264400435996667976086934560045344608764527476431153385528126353927092783313848783582982516545568180828530663760010221650071127422372079791711742501966536539376939014502623091925346205418991378205513213751946706509954614844762129128591702529873669175700375944239684755106833749234064584771855080411848975986972703589262696397595174

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code20 : code (20 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 20 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits20/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod20 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 20 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[20]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 20

private def fastDigits21 : ℕ := 2630897969975949413465360907115352969752423669653417380207150497566072660961185362233144561948422168905897314737960742309963631008462197024596362284990987654131780017248207955465810377117047604501003981798197763546728291280392988770515113127165770820315874961159554278914436244152839940525492183057205715884718249835874512486709695329916220311631459490978098

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code21 : code (21 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 21 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits21/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod21 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 21 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[21]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 21

private def fastDigits22 : ℕ := 2604991328101855597894739855794345981604944598735016832133724259510382405352468485822092306900809058504077219498240825367828185151301884375534758064677292211749209789361525865126911742821721575462304598167420233170914494471971548240477152350021050798801616602526075659687736468414868000980307574335414543704282112733598902309327828581835410771200310485868840

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code22 : code (22 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 22 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits22/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod22 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 22 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[22]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 22

private def fastDigits23 : ℕ := 1318328471151210957066128043131264828738249624791327674653059349585580532620568766324933132642987009389821472685689689695186515172895251912964789887325218117813457254042684729573858525866900607205106688488703100509015257418804502604744188807130167175359671572215225294415335633539926597096333780051439562968600683872118927210359927758693384230937152631417336

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code23 : code (23 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 23 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits23/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod23 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 23 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[23]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 23

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
