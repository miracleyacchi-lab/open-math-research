import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits8 : ℕ := 2461070331913438641936445346836432405556753819608030311215711715555619564110046996345107484253144691092359315703883252708968712152158996248432614401283622875891203582975893756238534586318446372095833616228019154234095129652981031098646868740632727910076442496996576715256464090940694464888054876576047682513223950693101263965960196760527956037643516272357265

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code8 : code (8 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 8 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits8/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod8 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 8 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[8]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 8

private def fastDigits9 : ℕ := 990185923271756022554944771828036438583768690077249309998989197962537435540129724583051834790425916106063423367029972033202570145529408221836962924563091702384027865561475449293470199268800388406725299228015311715829159061544592026578779019178378472017067138988870773224473010721041819306215339544493632961357133415928479230170551379249363069417462036276463

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code9 : code (9 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 9 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits9/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod9 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 9 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[9]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 9

private def fastDigits10 : ℕ := 1597537815185457566190408822753441577519317030394590072095322321104395886548427378689240249663079829902454347754558792102101066338380937343393051642674420051422686251517596843138668285778053552008141253910817636343104240397738292941603013907930906211636426782816469936814590025250298109112878338945058773808729300402488101641803627301726071409032373001728090

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code10 : code (10 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 10 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits10/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod10 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 10 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[10]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 10

private def fastDigits11 : ℕ := 863533854052413296006394864444291393641637444711870710023399899716716712683298218561463775481825231226167115420797097277696926642818618654987250828815415962436717587338739607344108448024379166382895215892441898040656619599469984354056890054617286490522992520139466318142207998648601190292647668656917512378893809654903532636468525876049170678359676040469148

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code11 : code (11 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 11 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits11/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod11 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 11 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[11]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 11

private def fastDigits12 : ℕ := 1551482406763720190871303962974157290118393897761084857650775045072840801571028297019824175839091778428018200266447721117219701584175937304777975232973708949927201667807204025277979785049588022901470264262519873876159029557793711419146753647828082893428166050894781782928629453491099344635332169959266959497828363013854777211812392685450294999057901598665945

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code12 : code (12 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 12 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits12/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod12 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 12 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[12]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 12

private def fastDigits13 : ℕ := 1286665121636558214948822249342070341686755813861894350772671043408362380178028436466291934335461076415796765068962193810639489606665976815721507711353553049668638866297936313880988565995792556570366646762847767103551971466768509799198396103991688002661609908516077937219497210093980646341256255498501308006827973551665639007275555652731089544298465419827122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code13 : code (13 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 13 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits13/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod13 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 13 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[13]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 13

private def fastDigits14 : ℕ := 1580267177687879312580478604092394204167483232502493605928315684620927545940130754335226742871638198917930483286053205801955952933046900682819176744320424696041689904449945902134649919531457733261485434652493694264985319549404562855690456510481584249210747750892795332138793928333269430852384843200191165718555148163495241183794413658263269065245473190989502

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code14 : code (14 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 14 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits14/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod14 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 14 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[14]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 14

private def fastDigits15 : ℕ := 103625812598991106454100561664026139435685031234590842311895521360897068300432068153133121973855372174420873038115284366062108398734195872967685994969726892423196361144652519844268354104795439449651908356473093124514214927988886996285212684676434653104480085657850082037903913843110846211263530604115467875737814670002083963756130213346528442148447158112755

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code15 : code (15 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 15 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits15/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod15 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 15 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[15]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 15

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
