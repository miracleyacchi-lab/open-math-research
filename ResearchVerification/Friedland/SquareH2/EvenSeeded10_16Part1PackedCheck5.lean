import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits40 : ℕ := 1062147000968566534780071197468956824678531517866076483533597104777128961658276432184964194543567200974963142228017544564841278581704447497096579053359033934289999151920455743621616659087062391925183838095504684939904518651859029079475387169864699209882819087885670302577426682428783367512011223703278208291447797742925623572772390983807526639501027216673675

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code40 : code (40 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 40 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits40/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod40 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 40 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[40]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 40

private def fastDigits41 : ℕ := 446159099026375778835013071818268542315829119408726934364206398334639285211076291848884524850712165280654712923269699723053643309021274868700196343855164964760101613587867998738999418467478786376170270089272565395982604846749191206519327657607449671317088559533146842391802172919682876702013509370067053856546271531671636063757286004073592422175079499557806

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code41 : code (41 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 41 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits41/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod41 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 41 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[41]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 41

private def fastDigits42 : ℕ := 2040816596813301915121877821013301927196947677012245410771933877364765856640714840462955962195655823564260937342251795284293436245646011715227560916304973003224486972808485923833176011332253277124015966926319674206310609008544644048453349443655880285206094702057415967371329169443053738275559378682830328067817092660591506188852736869835077259122047325914322

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code42 : code (42 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 42 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits42/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod42 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 42 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[42]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 42

private def fastDigits43 : ℕ := 794452398232968809011340205476733984838978265703726869238374463911245341860272315691623331642921082963576596629866503837165778702486675895465760512714916886993844165333679074548369779585846771337419082062875448596218406065777730447651225614457230144148021125451405031223948832413032246309743714477293424455322823290821577751089184200328127612807277783667147

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code43 : code (43 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 43 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits43/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod43 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 43 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[43]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 43

private def fastDigits44 : ℕ := 2774821355250528005291998687219278362879484357020100218049683456758313277865119704180196887508312542954896180342995728425183144328074113826871773758148522257135194103762550561006765917544727526998367706085432238468003642141570305855195735332863701166476665519572047644814419074146866782190697415635889539909444428123780592564185474885411090190871855602306567

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code44 : code (44 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 44 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits44/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod44 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 44 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[44]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 44

private def fastDigits45 : ℕ := 705218972508214276906904955798613066088266599740440625019179248041856988937195284898191497684839849813427513224723165696803286279005774136233941426263828482009587128458545229389797577775298684680454488759417692570806400897922327195134434048701966151739219181833463056814223182332034301752912272219267073058084742860631143261687501776674424687531180045976473

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code45 : code (45 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 45 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits45/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod45 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 45 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[45]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 45

private def fastDigits46 : ℕ := 2282605841280120607812204905341313895345621285545590681714282023734283329598448981214947940300078135603640531020919362687395303109853406075907789182731251052940476489883340649689227938029972627292329338666961050692547022188971323626297839864274824803965065353688962673027665272398132231198261916961741692773828833534583393033367277615336080067912611812277509

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code46 : code (46 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 46 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits46/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod46 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 46 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[46]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 46

private def fastDigits47 : ℕ := 2204888771255433010151253162128988889764186355936053303435348022662548203379579001754156227807867767319706000429812811750319030591078263277341345429633778882162594739136896441535493054588999743083952365783670574724282192484984702228146394395561757577679952140201376116019959568806100261000995188951704855099922036262266504144930634092467998742679834723259784

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code47 : code (47 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 47 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits47/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod47 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 47 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[47]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 47

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
