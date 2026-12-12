import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits8 : ℕ := 1200227676915626198144200908127121591222671305738670409825052996167085908408111215262452187387390456233687517670241468932884371103849152525092055060600149641846552789095338189897366673271720870461146364353532782998901592917014541225908280045889628199104645913914382927641281228657880462374327370737907337499212464833157793795866054068088383

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code8 : code (8 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 8 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits8/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod8 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 8 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[8]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 8

private def fastDigits9 : ℕ := 141845612318328528459523261613094836619151665810140213307611876710632590559875616864306272671506579404949954101961516171947768904519928009976991352215474781285435044715973224296487156694709364743873309375079159326597306041361547170760192951859391067836451488864883535699698322284620080933064680500348479531838683235482085362478187421316344

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code9 : code (9 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 9 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits9/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod9 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 9 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[9]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 9

private def fastDigits10 : ℕ := 1140216605616319831873116401141679859451710007262391606924601965981310497485380215620738469923588863352716089489183535525325329280544990126363215270430019827053356164449608381696731925361030746568017595802512257813612579619268437144129265094168436771326345834579348321650330384172378483259656529421757213522586089596216754685375954628136283

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code10 : code (10 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 10 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits10/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod10 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 10 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[10]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 10

private def fastDigits11 : ℕ := 403714567580748917122931052014086646593316992319954502550300441131306248121282727017596799830519873906063800126326705787179048678627597680210574570795061227789480434507047565680293692494773821007063891179040692405665472349700502741387972759474582982240883248690224179880430763059753264636939860268350258005137851512512130928887382515983405

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code11 : code (11 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 11 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits11/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod11 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 11 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[11]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 11

private def fastDigits12 : ℕ := 2283158751286080448688064896548808072121209339754774195778356204228221949750896904345341073339058136964884990892298321325044601544444444797734686208352627562544896139236712042030393104649303719648051790554017317481873454929444240612430845202297584161685352851811806867919043647392845365985752942582460641748473634071455379882855557020471670

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code12 : code (12 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 12 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits12/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod12 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 12 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[12]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 12

private def fastDigits13 : ℕ := 2392272707818317114322953395067278049734872312178030049822537264909978014341252746376446039202260696403448900041242408855968638270604703537599453800607919966731368727576336593691901447532107549121994428505091930135571775011786346367619208761625130494267058464866958000064159765524219089229081742679611817614898208820884143155539206743114174

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code13 : code (13 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 13 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits13/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod13 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 13 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[13]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 13

private def fastDigits14 : ℕ := 1069294639430352179433326108502672692856544941498874295282978201054295432059382017482523917582200111288203356980477487684822724623700312710372786626043233462186987010610434043907564137239797212682574183054429358400521878031474762018134038682498245025458337211786808148991509930094608978701212799126759630551348813577631496791035906435383372

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code14 : code (14 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 14 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits14/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod14 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 14 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[14]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 14

private def fastDigits15 : ℕ := 1557568208307394476542372517376918174151239155348069627590564642828794871230148792156025935762197504412381689934569144319436556388379078892431926730119186264347420274530226649438681698344364582293309462906725619544073700807149874676670615258895104382178165717961759175677387516862646856772170366890304367681993297049653528752712017608817873

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code15 : code (15 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 15 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits15/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod15 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 15 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[15]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 15

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
