import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits64 : ℕ := 1298245107731284830391381329523890206625946150911524452289833699150326098457848360410708178387071158489601906936079644319386394504639396710211854121894723361339486140057853291927564690023847694272660301785839390097019553537408243031269009617802919496784073660294490548441883483468756687099408583888390447062073541249009082722904920594261313800623171934442664792

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code64 : code (64 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 64 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits64/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod64 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 64 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[64]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 64

private def fastDigits65 : ℕ := 1594489582287069421349161458095307346147257993295475917619255050622401472720788992031029480863535442738751087876280696754317051024005384608992293082506215430341240007101464918413611054800120252872293761359123389892671309299426424128539823290987243419991948436713795014493151042596756097128601281790022423687354423714441285039311627602696007734630763879404433296

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code65 : code (65 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 65 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits65/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod65 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 65 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[65]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 65

private def fastDigits66 : ℕ := 104558444912379580181275416735888684811640931936919307162459307165110740518066194303459602924992458106546612452817171556409781949395846701847184115892429561192031787194494091310836993502201258229454796915609268665898841330916889126101844129754015118343022518382010911493536568556904467686795717573066296722917862986839760182146230469557553050847338048622023357

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code66 : code (66 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 66 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits66/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod66 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 66 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[66]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 66

private def fastDigits67 : ℕ := 2913063711408909191106082632483247956626547140557416508106331536089635975145088097370730481916544803563600630108032644580132047805113293981403697607236463243949372425406397610237946117405792215162652279425634981515711012900090106921361529798792413150997581388441247195975775060207331000026716887985022716453737279315533210753894942332466039899636141642725415370

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code67 : code (67 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 67 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits67/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod67 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 67 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[67]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 67

private def fastDigits68 : ℕ := 1867498524181440216731559242524896012915891861783221850410234370781507559948641540376957932216970701515974059839472348412877093771485279136942351811142336876176468011000002164932134465542022807169449186708207627031395804627084064550145271398963182888210769531865940210578181156816546463145747730599904545482253954507349113752565059622505871356811865412859485979

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code68 : code (68 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 68 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits68/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod68 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 68 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[68]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 68

private def fastDigits69 : ℕ := 731896593587216144516824190156345368531919354551326070420148701274947487042474044330581587471588545383874527909870776160348198454637123220626653419599835843441999229868724380159273175005022627732987908657478303687824619157300201274240561503965885911773074928429119641899859783374436306117951105377569212496753102652106658246717996087349131713953631736269150439

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code69 : code (69 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 69 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits69/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod69 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 69 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[69]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 69

private def fastDigits70 : ℕ := 1446366012767252521293939989378899753220583700763236414985204252806747950411101410242468239922663514323575771386037844681311412070148821743810094522461214855388167263038607883530990816974051128920284070160102148529745450000647060792477922991232738736398039492857539268232898710440894673008696133503653094307433695953379737459371365519369929880913049490432094643

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code70 : code (70 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 70 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits70/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod70 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 70 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[70]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 70

private def fastDigits71 : ℕ := 2253775220465066352561873914725157419181472802205598942046142899513771506908239306238172154889373583103666007555072546016371865363936192722782739399166448887987029327238416668905845669011159884460340032064617099767028654666966174601848344261223645152725847936192935554368860722648688407006312756153182691684995406247111106345449145530804246185806922523585331247

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code71 : code (71 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 71 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits71/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod71 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 71 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[71]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 71

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
