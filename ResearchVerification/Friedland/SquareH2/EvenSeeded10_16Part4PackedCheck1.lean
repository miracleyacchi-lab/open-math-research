import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits8 : ℕ := 891700510336716232587952077139957493468758460909908649381684228951428809235466130390789763399594333449390811235051464535048408252282227422854794544745129735119676059783343094621754979476447711758321161894746383197566036368165602853296503985942781671236850341722537931186332901985101637460907338953934406

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code8 : code (8 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 8 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits8/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod8 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 8 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[8]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 8

private def fastDigits9 : ℕ := 859854450252105452349942316044588078044206565297008425502950833042986497599316646844152448104655490049666091185110282062204391340437212494205856129033925237273509267737744000554624702940029808664349038804215211365102868290963586930969635010317751407759349693617567543185596117132355864390318529832132162

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code9 : code (9 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 9 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits9/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod9 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 9 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[9]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 9

private def fastDigits10 : ℕ := 624680895769009152270646716576312770157070442760242054799273856067783546003904702880285765973685645457518969598349485034849300202094598318783761262132963404638682609853826316508040293598609361679325637208383417958475515105338951106531033616391536813911066733165718136378642992550965695154389195533242880

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code10 : code (10 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 10 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits10/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod10 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 10 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[10]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 10

private def fastDigits11 : ℕ := 1675610866759747476417978056625635183971480863212730330682766279708925662648617220494149851439375831524605828002950980085362114375372332748106975082681552801082974952850099475648616374037939330071417622501434126688198853578393237021640927132618856221403597266706045864510943673424567621376587518307374612

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code11 : code (11 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 11 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits11/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod11 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 11 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[11]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 11

private def fastDigits12 : ℕ := 1477183418304089686279793572518350571956357767165909902741710276869233961452203397197196404216625131712701936679832146077272566384713407864153501991965738509059172339283722276682324853913030877439346927278843194957754660856343018173748290169552735312915671078543306980603780354568123941990359039687404390

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code12 : code (12 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 12 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits12/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod12 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 12 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[12]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 12

private def fastDigits13 : ℕ := 161683310711336601767965615740981072434470361523115367878346374661360357468380266883397337553348165814386114731042018395124642799532567929455424791572508838635273315207448811483594010429170179828312218089307847720700868281931222375374102308025891894373841053383796190740242429827254314540908884529802067

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code13 : code (13 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 13 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits13/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod13 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 13 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[13]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 13

private def fastDigits14 : ℕ := 249872267834771681510559139971608656732152656054062446885984547768690126092704895074946267221588207927711446895878133447658873811097995894621696995109401753062802874180780919834237179803733219335251530743663255691618455881801324362803688901013041466156239248297288270399260747008999434872576116546302612

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code14 : code (14 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 14 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits14/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod14 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 14 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[14]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 14

private def fastDigits15 : ℕ := 722669169979539995213688758943904547115324587099015423996087477303010119023611298577662730190277332020833112262257357200410390016290904660300780469429135302827723578720709224028691124229860506268947570881310114970603563516492729624312281376708540967168020834511087065728080081943164727310208744224350299

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code15 : code (15 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 15 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits15/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod15 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 15 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[15]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 15

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
