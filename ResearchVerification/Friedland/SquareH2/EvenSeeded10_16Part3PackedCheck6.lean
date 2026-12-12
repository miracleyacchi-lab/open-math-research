import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits48 : ℕ := 2448012554059478360392833707091929203720109051692695816324454931772402081353881995938188594391392861825975948184627515521446680233589388063534493118829935476544668005406802362561517018486082150378569176297350191131343177702428825791059613948182638534688376465019555394052663138541851595767241284774534328592950526818458056

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code48 : code (48 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 48 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits48/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod48 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 48 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[48]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 48

private def fastDigits49 : ℕ := 1168430277859211007591931723539348203929264816315930657373123343113451167820893362566584149562264866470377715994967720994790994219925535140120931875571177460154957968052321400217596435341385876039143765185644214468560201046060559754493114103685258790427098545704763288580944450988650222337995790348769478984479977568952124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code49 : code (49 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 49 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits49/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod49 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 49 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[49]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 49

private def fastDigits50 : ℕ := 1183940237822586102166363003212493210518461552756895194233928947987856197905776307794022601511406095249955636940196321712307552515433885380216700646160092583848926473394425480816216828752760175111683979144499704013615949729772848610925154593690295097750388338513708813232241781950148718790237769207607127387979526891186388

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code50 : code (50 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 50 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits50/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod50 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 50 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[50]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 50

private def fastDigits51 : ℕ := 1575403642715829948454722906722259751234708001500396651404168319795369125404031511089984773022081928700910677705297291136886494360591353307555259705822705992133411708333593041388900391437819045168407700063601300040989235243342359261430870117575374192102392687409947840061917272006007908616358087162452967062678522366174038061

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code51 : code (51 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 51 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits51/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod51 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 51 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[51]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 51

private def fastDigits52 : ℕ := 1113737880237395067775722064202856494589604855858554775089372105146956737616678193849420134532466816069946041267319090623098499162363505127116459610511206960839673697769617718886403987834867593040419697482009886598462558407546262182246477084423373406404560115471340795805456435381256186251916670984525736031225812426012691366

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code52 : code (52 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 52 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits52/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod52 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 52 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[52]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 52

private def fastDigits53 : ℕ := 589473765630145237508354837667358137310404193540345876724195615353525509585299556838039708011832098131317246949443710773149258557244729876293652546251368486491490277861450394371556535267761069392733579717069996985238506722726245105216746756373849763675012641363554857663719146015457583169572296897256585221944872461212756510

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code53 : code (53 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 53 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits53/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod53 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 53 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[53]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 53

private def fastDigits54 : ℕ := 1990122495956900766698461135715591169605025040994656060273755966689950338247520997104446346904611810496363601024311573204905326144902389643233955451689588907598952314414365631961923876882377962668834833650064005425870871139094354631867015186134220075056530699019495086068990864363252019827244562293879169907543652699177130399

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code54 : code (54 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 54 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits54/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod54 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 54 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[54]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 54

private def fastDigits55 : ℕ := 10434868288371088163536197281367009649459893755793014364116424169099217591181264585647736538918300265124091327358993741287755976854307590675690433128443177501992447499895278161141681908901302485195818354469478339028160200294815818554594082692574897905514934694893621433538643243349713831517054320249557794939872540269470883

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code55 : code (55 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 55 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits55/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod55 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 55 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[55]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 55

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
