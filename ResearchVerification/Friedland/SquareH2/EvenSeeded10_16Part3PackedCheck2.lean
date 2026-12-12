import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits16 : ℕ := 1488970929051152781728823409513537918140498504572871595313667655199355094020553449938945065476159955989090582914806156817329128576397508599267552940768935642829467731844383437737390035773974171575704691570569996945953898952912632806040055307001699515863349520215397527480599059268195727490188221271727749080133521220154249

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code16 : code (16 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 16 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits16/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod16 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 16 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[16]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 16

private def fastDigits17 : ℕ := 2013730498650866085515755034699184289828683957955560382390601140320456806487163976598306324976919318870007478090537444411148577353626384305439914207263575856402016935462985299228638078794652731615532096392446339168473260564354237479090585405199645183191909208553927288415335966420535380444126996837451859461812202692625330

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code17 : code (17 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 17 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits17/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod17 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 17 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[17]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 17

private def fastDigits18 : ℕ := 1876725465937153781928422910506207831858996021339688895677624590119703228861981549622941519551355357742990367545273222190296367849894475630022534639104762639725688509652681396434953820630622259571262894833724040784606040224904412661464780512572952186836893986368730393031771247117717740971272578975842476226406617834658400

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code18 : code (18 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 18 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits18/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod18 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 18 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[18]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 18

private def fastDigits19 : ℕ := 723805356250620423118354586104809737721383127237516985079127110965026848217263948333769955668230505677066257072347609876812120971127871401973009530791909350659607386947500392086280127286287739545938922547741479708117774471089896756945054158428499766321743287338752759135286134951054715978008388140096275623017179504114709

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code19 : code (19 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 19 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits19/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod19 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 19 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[19]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 19

private def fastDigits20 : ℕ := 444625025712368693606976917467407632549425979339796290031514379021308119084072761197479025769370032477956682412229148335381667618972374071973532665337144003354105743782620700760254329479941837793470088590431670319655765500915482124331350980648027857114346352317117720335146828400991028116172903717795656816730545478438636

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code20 : code (20 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 20 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits20/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod20 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 20 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[20]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 20

private def fastDigits21 : ℕ := 211971936933351766515320946203916338668825592188283809773463643132206575994870288064108102930646281354735096741882576874239150532937360435735017229189126895661314057350569358489484915365968616282714378042401257621634214776591810159404417880565222948275878449996882426164320187322636750218727224066215234640994220105756493

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code21 : code (21 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 21 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits21/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod21 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 21 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[21]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 21

private def fastDigits22 : ℕ := 152517519091660359934661956992929559925953191910907870337581108082433038650938376628457422379198662184966822649768751315957839760555546223576360426382731193984760747547837935584439462596226941593978703246290573293985616302252344160117776347073143461369625249540270308644236641335303285661545991702249466871386176372546154

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code22 : code (22 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 22 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits22/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod22 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 22 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[22]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 22

private def fastDigits23 : ℕ := 961627415195594763127416817904268098026632319659763088935988670701860055177558795010873248847985464857629736434700148729404939292656393706061685264532202460223093586603793305524457155444704647509107667169034266373715936440026747030584891686566742480682623606106836421249266191315568443516761922489130794061643077466194841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code23 : code (23 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 23 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits23/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod23 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 23 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[23]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 23

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
