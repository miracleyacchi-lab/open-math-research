import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits32 : ℕ := 1217543934421825194444540418265095804046505594327296178607528338575494618711815836720120475376625821858904797306868795829404628823413638400006519109151939851607805456277917306421463120107133221272636578430787651639934843568009955702143264324516709834573531347975689752871787127019443656923190727120178226102052719990800446

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code32 : code (32 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 32 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits32/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod32 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 32 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[32]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 32

private def fastDigits33 : ℕ := 2362708034517516911658307766252486482653016878057419197420160637539261177912931261688138832056551369328207564593903790050896741131405426258287448989824445050181831100285380050842976749330762511490537985205466964170310431930676560414418714901484125859108297205949346208413913633477250938990358417952073577957091391078674651

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code33 : code (33 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 33 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits33/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod33 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 33 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[33]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 33

private def fastDigits34 : ℕ := 718635431379989865430651939005746805659486122909587838137533731604585481806603509825696332103120097047563957278562467380123434562028024349792748664742837471447222615024900161454567530346990801279679125474399169791512720272241068375703910235986021901575948593070627457930849674091262561713686669197003758267924260523584696

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code34 : code (34 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 34 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits34/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod34 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 34 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[34]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 34

private def fastDigits35 : ℕ := 36190560827903953623218926973953471660922987277579031107059392783751998910505999584840652985787791822183599935627373755502409596314253435052276914868148001224306102763265746639967801393186445298288135159145869512415930894717706614612316534551558433719158328510857001499294584982440330097349339792946532448529036743344998

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code35 : code (35 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 35 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits35/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod35 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 35 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[35]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 35

private def fastDigits36 : ℕ := 338637714059761934266969664132475782702291819863564391715416383516201697643293759825404445083549537796796201139862754539302461128203445663865980224105784145619394895740050394472496381237365435509817034617290583109881094425595653953176649809600921282144738201184327422895132083292765892432560280842804613279710230580991919

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code36 : code (36 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 36 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits36/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod36 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 36 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[36]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 36

private def fastDigits37 : ℕ := 845301419253143708067230691440045635097433895624960229122066521606733019231565898501054230096828007688191770528698276280306659793812575584436124700982078405492991500427841115565203099274255323267237056505990824353044864326836111903581102410020156658817319764413081678675582462972673595720832346555124405334762962382024612

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code37 : code (37 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 37 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits37/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod37 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 37 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[37]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 37

private def fastDigits38 : ℕ := 687615006171298666233436513882626271042021647568655528428450077467738102430747209295788836324057867194350033895026113483339997825405028734410860822708314608118200688763411555264794572137480559379227209491121725968183228815228760600648491604833412400527496434489398380478781192145206621919158510950201375497803130510120745

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code38 : code (38 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 38 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits38/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod38 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 38 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[38]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 38

private def fastDigits39 : ℕ := 1331285018711576443524523379395041283202696977009399038490217115868979235485493944353694636273179681679558237839724910857581783672222512726267926589609227552228374332954618885604995723350669942595717336936309051892370652231488950154630115718787214317593594348229677023339836523890607103624152129753627944871455606868880654

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code39 : code (39 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 39 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits39/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod39 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 39 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[39]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 39

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
