import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits64 : ℕ := 163138460507738223070588436075877173235506377559634527685160887988438511054435234109696990109210000165106419717158232124969402597492480530973909836381836762616190607501583529575775064918427856034174473264533845495060385268283500076442658581787044615507094819167458594682855438451036834437094140590565215695

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code64 : code (64 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 64 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits64/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod64 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 64 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[64]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 64

private def fastDigits65 : ℕ := 252121118245284269694495326556773838600848868191704357940849426960607505785085588888858615238675469668774143686321972490394185278547212411887258460012243813704987050659073675409500889794878734438809515642304369706715125121616616280046778489689393305300296049202752193082752817623038809574824538365828145302

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code65 : code (65 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 65 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits65/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod65 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 65 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[65]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 65

private def fastDigits66 : ℕ := 729173192509355388010733490267493761432647689744171627655054943750618506818416788643820120564553965465500382407238642659204990146103489538019845888057740096127746730580943592511821556796121649324501278776753657054213238846282109818933998812667476314639573463582476596041253904487268385570599791016024019501

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code66 : code (66 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 66 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits66/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod66 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 66 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[66]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 66

private def fastDigits67 : ℕ := 266951000767331369865110505086724570268674826984927977053292163136584103067123539177548730218951110528782964973600574924625837694921525801492163520663417981503123806095385718441144962386837194224524467136012398909889338566334124350486685676443564273693793164067370602230615982886168324472093640571234932258

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code67 : code (67 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 67 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits67/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod67 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 67 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[67]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 67

private def fastDigits68 : ℕ := 1282849633232572225948815435613384561034078950468018365675228243936554685694340755815177978162185384497837787231209599356632601743738935907796779667389620089609437185535520124253909351525942809020403340497277380847219771719457698829113776994686361835746897970151289864838833088260937497087498185675881945041

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code68 : code (68 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 68 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits68/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod68 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 68 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[68]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 68

private def fastDigits69 : ℕ := 98872994720139933586927902872788860479165211323562293686896077084475708014688442426662372506790772162217336015568101929566149498071400970672520181222588642936845210160855750532115215336038610883320467018353181637441343594078733918123294505396769811047200953586068082400885813803003778831175788645829876067

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code69 : code (69 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 69 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits69/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod69 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 69 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[69]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 69

private def fastDigits70 : ℕ := 585809309580096324859822106404711400367615057984747871254748047191756681748542940507047373752063199644299895655945426719363825204120303679992867820590867802314605898815969518659656544847351061889751117115096290942014905824462811124287477491716993344161312539872339254421955578742167386366380299569369280116

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code70 : code (70 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 70 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits70/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod70 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 70 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[70]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 70

private def fastDigits71 : ℕ := 1129600147671347451120260186452765293208456417304220816906014603388759496599601531427400807187731687300876207092891688846200574854881418885466108190741228135200827444782029639177386127141900807718855409589431135724229989905589618335051467237698309550987887747373730291595784917639480220928585690388482557633

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code71 : code (71 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 71 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits71/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod71 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 71 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[71]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 71

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
