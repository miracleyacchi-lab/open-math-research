import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits112 : ℕ := 1689294004085636076676185256993683806205713824586254347218480310370438754464281070273675560939756165730227392122842751102949854944182401120655957458778106878778769189326999812756274603082533690419660708187622041910822430001257687883049609882576254239517762418959576224305803425841277964238770427164050935288877343696415743962706578491434241768927482414033184712214925316148301873128610

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code112 : code (112 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 112 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits112/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod112 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 112 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[112]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 112

private def fastDigits113 : ℕ := 1250815789683057763004923141366698232970850425377508508656238528322202926383635673219470594370142983820752440936842449075472539736553761535624710810581278588184211523777894101238548151083706521506419061191731439724064418747678344450921990079336009433316675228793393896574962453634561055650807347114043638662661042777167640825624876917376646948125954571432426790038159012406720149369951

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code113 : code (113 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 113 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits113/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod113 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 113 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[113]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 113

private def fastDigits114 : ℕ := 372054820293379015920173354201206561708465525667375246448905450635605821063500442354484517766418629383005229137428263684383911530922586569085355055948302751054158834626930873474624377998074357676234437976803046850253457086593783517391672270053500296229419252671561022722924771938704471909131831249212971304192735487830203615167893580557592870482861642326550376574326629217092527247574

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code114 : code (114 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 114 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits114/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod114 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 114 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[114]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 114

private def fastDigits115 : ℕ := 2169856948513251561242505192557755250788211103467173406275498898537368117797503921850591660209582283327497684249409430973689527383471610139970846804965875874490954248983660133321296442340958371877455732889107055847030304061850799552824781092594980434371845691338337971587197922321049279186402940931751921968132390273648195824756467745717570188604731983184942247360445736600761355519711

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code115 : code (115 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 115 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits115/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod115 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 115 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[115]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 115

private def fastDigits116 : ℕ := 77302056849837219451130930445549238535992044985394643413995555704113173394282376089505377867812147772201420826209891678302741801505224652707648192090260123007895525089116561329267305621168251233308906466319145204584005613498877279264890825829491961908075120156537121454988282386787987822697416836260302772658540895866289568422190238620222483498932211497095142099336848226272707028040

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code116 : code (116 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 116 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits116/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod116 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 116 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[116]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 116

private def fastDigits117 : ℕ := 2185396544554501460137597802101216912162991162227005116388416365183981695278193805874077402176268494228439802008025501242814308308654691073328808506391376270935690150666950683823671638038563513491011825199888996406063616990787835980717886520467080185981495047578579632117271683621018977199565244034209376141351612969786121361316655004739389873140613348939808528754175036545904096755698

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code117 : code (117 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 117 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits117/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod117 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 117 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[117]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 117

private def fastDigits118 : ℕ := 1089609564107933322462683707131993440552818871201827935714733165677011787656225618003886995078931173656805334646795384870210164293341885474696728112255042638345311202831661976831466052705241210377119423761148518128055523494294252486437532329420380463223257607230648894045527347299765434843633593017665203417521081391090110919830645500663594898019775130756295981223968130360428128320288

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code118 : code (118 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 118 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits118/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod118 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 118 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[118]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 118

private def fastDigits119 : ℕ := 2840703184837520690130711218767068431000740469266637509688815234318398506379555320144637420784496105822626759288983311153089358293414197715517041719723753221111268574391831146054944125314624928748927653721346461372052525398170636843871367448813790140291394565729057951786305766276317237214177341928435231198793619771022090211805177075606170987586158094906197618724692614934923378961677

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code119 : code (119 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 119 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits119/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod119 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 119 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[119]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 119

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
