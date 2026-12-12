import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits104 : ℕ := 2045040829364153606440583556445149328910672658969171096395145139425140678544579661989839586899043887595551687113888553345022451547789804422440888535021959345922078953696450665590724188428894107330074695831483546200034929953919312890990834556257027746687215083991074278211063681003726698278190511607890409115780887540140085368391070029648923213928284705594145129196349282720409837717130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code104 : code (104 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 104 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits104/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod104 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 104 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[104]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 104

private def fastDigits105 : ℕ := 2238593918862229541596800642053944692314634730205803788911014160273570650687241662927518117142569097376689627590193826935162273666160704285401302283865629191560203188154050123189856912210507903800453710957570105061436775501020746619958232459372279342316392878245757016551676371516321110752710791004885365710285242994382546468715201945983901300987449115865618116001593442905750436339364

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code105 : code (105 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 105 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits105/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod105 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 105 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[105]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 105

private def fastDigits106 : ℕ := 1106331319122695502654415246893533939360124073258483436295779984982187584865683212699399493639097494252491347579024776924480551893646233578637113475516950910456104702721252904064141798005698799683191099781051134657285506640702936009901302146729391765852968241343822298429572357343338557988496321298145696250376177153951237399777095556789257883002282808404597062382178616766351958145628

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code106 : code (106 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 106 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits106/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod106 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 106 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[106]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 106

private def fastDigits107 : ℕ := 492591618874303557314519549941371658779752693603999960866070317535607717175572123949619374480068381663922355939834271937133482918651723142485008216238907621125521601790591114504843805853949899626126730536162383568112093261382291934657532129215762614447110139106371691179528267346813442266581890082371323079088771901719440737320369907375667859614029210944688914638007363587285208240701

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code107 : code (107 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 107 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits107/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod107 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 107 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[107]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 107

private def fastDigits108 : ℕ := 1274406041140436961804303100614613384949026163061898292778133775406013249032253999827676039035401628778636240085259058956220339619239407649888322562773804587908722269899163372447436417452397215776214132411329887996022170471676198550519086571058735605179977125991838927793975881695088177276662759280250276031624651349057209596427952924220659457177977855712081531148909842622842663707226

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code108 : code (108 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 108 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits108/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod108 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 108 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[108]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 108

private def fastDigits109 : ℕ := 438062788394005462610195327885748823252944854471516725439242061650928405158608532000840861310853857041042131297448618573758775922562594594913914327211886204515660827154459568356390679930869021600837769230414000449256634745098758978843174405733770684802503505354381302436534183921067002367361753856883042069185193451134182929532880089784145226719500284605821681198817507917018799370736

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code109 : code (109 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 109 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits109/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod109 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 109 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[109]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 109

private def fastDigits110 : ℕ := 620971746190282538491686418362612577089705041053035378077132167964726528972407988717877993008907413117278299936180280518322223872817490786170356585012652108876916998304084088360105948150535175051495440263424518395714093258111532662861906966608295536852817044620541139336988163967467029490992420125532557273044242466129457619531133756089954152094754583678242884619418446645605069686269

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code110 : code (110 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 110 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits110/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod110 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 110 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[110]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 110

private def fastDigits111 : ℕ := 2974637096998208680186885864095060254439966368050932613719713070398798161026968255094263320343612447371948716570658776475707845679358905290812832761987632258990094049077585759469294849831433908890919658062912676403611628612895260177455585745876976549764161589062714447783541482565996402677136810686356967260653638039844836773981371126534314486820647217128734834965087792731362546740449

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code111 : code (111 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 111 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits111/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod111 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 111 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[111]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 111

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
