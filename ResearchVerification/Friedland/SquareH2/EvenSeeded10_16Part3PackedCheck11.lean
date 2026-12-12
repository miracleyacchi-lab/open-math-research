import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits88 : ℕ := 852909132026421638250313323130370746616543893141550005950253590384817015682344521890274344182936707993257190958797157435021176452830223085956367667020280443288282222538416669672361522078865170095627428595472468134826305857985988253306562642507133203725762473224946153630437456210491476205750118037471021086531823644313250785

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code88 : code (88 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 88 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits88/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod88 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 88 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[88]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 88

private def fastDigits89 : ℕ := 693803541226840004576511308927071802362158679352947810007328412416508766083532989008537582210435803065090491874610070060633146648556588362604261968526333375239327026729468354866947331373637943216739159605924599611007543139611902758648066619399473203218203322810024151635595907504739164788150364205037446328449102942787486568

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code89 : code (89 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 89 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits89/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod89 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 89 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[89]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 89

private def fastDigits90 : ℕ := 1343266583879980339341072964570755847988198220145584471784963087225462639104833258702695588425687938399984130392491654641599167322801661192402587797965161465993077314553762384225588876334379037268493916102584565762132129446246265386209206225892650032282371857457858595915801166881489659693375402713695896872677087495470486224

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code90 : code (90 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 90 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits90/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod90 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 90 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[90]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 90

private def fastDigits91 : ℕ := 41733890636896093142648362410623873140468850121898615883120833440156271610865216231898580879228244497847684736433779397453655088644787637979752095096092071728557286644111953505419381963792445504870278087901831701304721918928675224480556338412989033906091017254288726827761793400097863554060920617700281268471480295853317276

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code91 : code (91 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 91 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits91/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod91 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 91 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[91]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 91

private def fastDigits92 : ℕ := 808569504519677432092504332098855049630957009252482610955802579975428639765528794811554643312015815270842547460163285383462253676859848045447155618639689633273579667799012214723097842130862643090500736651562742847390826485374671090047219956766414062595702031071092782106758740185514485630617929058219275382861991674277919732

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code92 : code (92 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 92 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits92/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod92 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 92 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[92]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 92

private def fastDigits93 : ℕ := 23476457238656754578435176178035433438611606373808088617648277512106327303751994963972530507204999632387367394657768995742073474804442620997582465488166260064750495629257436680041612588238570600902057932174553729562850172639627596533913709800383392726723968689295556111436241648180455130676217249007022776411661968970713423

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code93 : code (93 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 93 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits93/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod93 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 93 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[93]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 93

private def fastDigits94 : ℕ := 362553893707430169303250967997098096786191055426450658752293879044506500974612942662860195855088416009589056078378035420186341243762772079437456127587554056209818410123721863068981730534124482480830669513356401473735396265985540201422485066044849259667052472608839401758446380350001943298765898132959835801512416611663553241

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code94 : code (94 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 94 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits94/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod94 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 94 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[94]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 94

private def fastDigits95 : ℕ := 855518691343075993911633511606798090196503881369133812910339405782200150773474387953195045695098927739973976045878173330262366782769572587645060995580384127448670959219913408639192538139956030007619743535249090309296913494307617504637067730161585339523289861410284850151497673897085882837638735206999568647477969985015328916

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code95 : code (95 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 95 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits95/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod95 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 95 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[95]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 95

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
