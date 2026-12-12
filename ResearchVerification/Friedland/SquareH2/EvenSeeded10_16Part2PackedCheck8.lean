import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits64 : ℕ := 2413803162188680982551538757006328184240174559858331950424344961856103074278610769695594169250115197006000201819193413909623084526214508541944290079875561501455395023472140837850653595608158097119688853082582012400532392278156389666921535297722896998834607516569916288809472769188016760364383417479711844946299275873441084969848113832952412072

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code64 : code (64 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 64 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits64/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod64 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 64 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[64]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 64

private def fastDigits65 : ℕ := 1078918291185224406677165163572336231177265425540238026986588346381786424338667268642938486198292591677032414914350432415053617554714807458588861602478404797261729699142802010953120297554371549684536938189816581626154774767191354180351812799820336834934302210609967772869732352479722772593513075985238568245923902025947918214512178071665980761

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code65 : code (65 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 65 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits65/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod65 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 65 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[65]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 65

private def fastDigits66 : ℕ := 1571586322182160560197894363895725535131832482907777751428664600470643184174725263405920698378371157161802889105349337844327588605192008320747309224104410653084286351927336807610470745034770276054277931600493670369840816132290912724968367760432243783993715792621449551397376598165037593243045529681062729766429360746794045864130236493318030171

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code66 : code (66 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 66 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits66/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod66 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 66 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[66]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 66

private def fastDigits67 : ℕ := 225692550189145904872002215138717950758018199280612228977112696813690287528269103506128012714015638408257821669711854911506823317200980530586618438727312879548363751182843292339202114800061590962944519495893378558295608183391961729610316065347849669377622412672874916789502042568913739027190697242080221548357253354440481673434632017565634952

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code67 : code (67 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 67 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits67/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod67 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 67 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[67]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 67

private def fastDigits68 : ℕ := 2256917294173450208335536055089995628028208327834532830903967557520516214991220243842926448962655994627910099853181614547489478197697854490042989496482685802103852925421403851960896955655089454508004819182630134946780495270001576135216735470806620757215817025404817273894846194464384608743763790052745696598398081552447689633295096269332366217

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code68 : code (68 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 68 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits68/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod68 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 68 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[68]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 68

private def fastDigits69 : ℕ := 2119301726511741021747874163986545106196320423134250215896289077510923058466459150080616880565081529717374569483235678961015904148173080995832195672321276593017284864311522867232089280003616654565363761595840333708392500156608860324408702990101580443230022483260043379793273348597710351676921576627709486488664427936506050629888210840997294097

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code69 : code (69 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 69 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits69/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod69 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 69 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[69]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 69

private def fastDigits70 : ℕ := 726618968894941798614276657437995803431112030019566081426373448549421461882669343755030655839566382653362338869912543347884508128732024244796960477635892275010257495496001052744749584253207310103241637297527343668941681912799006134624828980483070952326483596681838831925100827165297612509344586670697281704381937184686801815365838893796524469

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code70 : code (70 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 70 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits70/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod70 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 70 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[70]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 70

private def fastDigits71 : ℕ := 1161486704496633374849163195930132369810918560613701743160857735110343669408568732976404125858207755302436044876801415653394126063971974016920471197638567222048997849325645606120871674792743240074403869753004059685745523886076720030510377202090578306101389847963952572195870300276670874941733765788919163940941394077558555581158148177777372396

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code71 : code (71 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 71 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits71/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod71 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 71 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[71]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 71

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
