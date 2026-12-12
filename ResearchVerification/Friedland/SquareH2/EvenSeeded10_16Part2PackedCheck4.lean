import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits32 : ℕ := 1513924033959143282247579284840835095302317017306494446170445841364712912358956740903983058009718002058111868773750609961669039729640191747809271584642498789193211655541900503761702245701374344112763906631606576587195189991318863775814304672231883928888196398555365274992532015038860182618058296006825115674264567591326188376013063002204526

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code32 : code (32 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 32 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits32/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod32 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 32 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[32]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 32

private def fastDigits33 : ℕ := 2092213868171417733392033073710141779979582101074507716754989373632581640402749353765085772553467263683721115122456865127698951728203171118694508345612788350147404074404502381258653474107940499690548418305037522194400978108020827862485121144705401726442274686045536683765065805258870692886526326726740247737804353695597316199607863891386128

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code33 : code (33 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 33 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits33/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod33 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 33 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[33]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 33

private def fastDigits34 : ℕ := 951999791855045222493554420234882702998696853017300311996028380162179529280140648454171268301506267390080922534907369265970939313574822105825324548794233625699095251044783741835099053761903729105476758596475303017418098925056141936838193719022883128661920781891790038802200419655292750151333827333272034973233046360385841770062592124517657

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code34 : code (34 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 34 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits34/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod34 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 34 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[34]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 34

private def fastDigits35 : ℕ := 1322979801922505221192753702439499799689599797970314604097996934904902045154483837665073683832590706755646246207652505547924082090419088976027879980519830940231439587728454591901939944731174706180573926658702470930792453919001965556510961559873082633352375637810790784527545621741426466070973885267538750038997729572996860422066839794852436

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code35 : code (35 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 35 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits35/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod35 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 35 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[35]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 35

private def fastDigits36 : ℕ := 2389544684010586174538593413637454275521942743083286716962309342654655760062281796560513043006582901363770044451462790228598091228927731105585207503974360943251321015859856097519822645557295011317484035750750733777900318076954492473978490206341858576179156310489258121142672090565545821182557342751719479987173391364332571707983490352802306

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code36 : code (36 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 36 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits36/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod36 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 36 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[36]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 36

private def fastDigits37 : ℕ := 842888911209752175593651208716787482075272739094005929740684347602110154471636608622472387477127085609041240739214197932992999527227590369417969965124456452519294588598796805519963342461143636240554920991058144127375923387933192084421855490689366684696870273267678843641043778880106968444101676332510993867862562666834553470493306401908267

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code37 : code (37 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 37 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits37/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod37 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 37 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[37]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 37

private def fastDigits38 : ℕ := 1527563708224575591553800190543021015496956116304440976838938135741231297854129880598309194025306204842499049054644889246278465627167196090892636307662412385379575693397791196099666566314382546171845734773640567980088223896165427134351049779010084040599664985486801327789234208729283501502689975513980157819243717190131741874081126508297695

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code38 : code (38 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 38 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits38/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod38 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 38 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[38]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 38

private def fastDigits39 : ℕ := 2064936716699615564029863550340177488971923245324707174058472170302464669744946228094891006564135489739382192075495283099843838387987167861284397342181425186677117649087537639541976743782905980821369625161607355572154494829852241692469307521242912496211427421924035233021521533044178966362467744069866840681103916152280429067159898286265608

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code39 : code (39 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 39 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits39/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod39 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 39 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[39]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 39

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
