import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits72 : ℕ := 2654576051705731545061339320741928914976992150984512513727978136733938675299679961586751762386903949005747208686639557765174246342030460349412755690359468524897479016518057667018377227716076000090930276000317736900311201406508867383203266474511226755008192721252751400510140103180148280977136522842540471470504019786756076115490735931937266710786345041044329601

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code72 : code (72 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 72 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits72/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod72 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 72 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[72]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 72

private def fastDigits73 : ℕ := 2628436250054771507259316972038172901069717949777223940530604238786188865943665993954111792041785124139556022464415148003205232031504262911718113513660585099543352734212962874222665487799653823088585000028697399968225426248974590853735847943092846518574019720880181978520647412631544695172346948411037038769264596517587170233590453774159131460188010365299460554

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code73 : code (73 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 73 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits73/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod73 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 73 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[73]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 73

private def fastDigits74 : ℕ := 1330193427391569272024846568597509752971431320987853521765930635153154138396469020367714903952586085557085530724144889253627932054461595250392890481400038797295627180779922641095448303274586486456933289300748141345032326376421060150464594089378630029220755579147131458349849149950273692332616681572376152356584105392462935812165117337128150221137756895201847877

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code74 : code (74 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 74 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits74/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod74 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 74 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[74]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 74

private def fastDigits75 : ℕ := 1190783386592060519426773343714007012194176408481241250729442505321001485785204891727650148398832874153069077064350934262292546515709920890585433262629506987257879183136624479984474620662628031961166134863393698751482314700451655106374592841425116263434160787670291644704644401283677049756026456795274208911238604784842590922412775897467641888424641071696044949

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code75 : code (75 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 75 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits75/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod75 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 75 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[75]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 75

private def fastDigits76 : ℕ := 2552924762785187777906184809198848550044290678569876006198534469176815415760440277560614553314288213776006242226127857038970331379590574699399300903679603604191396835503053096369991798678363434072883891196006241359558609508958081163223341738659908846964332426996907604302663589790538673562168541865991643787265590794169260956257247507295533521199165915732436978

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code76 : code (76 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 76 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits76/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod76 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 76 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[76]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 76

private def fastDigits77 : ℕ := 699950735863854349233883625668478636180337932529913391421456136462147301050557984287098562040912066704003823081668672597000805617968067561042255070748023464509968010377145229833443775945739575373295455617487356792709545051620560128231547392012991141542168058984346400328070832641298072691837533919342417583805176031209070655820964218693810973924186385327559514

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code77 : code (77 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 77 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits77/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod77 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 77 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[77]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 77

private def fastDigits78 : ℕ := 1016524579850060637629027946005060337155392500650431323778744144980999323547779708972993391516984804961352012881666227294343222310337353215888676865353384248523633589850611396099104124227035794141912437277056311401138613120754645710044053404552357571159241597134004859105508688127001192072713353830476682155626845093685844584399514401705636527851789886595884809

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code78 : code (78 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 78 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits78/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod78 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 78 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[78]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 78

private def fastDigits79 : ℕ := 760939414712818510794779900225685259507948464017574559522938102240767736223617316133624803778463776031965113212781504370811683538554659104907385522057042067993378122660642523239180405540263104044123504096035552192117005547548441460266663244786712088581929304026318151016002388290672370714009276852516654082536027225142170188645360419043855557509280697431656559

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code79 : code (79 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 79 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits79/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod79 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 79 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[79]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 79

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
