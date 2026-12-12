import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits0 : ℕ := 278235150227120693560162264419038851831906247305226823261111178267598329185788275617528781215852087684024774695041534230482861934965323169707894979435410940959914199789938201147505072868174654751132833999850642044326416722442313722469026510303346266745583635904948006030260398600510571157200372132329987456979442210123544602754672706888112

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code0 : code (0 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 0 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits0/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod0 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 0 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[0]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 0

private def fastDigits1 : ℕ := 2154953027583421564182801365490672093386140506869978501807625591997857879915420455654979873062673520241226791927377657991819435235415966175943444171894225061925775905985774190455095035843250468561841365111938908064608409675676668591560134314360099231561166406193548805785867951126714114613083367131575851828847764889349756607602821380399170

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code1 : code (1 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 1 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits1/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod1 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 1 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[1]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 1

private def fastDigits2 : ℕ := 1985831298020824352591711839632462380946938335385337776313709505210284232620644239451522586970190069408101732662528184077760342827256128756810106489757368861938580447978977159468599074296812463417602794497905445488119908852555427660247570348127468348206692149518904121539910331814406071773038135853206720621250150867594210477089810744171147

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code2 : code (2 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 2 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits2/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod2 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 2 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[2]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 2

private def fastDigits3 : ℕ := 2632317086795597553040069648573703230670880983120239153655442406326386702534430250097478348884249119089774010189054755944081114698150381061085257510406578987739559491670539689041501966964108657161221469514324338843334417996028058323588203274685720846628283470357621441740724941559661204425788185410970367748013240724711895877074507069360152

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code3 : code (3 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 3 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits3/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod3 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 3 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[3]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 3

private def fastDigits4 : ℕ := 376436890958179744199474303448751833031470190509513894375159625630769551706466915648271560861489812241525412552864092733860649775280489999702457151661586819522267694139127041394262573932671251202933798767281723973943723178363340979141627009660660749135252664810847654080999503152876009785337135521506734341412639253935923522561931192741306

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code4 : code (4 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 4 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits4/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod4 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 4 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[4]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 4

private def fastDigits5 : ℕ := 559196732729483893185794543228294169724905433740004893594647748598585489355018052430069497590303911735431238073214173968555095301060260561312555983746735120519476732087499022683036958596892274461824881161221573009587142440802469678414270924702116575418683624305387803048003857959683398479569669406423083873887502639429632216570020390856456

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code5 : code (5 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 5 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits5/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod5 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 5 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[5]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 5

private def fastDigits6 : ℕ := 1186590113971880160045588957770229899188356552063921777078857969847556025754598276453867365009495880914767614114378705453959075664746770995400406824709707614468599043276575071423146061794674546926611793227460003241305892234465754809212222799097997334049777420728510446368451439900864710104579785001164859281885144538982046860852480660188104

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code6 : code (6 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 6 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits6/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod6 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 6 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[6]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 6

private def fastDigits7 : ℕ := 2081302606216363835246141983311447601345061403932403986539312094702231089420631696750673060622637912408167308253214784165412287888530332581243595194350195681841143478108754343357745066205832091868800177134351893572140013739641701261459734895418595239720775165405805872794673414986829035241302669423333369580508715116464071693243792233033667

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code7 : code (7 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 7 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits7/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod7 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 7 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[7]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 7

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
