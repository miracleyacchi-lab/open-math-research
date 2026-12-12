import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits48 : ℕ := 714331632594109970923357173798371440662713798825567592211005213731360437591541901076562151061871523614854309349016534828956553419001822812968729214520433679866127610656486498886347672102802848351985314817717507237648074313784161775495248572049150846864661578048126714804301395140772779436975402462622404902870686492135679503620058219766767698262095958994650140213533585788186172055

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code48 : code (48 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 48 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits48/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod48 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 48 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[48]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 48

private def fastDigits49 : ℕ := 2340902832729049266044978558432679930372805741713283653816761620438615729442417316203614962067564368985252729607014692554036726913239267684295402094793082676828831724004727592311692304292940861986969205579795699270421972014500373013931193615866960450107849363475472364194553383760935093026272834469784995888664177354353391530868370190267669372380936159044456426519007727813495372111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code49 : code (49 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 49 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits49/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod49 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 49 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[49]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 49

private def fastDigits50 : ℕ := 2328530522610185826112100391267081225163283641173668059187299979934753186331850406187953302270436297926708501622747633378891354580384868023492506710701431990320991795757645472794366117385542357844908546890256602162406301343807559994330816721965578835673480252670486819291493860753409996739804580126899679937546558856877088197035512043952117962612796451957498376763601696882718044327

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code50 : code (50 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 50 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits50/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod50 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 50 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[50]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 50

private def fastDigits51 : ℕ := 593730001189482093607413238218008222021518476676650669988804376310742758883300777502237643928266107275720702345950004400053542755617396228766685080168695563360970329707595832302338875485768944717973898360267962353416448439916408041893606207325669593418359734091312416532863138946323778343044562403861684921007411013730383498992848358743643560484689416971884902619023695845220788701

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code51 : code (51 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 51 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits51/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod51 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 51 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[51]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 51

private def fastDigits52 : ℕ := 2973523798543090568554181592858543118712823367273930299399447220110049178139663968838554680066415453149485798581327767828956246468794046653858799689473247041035704970614987685842102742692545062950176464961839565603779224643560100702170558349741320929895050144034213333291121582866270127734487306135330277578318686289724164197312298321518265698546276903576924462604810358631180300695017

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code52 : code (52 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 52 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits52/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod52 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 52 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[52]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 52

private def fastDigits53 : ℕ := 1684891465151008585534545487619542854056417965843759848827796747237972568363291402599471424724727829291000361232311119906441515195703783123854988051195228497291438516770940966122561310368307102070096895570658322326791326695946871237655279939600675977156543699514921407646003702791759545098327956767120053523830320932846596504190458182657520129561390729296539384941714887127007976949055

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code53 : code (53 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 53 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits53/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod53 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 53 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[53]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 53

private def fastDigits54 : ℕ := 1572567500341492726720460563944727106715102735035848417294907895299514215305037904140257280034206757956834653124313673964535424979932408337722735126333404138584299832694285597064817406488228079428427076622060577362112657485415788811619005710515311300147389249757444795311009211658864748895001030271036481674309117594069253584536571325978197756584097459865859762755100236700397739574408

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code54 : code (54 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 54 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits54/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod54 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 54 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[54]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 54

private def fastDigits55 : ℕ := 1681772001086806750861469162650641728158817321211746732915759110656381282378240352324642060907816661346186506690199763053841004986297306953416661135582977176827639541342880323842355665388504265078523720073307261980014363143898930031227075724498619605367361547288691799742574702207760594753854666298656478173344384492193039299331986123989075602014260237503058960202239581588661121665750

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code55 : code (55 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 55 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits55/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod55 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 55 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[55]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 55

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
