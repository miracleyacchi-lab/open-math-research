import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits120 : ℕ := 1523908407337620108192169497121367772623337123203813902273956533743709991958734267624765313894619520636722262513891505727269142932714356658129637536528053175279840871905596314768673526313063610705777987778979196019548467292179830719216142316734329473355547568858689519713814974887910178898977334461674780326734237496283290655924426366502028130360342706021794299804267670431294551065943

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code120 : code (120 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 120 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits120/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod120 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 120 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[120]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 120

private def fastDigits121 : ℕ := 1321445908803176313336187697373441745417759997062289645651562061416886063291962798261444290310121468879635316680441710991661761110014221641728774528236403844068571468172559142102804046807747356924950754772932937853777900383401959628142090096698811416821461150031866409399790177338662315748954281659837766169055422019957413869257652962984642748371980823349601091300086639722820112108944

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code121 : code (121 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 121 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits121/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod121 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 121 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[121]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 121

private def fastDigits122 : ℕ := 1601354497160554528888515366942621068764767012716866333091845413181981696041817760584178151822607306538555823156078668686398874679904098136887593903844597964887681881653252392957732380495253118884272590905424025112648856862483459019913531426164393558303087551455826757904712330425838086918922132145580384070679893039304472592542757320286437314227272882964754480230636799505957926978733

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code122 : code (122 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 122 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits122/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod122 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 122 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[122]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 122

private def fastDigits123 : ℕ := 1508748308698032265299049532537755138764033583257823663477655392562545682732617809769418430331645144793534294988927701966318358105967745339196677328294758577588954792630406279495557437646563684924223181458486272083029113136333439394125287612112565677948453231118627286278673684563014074131401930223135488425432457240912464393867647797496492103002059279331444784952531135873335337877470

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code123 : code (123 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 123 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits123/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod123 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 123 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[123]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 123

private def fastDigits124 : ℕ := 2589495292709791108995598360853933215234312413350440166556412324939997118088744816208831899154289837855219664410577646045282196965139682656942346468281752129792792826197761283068994853550493167836606708561236891671091183549161289752614829856877898849638088263188434008548777494296549170247384145139621727338932965872577484900339449510642916534004477229995535077504557359539957214964434

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code124 : code (124 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 124 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits124/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod124 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 124 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[124]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 124

private def fastDigits125 : ℕ := 793219746935127846105397916904972695015948125683262674495392902157664945320974246694336411266643636281712312076087356991760818649105351768296162970454186149454669068871167004778375261670760774124229488892379686281911056055924461057374794374690881067560178861361919795146248123697597534774611422011928353096929873057617901603784223205097508891059563284986657952935960492054286312628429

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code125 : code (125 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 125 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits125/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod125 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 125 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[125]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 125

private def fastDigits126 : ℕ := 355161371445709260076012408051975777682936545443331275728868205395413706382695619580438667771639976049862438021648321490944733659763186712461501901695491848654843401701808533534847773896260439027203709290314011080288584046675404920062791156913778831666581944626267529775942670715081332806827181611547089707482104653143600432253804089730805578141635910062426036802510550894275309731801

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code126 : code (126 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 126 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits126/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod126 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 126 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[126]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 126

private def fastDigits127 : ℕ := 546964218520019324073985635833898386938280882696052453344272054993434738456635053612149328067192329517229274371095864178609804720063817857858725947900244805753421409981880396612399051003300817786398614398506598064637782628229024889470605212151008094394726823296639975262201298824380601927908874556408115871044871704849386838178587878185120899701172601992877607518026664536009701460064

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code127 : code (127 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 127 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits127/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod127 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 127 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[127]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 127

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
