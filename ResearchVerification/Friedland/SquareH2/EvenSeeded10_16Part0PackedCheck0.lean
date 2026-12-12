import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits0 : ℕ := 2947000791420307798371351032087350909066471520758639696218698249844581416506770964763169933563622721670481800207137433599867762141923518201676892587568996696424787419681804685809507112664945627484561041043449204919205058143846654730923636952790078555726184935897493325151426162003232453179014374105094226564498962285227790292690462796919347277116889216735218297078649775172342326486

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code0 : code (0 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 0 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits0/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod0 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 0 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[0]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 0

private def fastDigits1 : ℕ := 1669862700843417825109917993848420537506402145788320646800182841490375306058491875520319837303830013325225509128471761201781259727077720552188732820831728606499711172114504734271502871238171265733605935250247648666617140634954035179082961604338935349810835796530059354607993144706724373217781975055498275068983696943929688716221353338937660073584457701914804788638050683281959404849

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code1 : code (1 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 1 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits1/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod1 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 1 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[1]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 1

private def fastDigits2 : ℕ := 1558540634629824307950612861558777814903488240348793824354443102769172410999939472920674487732000628722561517919724146494439763290247012078427603151965448872315318920524349191035556918252077101004554500670019058548412269278959135847671769268297758113024816743576214143528079704214877176888020236289908351553858998380078000603791008178994711080204151313840057841568638442723090892113

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code2 : code (2 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 2 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits2/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod2 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 2 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[2]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 2

private def fastDigits3 : ℕ := 1666771061533009663888483649648425186057984317516664728532339855124476258540531732029572286849273785298223055370080620163953103427021774703555114849964789379483514059455986883788133218574459555411848812577668262469204836753519092615400688783979511717255263822979280354578098606339121590262297477346557788147880080971969451312708362322006356571980867161275806494026846545084483401416

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code3 : code (3 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 3 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits3/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod3 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 3 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[3]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 3

private def fastDigits4 : ℕ := 1218383907039462200385735532268619424331219343611591636539871480164489947180225091097463613040352668189310038250428229766913588047282159322631048779217048419417428227739471877403114026511438835709182319440312414113028992378987837488879470525517787618303007431763800646417635589288749403152702143651828829006445984144297396919279403614070117731304870694854637500751963788281907175398

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code4 : code (4 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 4 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits4/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod4 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 4 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[4]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 4

private def fastDigits5 : ℕ := 2037851964112322451892791620673513777682750306419860490484874915645560339300527041327362832348675572270223026132582224663315553808367258893968013069132165968479762359574631580568372483919739260763696432877056447468751744760561523377171902204847346384259187448050372145704192813157845608342613248348589728650003318428455727126325458591930481786067761408507104351180553028956173093998

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code5 : code (5 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 5 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits5/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod5 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 5 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[5]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 5

private def fastDigits6 : ℕ := 1345167848130452325246046939542584386744013108372692000510734499940945217725695025423649115293018016258808187071245704955601701476414712856375329997266647931217477598712714924559584204271743574755199548498456106290296882367393032126649914939540769830030317805581004867476969945498607549133224017271368963186412535266583474936258275588969162241670867812357215242954072717149414610396

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code6 : code (6 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 6 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits6/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod6 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 6 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[6]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 6

private def fastDigits7 : ℕ := 2214116486003474949219367353956259769626606234637474832248791587337293975424726926988419941896146770747449600687338108819302912829289948575131174451927260805584527534347171569731760514690609935325490574063115097071097761850542558978507760237319933338385174163507714562392542698880778376994516805543247626752342303195400585031246184320607420921268719917169412295229946871811723393049

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code7 : code (7 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 7 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits7/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod7 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 7 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[7]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 7

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
