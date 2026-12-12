import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009

private def fastDigits80 : ℕ := 1682343474650385540617822769051783902505316773647936532031929315877173669886899471182115550561815344917879999967456862451529685612259164314524441883085977416455392305793658941119805716295827961518361303079628702381862264381704040714026790069068055705727736226929310595074516257373584620960646022082113578797468890083549291548

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code80 : code (80 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 80 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits80/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod80 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 80 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[80]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 80

private def fastDigits81 : ℕ := 1111131149327753648881809652471713264212954058114255777921980700616675901349692837834824724582886490354630172012491089463168890297153653184220242918966223028356676114939528076580416393820293323736704759890858366417013553919778499956716500164973441342448111193328006086104024519009924998272802994112703686875000217824562309636

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code81 : code (81 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 81 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits81/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod81 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 81 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[81]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 81

private def fastDigits82 : ℕ := 2180525126146191485434516839415248091711238360819823684022963937496176455691420497127668764382826720678570389901415293013713727813487884951768709018271024436843031415053115725122708576861493927325007093617915671132453810359966070824422864789610454846771120536183040766270580766501902035496049219965253314758015203523105961980

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code82 : code (82 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 82 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits82/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod82 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 82 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[82]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 82

private def fastDigits83 : ℕ := 1228501829831620696037620981311022120849676121698048911382010596874522598504003900826925047354990785697304942617512757694071598424639309403373793147764913926425698197875939097419626636027882200576711913263931060296683086552654323884503121010050373301046374636668633028160435346851459307569853986553098520967390957327585953805

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code83 : code (83 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 83 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits83/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod83 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 83 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[83]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 83

private def fastDigits84 : ℕ := 2383972406828172593512299708172540406957725726605286141740074730559801962898015407896162449377990574644333631838822146768289804960267036118661127311638104079651786278461239764058165069166634299396560245622348160666416717363994664152843203177520369470546394112865799875707491923834784220967807117834925984415046435744319448561

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code84 : code (84 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 84 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits84/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod84 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 84 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[84]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 84

private def fastDigits85 : ℕ := 725103150262408484553518643046183808976609526812142963488561093030347227655871111174433890422160286271430734680171197027798073266744334121694778550117403395080046335210016969721354209784161173449928712539980632185823726924356641922742178215607671100308421480684295221084749629727835528979542285117090217239514178368175306527

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code85 : code (85 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 85 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits85/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod85 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 85 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[85]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 85

private def fastDigits86 : ℕ := 36516275875354207957441008497618133249008723360554243503990268083539726354034613314817423992009215271563420529853026590326654946465978333514463205690352867519792233809910731509360807565157370383081932342663940577104076176819565737446125759187969745794180900927082767738945445856338657084062173918955340911869275034358085903

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code86 : code (86 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 86 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits86/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod86 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 86 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[86]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 86

private def fastDigits87 : ℕ := 341685453486299606353348406882702869442734495186686575890680283020609879845489875208338615607489456285508684648282753783019627718200227367903666519510052155756425439154665245903771155915270388407318208104636177679161498047679839427032153053071902463208908417095592322993190330808597738844405472001369714358901123180887561614

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code87 : code (87 : Fin 108)=PackedProduct.packNat (base 108)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 87 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits87/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod87 : rowCheck (1 : Matrix (Fin 108) (Fin 108) (ZMod 1009)) V code 87 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 108) 108
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[87]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 87

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
