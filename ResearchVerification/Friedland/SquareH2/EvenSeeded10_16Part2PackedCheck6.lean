import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits48 : ℕ := 1159311100356588497175937981243083772762618917659815602865981287945084821386272097727814667992539861415374738584284519021827392269316706279690894231776328618353300521675956777720041828502049320594150238314824940370119681370440635527698281341223834146618270155949834826928042841284819295664300274312872881563584683494703583062918284580845552

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code48 : code (48 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 48 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits48/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod48 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 48 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[48]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 48

private def fastDigits49 : ℕ := 1631217555258533022987651486472314230301088682641128069316576036108429275654072160059786038432241665177782382477977424446928383400615244491725832093916333564716278573962324541132410072967193304121089259208868122138806569175610519524421505771671049833387116048104269439506927118889421130163158551516810014735359343053890455859213330773610613

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code49 : code (49 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 49 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits49/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod49 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 49 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[49]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 49

private def fastDigits50 : ℕ := 199130355834461417794389175697764488930595298986455924988178343804045666233874766950129730051498074360576807099356624567685131219541428232921227253654742085588969411607541197846559097121804104084747029326326889268884776921381031025549596094253552846959366446914192895978573468624029117486688445697485306828074099069553377385550366551045987

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code50 : code (50 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 50 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits50/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod50 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 50 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[50]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 50

private def fastDigits51 : ℕ := 280739266579163321979999149536951058507707092443804508383896737152539296039697941654513189497855186113718564914749421722747737712699968286185236055067058814989041007279181796239563109095207021825230066349726334467422330589574571955486844984075172697607874952094034389168028791942039551382953752197123895146051884036749699222228891927518380684

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code51 : code (51 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 51 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits51/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod51 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 51 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[51]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 51

private def fastDigits52 : ℕ := 2174347604831671494739952734989519169583856006070615250148011155384647862125793653356414864958173826172162748374217057512376137597944786564121183880300991859628463921798494047302859441600363713915068404863962493094199790843966872330888299084846319721285075503047058473764810366266317285708694669475485289447192001082881481937111832764251071525

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code52 : code (52 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 52 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits52/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod52 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 52 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[52]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 52

private def fastDigits53 : ℕ := 2003703779703010346206114598442539977400805145182388806599647444011150378769529837045028679784484068612678888283601583670967211805655223042656029242009153199752953047882916651308158726655651098003825879451775784768504579035508285714066973314700844238545419521850233129368340934604993380505264067391565430414808918400415584152235973289764230335

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code53 : code (53 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 53 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits53/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod53 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 53 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[53]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 53

private def fastDigits54 : ℕ := 2656007940576756670071841501584690165729054786021595506881575135475744434718325178015607212218371883543692333456528465158522428732737767370284091470928723216559551801065392658683784759471225647442300399377027704193112768150900646264567263431116092492407268856672865727066453715555559504933665189123972920534892404236030894073529207958024936710

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code54 : code (54 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 54 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits54/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod54 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 54 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[54]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 54

private def fastDigits55 : ℕ := 379824822976801499015203248830260867924443520622092068365317983972724693122645826766465117421939489598895159407347527950459592706299729807483147384071886971126744515435434390563870484735074681839244963046381065785316625089229721117035689803416835061894211564019145651321984263960746851352768880682847903349310063761360047687464836371830440072

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code55 : code (55 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 55 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits55/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod55 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 55 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[55]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 55

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
