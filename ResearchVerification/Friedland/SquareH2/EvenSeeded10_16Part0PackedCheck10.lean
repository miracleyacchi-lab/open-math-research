import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits80 : ℕ := 3054646594764069913517199892833145030020684526336480926051369123830972450114601808040688806484271847741376183346471237345291645261976922767860252911669534194890300091344628687801115248103117522085285936795926743972929344635481805351078202039314892590928558095235749785511626319746217796700008457442527668029940699781880668221782037336084188186614954186225842368279159933958354549957689

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code80 : code (80 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 80 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits80/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod80 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 80 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[80]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 80

private def fastDigits81 : ℕ := 1622489124905881114724328564942033192628462723980791557792485161933358951535586762723018901282420459530651571446988249505823847239061456301206010025081386607459749874031709455655565916473724188513041532576601195661054960050971790530395537278599075416651530010673709120795219548856318537558655676660966624494686965197941692364312739868025803163266995063321575862587876676000153155625136

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code81 : code (81 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 81 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits81/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod81 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 81 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[81]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 81

private def fastDigits82 : ℕ := 255856649770837006384305758467256961488877621515540471763345017201203929226534114455977255771760622939527332196279477198301193628198699659902103101193592070648205187010214270755255766468285354139710148386534197574345749616386669658360603153224964449807086518819947704090164207097925054136506854142490073583276387886178610249867853033267599385298758016990094720351354150125769454596322

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code82 : code (82 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 82 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits82/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod82 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 82 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[82]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 82

private def fastDigits83 : ℕ := 2683347076964711518677505424233518652427348428685310942856107649895766892441950301328243816487587985052754373827388223485358479499416223327170800574884762685061635281291245999505953523174567725283599260116609904164412079961721414702003914460505842276086109392234387292426800428879848780908389053055511858094819983109281756330423840534548544837459002676495327027938355420488061607293074

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code83 : code (83 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 83 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits83/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod83 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 83 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[83]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 83

private def fastDigits84 : ℕ := 1485203434514457822775261708101357731523471880857486975520954720393451987059957737034417543617295582935170968428665547248696170161662597755965429747306323747465076202457545440828025609784172920941415088267305844028088854827227547780666017753049917511096219163310629938556816676532777812913484417357544058931992031303689851402265112523672099710376908508212479116207373817350533103109994

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code84 : code (84 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 84 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits84/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod84 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 84 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[84]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 84

private def fastDigits85 : ℕ := 46804569399202991446425699475938285454367471132601215278724860974724442037652669177886262153546135747822184294036370633026630471722874907947781571708607740122038106059849883183756390125725314185961252880115397630638462821894507484422128395229647556573706653017155535651287379113313198712599682179811462268326620218652294776417068420870603136905374885991157514755901085903068104270588

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code85 : code (85 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 85 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits85/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod85 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 85 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[85]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 85

private def fastDigits86 : ℕ := 1001576114832347738907740118169457354196609902395770705158053272851218963091400915062845076835069524983377446381103692704786620963963377643153024321659132603646678595490201633931664936231558288631637893327778005169035404696412713030428577413623520627618113357956258340890020112776690577354191225934718716477521209031641613016421721346157390920053342703915437762153742894358876693817539

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code86 : code (86 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 86 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits86/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod86 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 86 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[86]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 86

private def fastDigits87 : ℕ := 839325814927839330540780455255573666797030285498282899809574887808031657253547487717090449130839909477511313973604522956811740759546477776331153177790488930009634440059700545663497936255519283721370968354091138241242472870453547275781325907831503384096908306943477295429666426574164623862201059209654905931681900473270570510776778035162200010758875182918142571480615329721609888981025

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code87 : code (87 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 87 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits87/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod87 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 87 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[87]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 87

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
