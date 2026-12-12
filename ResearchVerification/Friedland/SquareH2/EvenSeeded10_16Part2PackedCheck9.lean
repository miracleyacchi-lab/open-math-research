import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits72 : ℕ := 723867368821000815457614278612747183831243266325668716282305758813523489229413136737273474036849285379145578346232802730380708055888901457316390580463647793691341281509201749006886246229463858582249777770755484048225024932020629759033669770665525434712912744602441512522956065516702645992416068376779978601018811403360604832041032085646038541

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code72 : code (72 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 72 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits72/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod72 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 72 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[72]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 72

private def fastDigits73 : ℕ := 784416925799234327893450807845654650948238712252377147874733930603035596841604071799638839711106554515748667817762940811872511864084108156576729377827679670712282967394905008380308684320679203279208800645692661273143113748689216974986009206720348692329633007913812597527017570483254049588897973248682853553678530982691891606614417113925414946

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code73 : code (73 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 73 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits73/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod73 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 73 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[73]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 73

private def fastDigits74 : ℕ := 1095430768106194598296491202921276646554280983883345996996974378723203606648087289030729409922542111637391322555964225462871705844711139344158548669923735227203002514606603800662163835377063049927348665293366204822719023419427054939695867949362488916960019641901484258534088126950847876323399291167949086334016512293115136400141908973235903417

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code74 : code (74 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 74 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits74/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod74 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 74 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[74]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 74

private def fastDigits75 : ℕ := 770657376349443194156877948017450558949887591741010319968360852202148492714493109448509659298508329435592728118800701120060769505898423650236508811267559666566138068029444852219262169441823098391187472024095134848213437309883043491407637308885383663036378141905255178683471042049762721600976219467508227827255479434346323954698864950962845405

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code75 : code (75 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 75 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits75/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod75 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 75 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[75]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 75

private def fastDigits76 : ℕ := 1769755345207542759724090134948717649611549402664547480770336624943233517181112173221575664312018750843695724629980937825649395767098070407235811596725340775861341443454491699577402533627920453416996958992539411921220495030785015523236195883371873216566235121612409476896281641400365667237346218865294738294103866588725878801616363345953059059

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code76 : code (76 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 76 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits76/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod76 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 76 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[76]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 76

private def fastDigits77 : ℕ := 577993637837013118595574207692397888047521934682824092216141416472577478059624030964696648226261533515505786027966197778825207985802957041315109061907104906786439252992839346023958757680083109451677677355155503296056219224731497117181461676619298761843677663569030499602459270300489375095226714014048724300911807706829094851090963504444217937

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code77 : code (77 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 77 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits77/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod77 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 77 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[77]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 77

private def fastDigits78 : ℕ := 2248661390943033696441641812891309390949386477687002539311727286500345633387225289162568147460825220952268982338534092555295520344264710366362840475763860957904925422069942692579155459263090394791747684980350550261054741192562720286364237683769456698018671237587729180340893483686945148213157270691610532273544790071583597113119750971449978555

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code78 : code (78 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 78 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits78/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod78 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 78 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[78]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 78

private def fastDigits79 : ℕ := 820198167508428328976135564351570958240649182104760181275987619173828443509953808192737517716835706072577298358369421527153457398459906203503651184786014691889824495566738800139077066617809085865047469252227810349128052741687017961541024102258741436407881559760064844585329664051161638692137240575171697495147608923189101201310565658473932807

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code79 : code (79 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 79 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits79/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod79 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 79 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[79]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 79

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
