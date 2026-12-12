import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits88 : ℕ := 2056279745660387349011528503584081020753511843036704884619549093486653778251488809700975372754164128705354689499875703940990634617086204872956421127817062392316697205317265385586522951388252265542675687450650988632314022458662530524847126050163890355335361470480083332112520085986076299021890320336029750842157766620303524461767076936358495919772956203061243824

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code88 : code (88 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 88 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits88/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod88 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 88 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[88]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 88

private def fastDigits89 : ℕ := 1179166236460622160437091478286364055600408232687224554198081780909614772185696908508716218444764372664656653728506147248946129463955008483915222036185760821110961521302220708319195833432240181293156439522538045326871589344647301074101121578419599929829141267410930177377493708168561707608193187890588683298940275472987127636465968044637145327178390519050039712

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code89 : code (89 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 89 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits89/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod89 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 89 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[89]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 89

private def fastDigits90 : ℕ := 270106595672750801156732337797383816622667461971548835915722962890515888214110454852843584096144282377347762623895915689823071089664149166385017808288475447786585882930451015318050011403727291189959630777217780151076423844130841435486651167823800504259693485266902131536880190630494481769089370348287065027846334020216499043937875643251087384814396506372969960

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code90 : code (90 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 90 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits90/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod90 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 90 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[90]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 90

private def fastDigits91 : ℕ := 1071706323977282709111022156628789392486445299737209298776053440437946364514686087013333006415817006507569688672719798671907325339712119598970999160844157666458852979489796099269473170930687774196997310767298371941314962828007441664075387259023859099259933404512855030918662606210642120781239548254496106053013065746247624493223102561344510528372125065349084321

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code91 : code (91 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 91 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits91/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod91 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 91 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[91]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 91

private def fastDigits92 : ℕ := 450174530917611540102179484785969127930943754763527221666275985226927118658090259701028179534822286082881099071322882364450809480894618698495158623015629000076436883296331994053563609142666787661707798367734344694784455726485549956875721824177082298295723674425726998533863047126217257035952492498625003395202968129093812594222108400886372753881671753829301948

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code92 : code (92 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 92 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits92/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod92 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 92 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[92]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 92

private def fastDigits93 : ℕ := 2059183946184620353945548755590744171602835048424633406636962096729613873722931133948047252984707560819783036769044376297842963788606685789108907031467103904438293526178184476479745610806835887401987308616614388100485688717531999031889737528183512733562334699925797810414344715135529161121404150688101499039116810780981864740268017036786086201581813805091717664

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code93 : code (93 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 93 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits93/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod93 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 93 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[93]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 93

private def fastDigits94 : ℕ := 801602469817064467423156934130069180731337857363915047692942441209391472569103948752676351728947170696355942292647581239073910382680452875689430632670866412704027162334287660561057434071169795589584488326540784142969791450451949994043387606621160831503150423069145343301087845201102697904052179835054373619788777521035724868008743961806342779019931220265851483

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code94 : code (94 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 94 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits94/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod94 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 94 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[94]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 94

private def fastDigits95 : ℕ := 2799794747447780322994163647372372529968818122443880466984098835896685666147384568390023904679959094628294536684561976408019363329468077447083894300679952101074957413347633046723197001904069910015714026601355558780797907291045882155753595194405906783330552256117957978715463992649638581216405708440674028831073275669984581788870413499220914752558937219712138925

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code95 : code (95 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 95 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits95/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod95 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 95 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[95]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 95

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
