import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits96 : ℕ := 1613128777394040665032608203363476833349414429194788177315862322904165613855319738919176112712680181289460020577384810976498044043470524503258936929854193441122373011936187479842106513429860209714748574446501051572391692442380379865896988886204966208692869713237380640339843395106493255689607089925697923876057944307188557134617568332453922207873855107153918552313339046958736379498852

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code96 : code (96 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 96 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits96/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod96 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 96 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[96]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 96

private def fastDigits97 : ℕ := 3014083270454383649719654402925623936480637042592088112698816348720704662183409219649656044367385079012734819383570482432146913253210539995767136402289686036353198722686261439688261618477373368653159430910856751181616136390053174208609144063045765307418955935044342807391901592345065027023567134853232968987858327215702623246543813837303004437236148141817963439536580209298127223105736

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code97 : code (97 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 97 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits97/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod97 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 97 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[97]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 97

private def fastDigits98 : ℕ := 1422798651659696361310647144092268216494274882261053193851987272533664399853789121429366371640472809415024438129706774918822221792516257547892796572831316227643750887254030230746475140131471424002140118773398090853355961212974805002173503577168625956981403129988682271040760203793538807836889514723291488150280373826044111081900118780083682665664797058066565002697785171761851639795230

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code98 : code (98 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 98 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits98/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod98 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 98 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[98]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 98

private def fastDigits99 : ℕ := 1039018758367384372999797990453210365303314551549109172206495250979212597661997899977162623588096961762609618688556072878422261704968222922131716475455978318819814934730329926233515418600254226898036214050083511973188350955273411552683685259338001530883915789938419786448850029248757143362137300127646522806475167301278432661459845749091965518890715765062798388883807439093016646988421

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code99 : code (99 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 99 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits99/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod99 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 99 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[99]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 99

private def fastDigits100 : ℕ := 720760617287456960661265331269390416561111302002108446891070499685854531955087734235792900673271148471431091787477426928649927747755618719910367678864627715724373692699348330370522037293587985931157552745222712479724302117397747329210530498470743742037480092142489679852682940793770716822558310560687009143080119645281786852061977547312017189824178708926653393697372037636908291392697

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code100 : code (100 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 100 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits100/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod100 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 100 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[100]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 100

private def fastDigits101 : ℕ := 2361970958223610709439359484532739862783090745579743298917963210681184494706082787967036203399235277769840551120129207600273825332038320034822178402759882415344177525987003447530134608447246366804752168062017339793867668981113711792038658475658184134005819677228390246814415328302823781184784069179676795348954387212412527462043752701665004280804562024226002717909143390262053267387886

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code101 : code (101 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 101 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits101/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod101 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 101 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[101]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 101

private def fastDigits102 : ℕ := 2349487297313677498546706883133912007818783820539958823449549096181295570255720992801483684354470476575153830161868219181533411745071777902647286137595848426412755198347443419808674420769231452096321741167245556449869750497213027346693040022123241418439094682209206011105246118597760211407103118832288570710338639366930715997361164910654111351190672275358740297990153378767404918414767

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code102 : code (102 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 102 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits102/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod102 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 102 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[102]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 102

private def fastDigits103 : ℕ := 599073571200187432448318592845542470555013786337227751083798294669996778329917485850112754185881334328864259633373344035204080025638850376273526613745104383036720368384398429855795377565221348768006828386958798012072627810356973883319139849830356266405662695724230671850906206916440214976335409113975895344655163779779501044442533932723559134449669114864328164333227748468263083167344

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code103 : code (103 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 103 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits103/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod103 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 103 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[103]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 103

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
