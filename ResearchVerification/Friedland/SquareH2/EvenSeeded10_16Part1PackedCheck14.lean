import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits112 : ℕ := 2129060603826589497136854128887183333085695624291063260293155287881683606700238821771090623248404173772369131188494629440464010423409623960245509272894799157295728591684921155031855156709291960996062192240470407341469538817190339806914917828807798057778571546164371763664695344732341790065254279670369379352936444352714798271548768643610060988309804528988647787

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code112 : code (112 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 112 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits112/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod112 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 112 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[112]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 112

private def fastDigits113 : ℕ := 1551472737462590762724924528586104273023076101592493814615806069372696123466942410166236420445020558230193838433245109284615527495282669284640459949487124152182872514491938749004818253388619007600486678427773670278797335371931669154299505598933103785268309083535776881679596972369308049337887107620178528501810192276900615541792292724976870896640876582398516763

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code113 : code (113 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 113 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits113/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod113 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 113 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[113]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 113

private def fastDigits114 : ℕ := 946423967383113361172109484664437305473799530565878368289299378454158970567711864082947467492791625934726202410752692191277034041709193432067293813781420763325930938837249662205306033253281071912167606061704724904849535713549010357372132948301159830546435743217580262561785475342994770505125786386010951681089894005403137957589472486403734503655113959308894977

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code114 : code (114 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 114 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits114/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod114 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 114 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[114]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 114

private def fastDigits115 : ℕ := 2590161373143141760525028943580443720355457768331154483424968523747121183282050963990804204329934813978121048611300542624731664903092889828805541069007748960162862537268817814550148362126269500061705892526059560989803783412653466794113757883832526444142780937496002292684132501366404018437625800112256245131188182995916215708783158243619174598350001100358642916

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code115 : code (115 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 115 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits115/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod115 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 115 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[115]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 115

private def fastDigits116 : ℕ := 1423609622975851384200598743064577705041754763232334017447489708139577747115032744625451880087702107878447325311881047578470905100479180128795533844944924927723535011158101928074207893065314978367871314449205175600775174959687470835240398411177820033811030890335410845774667032046619251896937134909420832656085106089568112257931544538166475407760660282335151812

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code116 : code (116 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 116 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits116/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod116 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 116 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[116]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 116

private def fastDigits117 : ℕ := 853739388989162194222145634980305644485048782863699537294327953032096489767713342634928275438765569558993250627642203214338503271228088919798068702498140417891706780067976707568206363963480119362965638677046526210345335945315938937869787402428097729127349455480597438594695875093579513093332711127283782752630313514983859547782456050575062271976034466994979128

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code117 : code (117 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 117 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits117/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod117 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 117 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[117]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 117

private def fastDigits118 : ℕ := 2571331988889821317078972808915180221501031878101737279721825958966201453996704283953313433887403061777471055550701950440119037639197677182563507477222037517428171614847309263549603013483265033988088770260551667686618311018924399691222392684234475498233880947735257830085477964199878416041298192033456838079471082778917707329611529465694317901562769689211847859

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code118 : code (118 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 118 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits118/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod118 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 118 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[118]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 118

private def fastDigits119 : ℕ := 1857358341462159222381404692829300017487507864850666933938296642054941606258942218561444600473815642160158843615023419404567900790793456922171022293468162598768142174544768566259061030909363905268295419570765074129968399041355753202927034805715117566996531298467133364048989729568080826290229513004670183954249013935306649283201273488797131470027835477609517939

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code119 : code (119 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 119 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits119/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod119 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 119 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[119]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 119

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
