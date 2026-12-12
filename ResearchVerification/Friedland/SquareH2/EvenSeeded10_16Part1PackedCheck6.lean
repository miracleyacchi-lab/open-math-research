import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits48 : ℕ := 181342164485160202639136885733796933712023233955859652058268549638538070449905735618610546755056399810963545877058973053190549432880121078309459386112514135686902262843914410240972955582045469123777470143092514401480280927985956598687330430339028272398320292792312458434417285953639559922823366961105461236026778244478613479558859516022520218510852528752189

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code48 : code (48 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 48 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits48/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod48 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 48 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[48]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 48

private def fastDigits49 : ℕ := 1522698942065591897231618545589925261221037672226757311703417859777527303898789086016316874182940643213540540409850842292496058395110508659987580161749615891940321796735121713885796267659967635431075683818011914016703490963307066517262562022290102836698025893658142756811997985699106102346011368485266782446293206131829014827016369114823310504193616587554490

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code49 : code (49 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 49 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits49/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod49 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 49 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[49]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 49

private def fastDigits50 : ℕ := 14393800536423806034736236319064976861820956978309422455451847930576777205521155698632373825634219520077207111629210463501423680152737469539340692583613032668939969629117744050771436765225462858366342764631809545179745339766654269417772046061855054380311245877119221634765306511237537393875808459874079917723382998727658865029225027048384113521633807176590

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code50 : code (50 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 50 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits50/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod50 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 50 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[50]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 50

private def fastDigits51 : ℕ := 1646767217176716884938840864502956315681925664609616414489861850306052609245086135712336050463636747741172896805792087207391034570094141690856662860709621504411731555799448811163793951400573184924664223757597699472496856391017387349129684388058566307717148719172021921570698709014821545665482963415932192364678954370571681073084261072447319284815290731031803589

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code51 : code (51 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 51 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits51/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod51 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 51 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[51]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 51

private def fastDigits52 : ℕ := 824835469218677209211369607075310765691231287240026639222356997947776556983700081102926650072360174174142046028406138791634880166634968419578058595201978434916656949979775976143840855581300989152013736032399682915820302243925481551158081779843976776515588000525158509602630310630978643032668969177351561644453762821677343445736327219199077479426412091576510877

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code52 : code (52 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 52 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits52/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod52 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 52 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[52]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 52

private def fastDigits53 : ℕ := 2369950002469867159640314640930989281462226654571327171701807269030437178212903491733717661262513978253071857187891150247831287931182197511588562482334311001370848038289563647281316980154723370291580298005275473404838710593632727205184556563873464746127675925676263145312806864244943954008921851696215808104942173218928958031589527165863133812172558231496702521

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code53 : code (53 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 53 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits53/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod53 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 53 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[53]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 53

private def fastDigits54 : ℕ := 522784442208864096413210599008332781064132071492560232395695685535201570452674723731783191434383068297783456029154064139264798935957072984691126683431689663874227083363995845084135854929216076756653651964921236590744609523816309238723925423777014071328642386918630278239433248743004997518672657403141538510574671659021832874842796759111318445216126077911212641

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code54 : code (54 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 54 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits54/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod54 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 54 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[54]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 54

private def fastDigits55 : ℕ := 1420226778816916740943999052978940991729037227798663055053767382204596109672912338765195091205974682510572763972340828991146043071731568692109845237439496170701653201822319702376421817333119059736391960707225654813845171111630830890136985535181283360067337770402786036785823160565017099664696222366676123979231668848472194661193037794796272690356618660131231319

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code55 : code (55 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 55 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits55/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod55 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 55 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[55]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 55

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
