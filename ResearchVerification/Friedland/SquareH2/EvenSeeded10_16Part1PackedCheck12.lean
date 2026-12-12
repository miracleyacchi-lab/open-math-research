import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits96 : ℕ := 711565943260787166706927324934681483554901531112010554124835971939377179751211142590571728454907109953517809992352908824166960009673898528252754486561378956549111023657960884670606714278249225630715683776655604386141798989153576318702080282476279802328541497289806009864464980202804235695117787980409579965038634758056669554224381529755437300441839642154401404

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code96 : code (96 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 96 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits96/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod96 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 96 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[96]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 96

private def fastDigits97 : ℕ := 2303149293851640921580252510455455838088670246122048420493800392982496434344049970491985403251506492188667832848677232817686853655075505652285876247765739113621025314361539973590236080903864252246965280476205667231793183693916234596775877574028508180914818368037950413522128770890151118448690254854878359071310937304268261335886436913973235055179733328742063952

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code97 : code (97 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 97 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits97/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod97 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 97 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[97]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 97

private def fastDigits98 : ℕ := 2224732770196730546122678706081252422524521576551129196946349636372810930446029930523045690808559868674992055911957652248817234185629261491602565786973485571215235598980173530456213468759628777888429390329233879476755877381515907662511102414471736605374104522034449088643881579704849761438401293967549815220844505773866084054635798896084018711970676636618551135

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code98 : code (98 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 98 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits98/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod98 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 98 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[98]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 98

private def fastDigits99 : ℕ := 182974243965525775855017187336479218495088593773800889834321616926280215946243406768145320219500949163427992614170800658879830453527604148747589085720961590426241683240899088521062099817178121138845606508452422961853700125403750057979229070172989151725967780457822351479453458999504205192715186137163310536435285533903124091050106889599061478508592905466502979

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code99 : code (99 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 99 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits99/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod99 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 99 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[99]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 99

private def fastDigits100 : ℕ := 1536403232544179430721126972290676059698510905605112212895838246650405991223928222717228265735152346286081167787418440762355463863147802931101018684331710798331983351634887399598379605961290670755051346276756952021693807887900201696410011989424997796949806841352051041773753171655484876796157728056799210140702713192726246865122879410654474181987905357917189581

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code100 : code (100 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 100 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits100/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod100 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 100 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[100]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 100

private def fastDigits101 : ℕ := 14523344741250100276017827151605826232497499841818112240736915342836645580570870104914733584878312639574837257112354499304012830943106196545707407898744157331256964639247112856170200962471224498076553928693446809028291166463692613482921870191978502662732838859701380748638426495610879621006115630135007164345949847278997232705704311628603467453999131502751220

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code101 : code (101 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 101 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits101/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod101 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 101 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[101]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 101

private def fastDigits102 : ℕ := 382732418901651247804783439836790470703836156426867352263311013156651455489386818105812765180398102895407920698486052855692609925251781776643011393076674143073482698376881708163870475690371382841429991736220482088403810649947737169877392818992051618820441984326927652764945508508140905447351033760200752085077410066015878809620097397616200885045193215694529481

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code102 : code (102 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 102 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits102/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod102 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 102 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[102]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 102

private def fastDigits103 : ℕ := 2404564735308562425981830675847160319664247298694979571963679505992951719330878198157086141141647774088056107755059734824286093432211082799496167589858632727889286720518195245657672933057505200407513291180459499682524390134399803053712920070794446470196480641541921297121036473962391068261573317765416979640317227993337504899529145629749262093459835748160977792

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code103 : code (103 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 103 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits103/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod103 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 103 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[103]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 103

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
