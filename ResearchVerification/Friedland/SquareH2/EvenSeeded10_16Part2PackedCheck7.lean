import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits56 : ℕ := 564229503324047884493900815155663713906076801175493662454725512147985063828532391121835486360142575237155522905713187483885059253482886104583155008767829101968837542714207156449324029772432970860322995583850426477056891110594449285090730572601430652116536886757955172595436627936128523320202992143093403286515220893658699784374415313085499371

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code56 : code (56 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 56 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits56/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod56 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 56 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[56]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 56

private def fastDigits57 : ℕ := 1197269424997624475919978327678895004109679053364644526445646260532075792021892857977599152281593294916896595915445972950209213674111201711289192637783750415355079224800651384150886878312182420660665427632271060524442769765147357072237185109152979276782564824285801795319412100068545884735572191573179138714460679263127966248859871158454072107

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code57 : code (57 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 57 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits57/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod57 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 57 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[57]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 57

private def fastDigits58 : ℕ := 2100034329672308920799684346858007571517877633412374875015684890793766721374030229963708382540571507009383292008167850259953580771047796752276903663469979142849841528381703969408877694596598846385852900166350153658245822387627037972244470589769508481068879130826305640591850803425640145270111552752270261661460928951327976879291167021838475163

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code58 : code (58 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 58 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits58/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod58 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 58 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[58]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 58

private def fastDigits59 : ℕ := 1211029726007866508010451378498033467665100104101269060263736993841670884107706150438788194718273490801457516929242134903865889952819008984792449874088298296857089497539585327933452882636331340698284807177807791277368484864239250373733635880894294614178174409475005914079861250374435009821548099604672868261812632695339379389756002763643371255

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code59 : code (59 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 59 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits59/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod59 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 59 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[59]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 59

private def fastDigits60 : ℕ := 143122222829190959518316904191594472261547796928181079966512981357722933848883009179604477591149917016068332087106737946808323042340286231959493432878484934044713548931849750090104621126981368772842193192446295902149291160234944570114073706485815877231593143041156839108817563495315465478713615583679565191377337254218150414086271620048747763

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code60 : code (60 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 60 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits60/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod60 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 60 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[60]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 60

private def fastDigits61 : ℕ := 1150478555066864992038281588784224941637730163348674602698476394517809172738530039778175455573234330988895975894339433923053660454610151924731622014948831860296237441862023912855947428743873387007958934578949133269034702514659465124222608265095772912504373667829327746709180898735715573238658915592038106610215424523088029398697011010651081754

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code61 : code (61 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 61 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits61/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod61 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 61 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[61]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 61

private def fastDigits62 : ℕ := 407347998688973112993769026948229326931227082107376155204273567565770516485720576127640752164077371633534594592203984099197742074980103280553919196376232098557939221401686905668529817953828326722403285234959689893039905379676350905266004242334701978605060333837788775870569494814782857056567836707759413551381888810162390292277924685424217462

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code62 : code (62 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 62 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits62/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod62 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 62 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[62]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 62

private def fastDigits63 : ℕ := 2303707180047653910845332780757965383283141179391344995698439169018609987447517662801758686079062047230467978085227737784521750969778517604231081608510381787510089827551184847132332870860030487857674769746536359959759447278946339881736424729172726182229715688035999434332024215238792389145080238969848124218454529567238581869507891369823881293

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code63 : code (63 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 63 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits63/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod63 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 63 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[63]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 63

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
