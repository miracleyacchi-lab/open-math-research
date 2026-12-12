import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits0 : ℕ := 1632078510581485074750014557608707855037013551080567952798637496971958007211439953020030064803809471120918492499785399733192435302188905812027735126103725014443768204079330694654086768152471711619326471944134395843876796203761957003262052589166287837884912235295420043808020826282162175385193104766001606408034952905452071432846307395857488995457544297086330

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code0 : code (0 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 0 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits0/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod0 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 0 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[0]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 0

private def fastDigits1 : ℕ := 817478165727133755944276029510483128833073003397676619429285462388310525638350713917390903215993351042895441193818150703321916261293057338995616066764761675101370885676135855519671757966805600725774506452170229119422588874644699394879637134493142117539348565706462795644808566930330904225532124292423996961956600572938414159671907160229051008383857897755251

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code1 : code (1 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 1 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits1/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod1 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 1 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[1]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 1

private def fastDigits2 : ℕ := 2348810706114836038515356170030683907266873776864293166619698397639251222529397604278926193824934825888550204138977621145284786858796560074477056469476629396987263544116804679306906429804822476255016277828132283783292703430865127915657730094751966594617054393640539223457392017869160732119488458215967449769867901078222276133474113883961810785163661358013559

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code2 : code (2 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 2 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits2/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod2 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 2 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[2]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 2

private def fastDigits3 : ℕ := 518121350058340352190326233107350602588199203774637914132106880661488709376026832896559917427606431994410319226836975444419573752445324427093324308391090208667212142713759829191862615190970670174250551837390162416427553290909150902647601669316435056484385583394790385395684142531336000131912396274257920130472438081017714917047760985374812354386929188263245

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code3 : code (3 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 3 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits3/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod3 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 3 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[3]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 3

private def fastDigits4 : ℕ := 1407558750066322148006164133154586350410298634466143106869618491597467349817884006004052091527969582199200805946374817191801244554927950802720199189597114822719957113839523417832285196464160197692217104439231500998073358670448736940732762717039710336568905302456343249793377749633583981117491301594906247965786259251908843734049371853028095541361205601083263

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code4 : code (4 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 4 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits4/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod4 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 4 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[4]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 4

private def fastDigits5 : ℕ := 880803575497484893483471721269322870775078869939690010413338037531712505018649035941649098225596292616824415922009600358883714136271567970325901055076912327602003006051090831700208314650472655035989836791594597305988600734660657898410908287380481012717437511915342355652055278766274294921443393075089880758576343103587325032111269828326287711182980100034819

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code5 : code (5 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 5 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits5/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod5 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 5 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[5]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 5

private def fastDigits6 : ℕ := 2740277671376336222158252934714919200248599150282646885350066856661253625917852203891851583046607779672602065199928763479554500206882662107836456940049627269930952991633233524994301396584671071655286676389934503021922524339734000899255168096226195832411599917765156690740786266415065422612378490863755471357208159694935793494098361361785784145748416535631308

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code6 : code (6 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 6 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits6/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod6 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 6 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[6]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 6

private def fastDigits7 : ℕ := 981549438252495908921924306792492298760811233900985216729074029368192148081655341757302169174704602761143887574658149729536987199732299470504132550686290781778827689765734585885557457627294526204928664999297182728126702080713423820780948872732344690170345007822879449091021825581653816499478496619980574306802352471146558769361852088816461596581581384280634

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code7 : code (7 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 7 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits7/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod7 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 7 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[7]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 7

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
