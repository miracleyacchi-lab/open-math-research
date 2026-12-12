import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits80 : ℕ := 1433970084063421075535646939158332765797693502107393959546212086857854637842568780989656542580929130550451448851697694244866050705651404155225389339170190624615642332505623735103780556115457729487356907993204791288602265534036744088759552765296332199943806692220473580803542261785744485452004142127104782907454915107895654392852280405257280933

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code80 : code (80 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 80 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits80/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod80 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 80 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[80]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 80

private def fastDigits81 : ℕ := 266979233209819991732992566663863993381835744200330121469693399219445163608205675915203179356449972841617681893516911153361449792650981360680899630151024400180115954653717107648836568444411110364561092000537186675614972082202002357905183925772461195542564324119151654241900419831033880988235485902682274603331338568225403742954029899531640850

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code81 : code (81 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 81 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits81/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod81 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 81 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[81]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 81

private def fastDigits82 : ℕ := 44039280673731782308514063348350352173353915572356704342097159426291944523896845599328402175460171144696742800562953195378089120513775591405028101389515324340594262582260086512276354527344157656595801360575324742961789877672780376892873030567098530804412680594536010027413587175654353579739709344351765421703935481788631786342886658890188037

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code82 : code (82 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 82 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits82/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod82 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 82 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[82]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 82

private def fastDigits83 : ℕ := 1527549350264774995824375617330598094755504830781113769184468151717704108154079461692448893107873206272983212439140868252740508036723223745448876621169725584807881685009364738365581460487231072684063107751474023936143865333070967070478702492642514328527587666731331885499285300944765570131480227477036740613647413666820754945335874050049538446

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code83 : code (83 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 83 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits83/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod83 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 83 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[83]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 83

private def fastDigits84 : ℕ := 2111043792984959771216656464333097803409896843583294066411822671979343485225181885873938716672292367720294378784403343382354617861085835521539653431043129545609798212573087925806090512285184228794615024635556075241538863389777040584540721675452079582513907608416646550122865421909570330758866948594404379132043417704736729312408528342956164601

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code84 : code (84 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 84 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits84/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod84 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 84 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[84]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 84

private def fastDigits85 : ℕ := 960567789981739329790519924572280191922923776790064219989653148228512960284150312273869770387367428099076542953070273170855899419297047329150222454064723785927156760631981675771006496313946551761025569291499031281445122509592484644250407175867488847682724811888724714965404821028331640632404350437673100104633589488128466594246322767706432984

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code85 : code (85 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 85 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits85/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod85 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 85 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[85]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 85

private def fastDigits86 : ℕ := 1334886620139805795191928436200227745868163446836762990453431493384373098818537620048634500474785644428507898988101742235604258256266912921556441008997423474698582807422925416497872094701161313536536012929614345522955519403689545139065832974655361829749285174019811994259645014909994379520654349990556072346736729592498193504857095239901057787

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code86 : code (86 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 86 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits86/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod86 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 86 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[86]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 86

private def fastDigits87 : ℕ := 2411050586166680217130411348180710936003632911924970239778872861585982095708476576049667309798328989177492951886971843992573388442754551978546182541688933585007385816112301495865270630742978853079945096360562769301203822081300509360826844620846291639332308599670993917145442571678080643807468355921170389179764167011643318062101857241127541998

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code87 : code (87 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 87 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits87/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod87 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 87 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[87]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 87

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
