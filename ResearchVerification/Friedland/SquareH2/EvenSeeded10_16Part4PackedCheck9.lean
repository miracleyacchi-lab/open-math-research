import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits72 : ℕ := 1171619757831083198586803390357909313450427132779001754392835166610804805432185547974697092639497135702471190267679350310468347226463427984971625673918517120726548675057057177511374788645500022753511926550791284558124041573956903091900698241653016158108622360956094256412031783368141607623617038886451965119

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code72 : code (72 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 72 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits72/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod72 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 72 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[72]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 72

private def fastDigits73 : ℕ := 2363011772192401065366321927610967871036191532901116560311592400038664660086305321391845562779116535095735198923279534639057981917477126724965198812131413754105990496723821072865182993117043899033205892388454217590963906705626874837125821730939869457639686620708393872436328708833221044097891377208307020780

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code73 : code (73 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 73 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits73/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod73 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 73 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[73]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 73

private def fastDigits74 : ℕ := 603112584828160597499899266583626571601362198832033362806987092934987767059322089086876709276086622217907382609492290861534991334124676430167029862570551983860835176161466584474536156618167931202705163749549812735630226728792401882466758801172337041149675788201526558877211859401326727601058971941326971184

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code74 : code (74 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 74 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits74/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod74 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 74 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[74]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 74

private def fastDigits75 : ℕ := 2199875219994126342259585083883502809698026220883407242612011943423685248065516133092352774234094195688375753758282890076075481104192422923261235942638070092758929256769607282691273994428576057209408253404448978424051844422278663333901681315568859904064796633517458183948925783279946305219249306408968843949

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code75 : code (75 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 75 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits75/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod75 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 75 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[75]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 75

private def fastDigits76 : ℕ := 949159147559905430745005252567225485028458101365231493680177510274637733071816851194517723436263874544620989017013316552956083164983708864287886244883110432799192867009843334433179154243647665229782962520400089442195177098232200300614963175693071692769368958845637448923659206530352223060021581324500179929

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code76 : code (76 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 76 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits76/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod76 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 76 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[76]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 76

private def fastDigits77 : ℕ := 417730274113429088673250146166778816017632671171531855887702864534310340330491352609264942041719107358180760283886513647451620009527337883802085034447638476267659099817614928173720096813984160326283782241644295481484094876473082077610517526906160403624141309668346900289325786391839356262434530527558261942

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code77 : code (77 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 77 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits77/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod77 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 77 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[77]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 77

private def fastDigits78 : ℕ := 160665837417410833633977651316920987768391803210890538153419068233866403600230509077277650173789029174302675536056110287424076676490906623059033265389668492431968953517117614966346368729058978754497007948584371728125046051974908128605503065971040276545044267920201483404296997285304483194133696680499061015

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code78 : code (78 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 78 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits78/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod78 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 78 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[78]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 78

private def fastDigits79 : ℕ := 2380314627421033342332393190040313932772335218033795631061839136398508495110345704528607515149820945315928947964668454431086897551149391538224960173647598069085977640088057115762868913560497047116752165415748217661992262252678013729105150705814852869712232862555582000170496655515655873437612557481844260743

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code79 : code (79 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 79 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits79/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod79 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 79 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[79]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 79

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
