import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits32 : ℕ := 1471955832026221826340664597698870079752467537771799463890390688339790601103607685992618337915391182604087626713422890318863744297495865576203338695256524237639873862760630552645342592256429278849034731149104428136303613975398843555496637623325493829846520262147616104020331080662317930461065120830673757261311742589634822449070893109105892279787724742227715369807651747162624564062

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code32 : code (32 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 32 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits32/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod32 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 32 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[32]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 32

private def fastDigits33 : ℕ := 46387085628546076756216834128128199813451226830686997118958691562955486886368568298300877139602644603460257026718536426125674217594242389245697861741504955867657402501531324954417656983912936276677048609534936677151700393868876980842113591036370948795108472636646795648449169850116549346456079358595660496809370698817924532879813640961960697043230657292337781506967412348647244439

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code33 : code (33 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 33 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits33/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod33 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 33 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[33]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 33

private def fastDigits34 : ℕ := 992642333827896668890060755301100586204420776838294599314888787181978461579015939439733281488473384394124954075446067091899242352324962840076400017516920240893604832862657573105753788005913267638987356719297834214727866747588047466859234765064885558624162266001988036316977142764390392921892970081426295171086774630920151716995426687801848297719336747897453791550643840338900842529

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code34 : code (34 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 34 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits34/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod34 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 34 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[34]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 34

private def fastDigits35 : ℕ := 831839261573676244342345641559136733208901043309414048068780697044560353237912232090959718774739995742016382923865057714437797618766118667759762632745494732090722549801341000524622835472062209053500230257614013031836700562619321759381652623917973531687009945230604674622941621846162160151571702620764042488436994407397494396697558897255779524132288664611453149686251327724119508853

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code35 : code (35 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 35 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits35/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod35 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 35 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[35]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 35

private def fastDigits36 : ℕ := 587546923035013431156338855168816887310365430483179712921313627831386257700373925146759129216484264922009413096695417259759982190411123408770062165573882850951168989537524771793007178411938619785481372443914262190746518912458072593520910455278917311307712205052255827431088452539880718005739992817980686273251202905713495675038912635947245372485823286534158580613387536908847597139

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code36 : code (36 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 36 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits36/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod36 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 36 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[36]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 36

private def fastDigits37 : ℕ := 18555631271460879279298189683987422713993098929055722877989241814653165658584457003400076539487739482337021393557889212908116328413094451043432044221154200538573430752151710958254320113528269311637469402035182454343613326145771536451288813552131960049862373167103900944443789039419437233471537137408587676864349734989527184241040270008016540506464918365974395491958812115007675239

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code37 : code (37 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 37 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits37/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod37 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 37 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[37]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 37

private def fastDigits38 : ℕ := 1725526393212332936584070705899545044614609410382557837619372718805492137707472501137214013003597529378751958861297598651014678651366938458733284212985173246101346907909553644819909253189762637062910982974200291803654840142232004447046332023103200055356767447393324302187637812308138928066332813607277007934266839388082657358505335623149000631811349710727751506370896132303247588755

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code38 : code (38 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 38 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits38/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod38 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 38 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[38]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 38

private def fastDigits39 : ℕ := 442204580549568422759228753837313865498369190505352664734364155390882298284904481468658429272153541989228910252207613578931683354322200753426882435030757370448013420069089492511423775749971177601848052463523446574548586912702012956790545252775818206388939089269549816675856098430310740603583825722289937386985663537791324720130789118575933061545995454961621151114046273964414084332

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code39 : code (39 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 39 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits39/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod39 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 39 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[39]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 39

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
