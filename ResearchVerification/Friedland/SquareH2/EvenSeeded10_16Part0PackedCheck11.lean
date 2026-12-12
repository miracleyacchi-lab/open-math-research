import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits88 : ℕ := 592834845342328552034313871689723674788911698968520765683694951503335952170954838456135899373286000901444332754370059087977680585764569956279753709995044240640256134752317421488931078910128553908415284440841579025298345327390270617767522147564148191477121731116536632564056223829863856984254740318441895624821826145639149018578782199343096549125233275076609069020773442879991659862864

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code88 : code (88 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 88 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits88/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod88 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 88 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[88]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 88

private def fastDigits89 : ℕ := 18722631952904027192719205638537641382463844961397916128748030955691524398936845442352217760481938462398008811403427210246183747790025778443981191173049637891083502926636180331554940210355425705387065142281838799541872958571690041649302336633966883503638754509846590042646459519315100609700862877586956739645402675269894526795253723224655149182100864214902128449826521879183377922664

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code89 : code (89 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 89 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits89/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod89 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 89 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[89]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 89

private def fastDigits90 : ℕ := 1741056130751243933013048250124644366405251016015856048626520903788688796074214321753370878526480832618547645390731844105011272312216204770055138884394722135254187126894232364819925730893951557704609098066527627102152854373807627465023511140587836938736822814313075245760122789762870289973112805394197317610999309297288143751351495333327631094774257595924430276446218740204467521511318

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code90 : code (90 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 90 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits90/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod90 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 90 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[90]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 90

private def fastDigits91 : ℕ := 446184421774514538562061842515904094983905762702364914206716146790393949568416875868398972962061985593898020994535409352583562551922760464451615903845787383340124703859096709584323425609715703625235016351779525843066099814398406167401133932466253960759269779423791824820254749261944368710767364933654106051366066362452983543818604603145897094556008383993412957064240903155541561566230

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code91 : code (91 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 91 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits91/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod91 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 91 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[91]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 91

private def fastDigits92 : ℕ := 614675764494743732133885422783348324496936107542686495674415024522648491315175486155177965346975460352360316736352216109335394637351771184900811150214815759970527864462411160520177258866015068223265423841719735630914698833931948681435776618727161060085006616841000034257698569846842856945003686485881712075193845899087070786717711832344379191739532019483101026891701153191045938418602

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code92 : code (92 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 92 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits92/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod92 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 92 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[92]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 92

private def fastDigits93 : ℕ := 2071794236648455717942829618593072131904862624911143148171710321321086524861822463315135348674770744148394928777209838944568077316867726520088927786959022509022225233752528824239185996111591412330992519877421396065402022949186781949882642047215283970228427800116185316704194116210397511358673585058700520733883340752219017453388828813708462768250897080636140684725995746137386018559196

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code93 : code (93 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 93 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits93/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod93 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 93 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[93]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 93

private def fastDigits94 : ℕ := 2156037998664784854733987807371105352220240134782985408197899050178239001526235981599485076253984877991659339183856284820241105827159697174387383196628411450206818993640243080458097813691096339314921836890385655739906073404609083550489267165871842766100699308267476569823188471666934652392204504391168833918252503335007080842718688375577525207910876113682518091525423775550126752930686

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code94 : code (94 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 94 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits94/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod94 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 94 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[94]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 94

private def fastDigits95 : ℕ := 798766333822112302802910006924940891849340698198987400072526523165272525311655281412807955986769131349830502657349263612482143911364517996972081942364616163644360417387024511659508282031791535150999455646198114097905325236640648125428946417120270681006927023753397355216731625774662326915424154933702201316992073412892120213087845873174954068526704199324397273172663938249634364839353

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code95 : code (95 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 95 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits95/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod95 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 95 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[95]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 95

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
