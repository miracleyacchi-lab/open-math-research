import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits32 : ℕ := 2368961047480283188500835664970776748086413432841950394243799551131294242604210346630828970402118470666887681270514806165437114320349252934820096194393003871676470495386990696416232209379363628062879119668695009371347078884328475175894886059857694508615979287079554776103834303177159574958636300495881507481426063598079338387037358979665210004310439115549801

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code32 : code (32 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 32 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits32/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod32 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 32 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[32]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 32

private def fastDigits33 : ℕ := 2892836537972660636155519942608174423236550276947716770711496763008548907321150909212928737439389938694843128685720162820333383280296998995317926745806608484202276553035426805303511587036129239483106625188002644697567793550532218598193973932138753282743235690029455022795973864821394665367394212730840081393395988864789913356725903612021711288604148823663238

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code33 : code (33 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 33 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits33/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod33 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 33 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[33]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 33

private def fastDigits34 : ℕ := 112259696482704869159793004078457722865766953939672887879327594704660531552483162643170398520390702229425878903837800641827217115481060473383280353949765602445747005169824403805449529583111853239834069468921123837223012315567296073816600091755375061931360787957858292677124532561834387710471346119112152328251720833680190841399303254146790010785235312214478

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code34 : code (34 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 34 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits34/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod34 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 34 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[34]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 34

private def fastDigits35 : ℕ := 995943487591561096030592062708016203088707768007609741362317280603278707360561880391103487007592222822231966807351778439234644459493316852461109094064882198893863641836576631303967723389389882219198377700133042676280494629994383970688935163610651305554824136549993981621960105771584436527029917465997907838838522235923582003678632213503270329952924139718301

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code35 : code (35 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 35 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits35/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod35 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 35 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[35]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 35

private def fastDigits36 : ℕ := 970035528188809591172469403621900093215471675516434352374616791962337601626851429277634942137462710956840007085154730333016741512497661815537000741085886283906340786345944238624821279214673098135122426860715269072543673880322978666575389244661104347015607223528947397689177753146970475142111037391601354360062644145808614360751931858541625711037237723664032

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code36 : code (36 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 36 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits36/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod36 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 36 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[36]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 36

private def fastDigits37 : ℕ := 2037938300951821975836788062101560742852592625859250122061448100072323491683184608382090412764849223818415292928646207791190559588937229946947932079805131836753615494556459996117771750016363147074825079202571798052473073272927040778112211071948234149424312944008701701282851684326421757545504349762679944911434605803432371286328031335901038451312509189500708

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code37 : code (37 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 37 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits37/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod37 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 37 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[37]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 37

private def fastDigits38 : ℕ := 1168648400852947935612168486014204386707393544165828437620491540721638555979868039787041783473971994914176716957832420385461443057470486759476306058650334563776141100277176496542245089282343812911673026745123679385585843825847986794278913408068503221777071975007757219493378949022036457613351891667508193700125971468630521463813501929653085674042376832008451

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code38 : code (38 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 38 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits38/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod38 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 38 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[38]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 38

private def fastDigits39 : ℕ := 267697319794602037897866869712954363931152457679110020250337467096924972959231072369517765696895816578204812710861948266192804334804176904034696850025664115517572879070366376980352206049574175581130525194852802580548996756691267713771729956456796534230561833328465643961694088766462864328779612514146866579464697670650261199914958357821035787403733999160715

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code39 : code (39 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 39 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits39/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod39 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 39 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[39]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 39

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
