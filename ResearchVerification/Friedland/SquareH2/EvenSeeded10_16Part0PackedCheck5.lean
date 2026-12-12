import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits40 : ℕ := 609193027249498247904302299384567937650898314631483892257374962397348940056449063354711135423780975385605092720667817353246837562722003156756403760925462069314415696752345792491785925686880718783095582513452313853886335487652345805909461805983492996915571155295030756491811507046842572076097314477684688871777338622969255655291313105469766587336649441737439181492760626124967426800

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code40 : code (40 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 40 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits40/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod40 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 40 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[40]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 40

private def fastDigits41 : ℕ := 2053314406985585448904829741059441582314270529818455442850932786577681376140145461618067270455509060474365740323702153748794232043192103015301326930050749872246078747321781838223435303707298765399040973368404763479028649495842939981433955138391455611330216657749812076044895883777104637191644378841864005919806056041816784914683207022567410972194376377416712452318517826348818895631

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code41 : code (41 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 41 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits41/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod41 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 41 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[41]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 41

private def fastDigits42 : ℕ := 2136806738022581620153297693787019891882155627832171760472792667414015721436549748984603566823488246295006931164733612518474278786539155807899902521727831697109653958945803212611074638439333189523496528291763140010841676420483177749246293627269279114641366514622953903428479534047049782280126212617963542505316136373075816046777155538449413420162668583672543357807753419211843038508

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code42 : code (42 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 42 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits42/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod42 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 42 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[42]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 42

private def fastDigits43 : ℕ := 791641559784055800597929795769426720445878725779753762793958036403631713529760489958924617820101279974456477499812230411710765334004262815914548058653342990274142970865456140036432171674354201020593404523703572078955373802799962038077479815044148810315640874287572268499649215053710000381055127323337901927519626298588620569434148980776333033929268933508912125560790986113770629819

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code43 : code (43 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 43 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits43/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod43 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 43 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[43]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 43

private def fastDigits44 : ℕ := 1598740116346918399438234666991758133519432576467857677867344738739452706248488646152459112388039308066068870466104481636162088657346398453508690650671301345490380807665353035944887741715239878166697758656841133665778569188813617566929263019333639709686549336012497787599294425147438355853537096150143448075373072766864492279924485694683927620244086806189443445234986796830835151768

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code44 : code (44 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 44 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits44/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod44 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 44 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[44]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 44

private def fastDigits45 : ℕ := 2987198484097506094866164443910932012885686038828551854203201610449250186104268417195900563761166840395565655779874379995875538326164601847311199603409910852292080978039203013156153380384200525525238488384219421258390899258583122776553712791522090050290862460862814611757121207149564164710640550581199470246817836118804980966911246540314648175076854707986465403846837878582789986706

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code45 : code (45 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 45 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits45/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod45 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 45 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[45]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 45

private def fastDigits46 : ℕ := 1410107682517042974541001946291793299350522503437566019958534974727850258530599013831579443171085282101262311121955047637178967306729988100003727534620762798216729119292775698907975066969176366671373508125899720756495085841934585624512201783601522918219117011280554081526988389521171340072916073418000211003354380284482291889663136436150840411070982278100617264811546347423408720663

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code46 : code (46 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 46 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits46/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod46 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 46 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[46]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 46

private def fastDigits47 : ℕ := 1029750999373027128842647982477322992708571397866351163598574759405363740888883286515766757515469736947248244984083757224488353698168982430772009314215752901317361601931263332053595745009039384132284240714385985564320975315174483160944804884016701884509920140760077003000633616988158589686009606876682717140285710893504050893761469618993834043944011612464444297722444231548077035044

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code47 : code (47 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 47 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits47/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod47 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 47 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[47]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 47

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
