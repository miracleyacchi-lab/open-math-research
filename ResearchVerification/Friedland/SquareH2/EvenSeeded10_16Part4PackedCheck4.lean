import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009

private def fastDigits32 : ℕ := 2180252500757325318930970043613431306289629981020543586836890151280486500206255042343138190065365303683098741218565724797498885462745126890711510730407205385885883753999229842943097514527540300198658157455586642772961857870145030554871600291909903620431163249661263795719838430289520207958782733733626618

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code32 : code (32 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 32 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits32/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod32 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 32 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[32]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 32

private def fastDigits33 : ℕ := 543838370567422500727137386795167726859033464757283172591030784536040993913616548655766398674034352226212119223093707714079099312410533078352363505258931148729636162162755847674221997198861385693773551601385673061506745035382067794319459949536290013497961221084043616033860117612393476650815642171123985

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code33 : code (33 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 33 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits33/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod33 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 33 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[33]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 33

private def fastDigits34 : ℕ := 1820144296992166419555322895502112381888600695142643383508766579985829263075537817221027454071480430987195971163827728552682413225052337605487748296685526274970736653745591188475188292270904013331431254462112150549347350778345422289146039389652508820707749923714929811118411913450355096171445747374183104

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code34 : code (34 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 34 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits34/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod34 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 34 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[34]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 34

private def fastDigits35 : ℕ := 1749102907974606582506573097680129060762455016632716058783538744295091665459512104037443872371634964841097915940347507497849747035348381568846293566473924834956729942309730689017229606525121069792817722485081462705524612450400213986182007309156260954000789447940719026908630323733949550441522785487161379

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code35 : code (35 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 35 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits35/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod35 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 35 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[35]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 35

private def fastDigits36 : ℕ := 997037069252135794040383228012930208102103780739287414949473156989679309953114499874666662811759021049669436785403575128776211727065968167741334659062804504608840227099360575655452087106174429274389793307993107696491346475530043384764755597897806090911926813915620928040567129847006665997602131645745283

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code36 : code (36 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 36 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits36/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod36 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 36 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[36]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 36

private def fastDigits37 : ℕ := 2329686345085609526162708285285401933696961357304747279051605029335339681989661268673676919345206061387952993611365338929522191438376547341675972332734732039378066054968107742526850895816980009763844946817093272000720202983717842731318266447285763287298282339305012059900059561982094289722882358728972807

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code37 : code (37 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 37 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits37/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod37 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 37 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[37]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 37

private def fastDigits38 : ℕ := 1144020412974758990378342739912809137213194957077388506504539837412755622674906296020416212561142245233351819632229441023559058604305147894693649414545850093638348914759152831251941824186739634094064473209425172311303995873442921011894585991611994334466611690242858412571549247193754608045064425779819334

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code38 : code (38 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 38 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits38/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod38 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 38 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[38]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 38

private def fastDigits39 : ℕ := 443401135731300866903526500657965999861847066625874699369423473662227729971752031332041166789326754636770976631884814189745309470975408101309500395449952994875345654402175777727445412200847090026577497035512026202366895674774036966675794561049419826296752199339255864860660523966234604647264525302954730

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code39 : code (39 : Fin 102)=PackedProduct.packNat (base 102)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 39 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits39/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod39 : rowCheck (1 : Matrix (Fin 102) (Fin 102) (ZMod 1009)) V code 39 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 102) 102
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[39]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 39

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
