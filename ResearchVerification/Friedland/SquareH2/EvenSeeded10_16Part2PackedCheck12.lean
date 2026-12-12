import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
open Matrix PackedRectangular1009

private def fastDigits96 : ℕ := 1122956257978158244432483439424559442463560531121022373668968192113889346743853875607064602604087134434345191491968009661759458630445401200632773663252154255877864419889826013503760657627534525923344133696668103764087904891218719405130053156055723898042573240350933884595019634657919520616473777405464642992808787667181394901109960875900495851

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code96 : code (96 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 96 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits96/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod96 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 96 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[96]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 96

private def fastDigits97 : ℕ := 1816544292981515194820145486652809616551193536176551558081599516309688425604441813527100037588971686901730841702407268493692747307790491589549161254186386522950018527324745563740119530604391167928909797035857382425556961555581834186483641354040946063449843468139893037162086207486058272509886593619443100889763565276730690694418529729945567356

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code97 : code (97 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 97 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits97/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod97 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 97 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[97]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 97

private def fastDigits98 : ℕ := 1464245295104909684606025501278120095877472536483831822490800633913468042129893756855663841118254236914441113177383414955722109556682613636540618077276261507486600678786722005025991430801423946745243678180431288592345035613960522447125939944231322721403261279694481320755773869872492316968038199273748796340117745278658931952369033530722533087

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code98 : code (98 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 98 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits98/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod98 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 98 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[98]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 98

private def fastDigits99 : ℕ := 1169744900259797368486405497978321434565189790341955366305827804281463581572198618157259100518031332608950533079525543895694494379612701591159990635522207554430366620807888942331101382804464924338367845493269272861484945347421409345791424572740985078244438836421809926816164880678421418766388515873458767290329936569542623032566255765848766200

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code99 : code (99 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 99 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits99/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod99 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 99 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[99]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 99

private def fastDigits100 : ℕ := 1645898513255858655462084716176992630767908981001032184958619150779488576165392329598723298319249662979353171148508649371224017442039550392914216239118779603190376019225255680594471884020776734742600064073152250373761979147503892068469117579337925683350170454957197129011913047761456599110028472903153127171844705672791146754852303566568069320

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code100 : code (100 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 100 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits100/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod100 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 100 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[100]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 100

private def fastDigits101 : ℕ := 200922529036969985443431336179965652858079297559069988278136852711450986213207234386103270636336028569699559731453162584727880531606682394183317261609937576478105542266944020826077803352744604538335842552758140137806727272179190952948129290201802110757047293076712956428693015789952878561996944104198134997859000055904324144623967248593810780

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code101 : code (101 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 101 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits101/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod101 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 101 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[101]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 101

private def fastDigits102 : ℕ := 2325019718136915772980251506536796635419343491180405545674175482505303087526146603447075697400696131790670579754693944483982586182333224847228253755672195038596530309485332637612830877686612428841667059483073072942725783890796831437548219774687035687034868031655368411666544122273854134148319379396531334999678537667446870865673122111771165823

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code102 : code (102 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 102 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits102/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod102 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 102 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[102]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 102

private def fastDigits103 : ℕ := 2016396192836187973493565534868841984900903439321529566586639269983484125059977879195880480580510267534846784574875964762260569403689529854410769887381722594881798539232599311375850069969750504689444823508447730602470585121726618367334202176040352347907333205966833611323439921217059277629545656465333117426205422146033532183716754204446803857

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code103 : code (103 : Fin 114)=PackedProduct.packNat (base 114)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 103 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits103/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod103 : rowCheck (1 : Matrix (Fin 114) (Fin 114) (ZMod 1009)) V code 103 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 114) 114
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[103]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 103

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part2
