import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
open Matrix PackedRectangular1009

private def fastDigits80 : ℕ := 2750419584302521463521100686902054524916651838393354342739620183361984949601630642480459363045275703532225312935983071449233481347537586563702541828129400923381892449071519939854014972567390206746909478541675778343298001736414387025063074478259883299803863574781701233803715430231364522529165658158119821730521133928099873652190137595952752869148714283911998590

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code80 : code (80 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 80 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits80/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod80 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 80 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[80]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 80

private def fastDigits81 : ℕ := 2608106601050314676804953137933722787831717879704927409639492891957605139893573254950130507988444255596551534587709943928643710827346797135386355322181160071316729249442844042768952251069694897864856480795377360769620608235758501501742435839937288671518941014328975244152203530963140129042763204510849098969476203391190149090785088494905847033723903981433616299

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code81 : code (81 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 81 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits81/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod81 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 81 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[81]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 81

private def fastDigits82 : ℕ := 2512262218327935579066478726329794946128166167333564001493197234616785615354002033115044073938669822364673765010783771030813273053567411036338786670938072504292587993499056263274384191635365103910029240994871476889749089576130675451965127567819691743827104555668027701871223425865505139000391258895309586366586998028540501866315302274176856379669877789660115113

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code82 : code (82 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 82 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits82/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod82 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 82 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[82]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 82

private def fastDigits83 : ℕ := 2390281696907604992574369654541442606348653042514388191050855312967158330733273704932178779915172491256998171252213795285159483870531663666219984275215944568488976754054542985931761669248087732655317418430835196096836231056717360449601751973624517781336267384436185359365158605214981443386699913108392483431218920454628917823965971085706392960043291655303980358

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code83 : code (83 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 83 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits83/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod83 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 83 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[83]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 83

private def fastDigits84 : ℕ := 2918872066814413078009353767847697328579949516170736555791058578392683015629712225589041220499450631763666092942237889866882427116146208419144099363213794313563497051396417458005144139980334861721912029978689977294953939473550790944808768099267012339341441054125144490916925331084548646059249967517558918059071414519950578843970222265518238918461583307244087844

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code84 : code (84 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 84 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits84/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod84 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 84 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[84]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 84

private def fastDigits85 : ℕ := 113270033751048229289636316329859873076064728380730723768776559341074454009334988318144457698474980570439805046833766274463451863774936832825646574121343377783835411576144410555129103629058644711567866380120849244103638886611851488715578712496047747808006127233240010595153824885086409579158495742160808922636088269120952264714591381964768439883685234208284219

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code85 : code (85 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 85 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits85/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod85 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 85 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[85]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 85

private def fastDigits86 : ℕ := 1004906978979884788030004977822900583745163612288026893024399714919630294343203246539941090129423885382059329357172847709565022201654474453748965283777727786494846972846782030855535127031690632918754098924067137221262531912440948702822269470809987497061973782643639587884204517176419989444896208181977430367828513366205876514429240319503794114058916945405742181

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code86 : code (86 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 86 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits86/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod86 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 86 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[86]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 86

private def fastDigits87 : ℕ := 978765847942508571519746873140587437122351553387529804996518808688669655746050010326300023397059911325498457261525732466619705865225224773712658201806608425037271906017250437249426618842534864316271575751357471776125614125991627247534947484761617027879204067304362652325584793295915080768685220762554405465233644088627839638259890945950826744329265216186929809

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code87 : code (87 : Fin 120)=PackedProduct.packNat (base 120)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 87 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits87/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod87 : rowCheck (1 : Matrix (Fin 120) (Fin 120) (ZMod 1009)) V code 87 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 120) 120
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[87]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 87

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part1
