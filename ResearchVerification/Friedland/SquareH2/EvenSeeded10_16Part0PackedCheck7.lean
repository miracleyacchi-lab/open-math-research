import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits56 : ℕ := 1229349362202817360187480787651332028870953892658237531035258892480947459172540397857219413842914303666439402648537115872277959323831436997881732476544386889018751829104741884464362202990431494266897125752214487326739460730035727962094319330620957647356457229090484593062812643925138913669425967512477006987285140487428435550621720235907211468474564915031966807987542494581642264354985

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code56 : code (56 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 56 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits56/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod56 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 56 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[56]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 56

private def fastDigits57 : ℕ := 2056192631789333353958446300115079809815359434842288747470277190918771238413360017705949311341090301026339652618046506704264085132860099195008407819089620083294259025510898785890631919494515260185604447889809810913405162430085949147532484913354100201997187197071425857504686153913496834683787531827855380263296928892535534304136913056797297159093727977488240955849541492303993659360059

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code57 : code (57 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 57 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits57/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod57 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 57 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[57]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 57

private def fastDigits58 : ℕ := 1357274358763626396171798032517548198638465693969945725963338276713965258296035583482537058196508859570872321389244063779801338082813131615583848130472251411219400883567086774545634661453764438816767398392999733342232758639542176878793123726179642466926916742806270265109004171843615013476590020817669521340197513906119462970733166323036016836511623443581470106960784421590334350971011

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code58 : code (58 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 58 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits58/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod58 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 58 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[58]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 58

private def fastDigits59 : ℕ := 2234043534377506223760350204903329621003130314007510611301249790579065305973181532205748624549932278463906371204377494837490116310233895765037117926952422353126991955977884655016509265581047464929355122052589614856480291369334390965021372247545684306797104713225768002765423284370843809099206535370742063264718436023815394560750816416574513630279358171561531019094457902470731033957995

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code59 : code (59 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 59 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits59/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod59 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 59 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[59]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 59

private def fastDigits60 : ℕ := 1915784866161091514339886357769568375460443736743525297663644081005900752773524191650439997887243661293310303515948749287971840809755305063039137905147467642082023967898646612586536187821208296215042145819073631793289571574408054718454544069395779641101920561700594518833561836291274961300695345290300891367267534718421347113282409051932613495816424579268710562962027581955941948377298

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code60 : code (60 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 60 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits60/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod60 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 60 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[60]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 60

private def fastDigits61 : ℕ := 1853381125319381059963805646744822149578172593442197887301824972669778353493803468416092522447404527855484517139160517246222568277878522907103585692435995631981084770099396414062076243333816618197250448397354789724252949527696766632766851384831343128669974742683790989840539857537349549858293146420758082645273486919683421802968220627817041812978034645615004502620978903097703687007932

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code61 : code (61 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 61 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits61/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod61 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 61 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[61]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 61

private def fastDigits62 : ℕ := 1968827723154727047632614696577112873751006341011540733249933071720539254403152671883800654277490632482786677660194538420129826597393444136374707635889356288946492591202964934444882876972211411887275717103211081483928006286532334607334090393317827559367449522246934552265255432475646609620812443659039399221389384889727292966508609523746037109130246294215112334544873838503651882294831

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code62 : code (62 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 62 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits62/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod62 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 62 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[62]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 62

private def fastDigits63 : ℕ := 230893903628616545848637089064827449418690960876780682590267310701675069013653923555879197639054331780562944389241272041555808811881081962516699005546200226018807137360752070188145157332998129575388679076892264663001305697180275106621161218302179501513862825783229939565823464110436167806327235796254534023459738606568582586764155076146475652482133439358930036013089499293443522046759

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code63 : code (63 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 63 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits63/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod63 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 63 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[63]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 63

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
