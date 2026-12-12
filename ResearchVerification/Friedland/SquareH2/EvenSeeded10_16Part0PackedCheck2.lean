import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0FastChecks
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009

private def fastDigits16 : ℕ := 1323521297416996518627120151180509706190106293704826544851687400943054767719522084800145922260744402827814686121518792559920869002351352111605341041819166035182577510984929604517511632049907959167932895062819999687687380056401090618180052631621525738373199325792091005059073024665588427753430198698296333771998899417312821176870554698687455691832436146318126200775134059340941121911

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code16 : code (16 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 16 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits16/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod16 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 16 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[16]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 16

private def fastDigits17 : ℕ := 575177133973231438588269815219733804174769242841218545285015103191335298565675148956587777641639813496162916359902999465130306719233086879347466332233637213692495681900497584648416115448439808440644769094643378876571944272643693350672548109166765695954742893605312767312897504401777834510549839112138028988790340966564189161617827021437412037290878606106932895787753420071831225192

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code17 : code (17 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 17 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits17/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod17 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 17 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[17]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 17

private def fastDigits18 : ℕ := 1410108132053253313571279030664034730801750053818673331168205740851660730898705954885172084407494559314251644847191612801213725427606169034939838583190545026634465801560351315177109187595720876366450563729922827748766141587678857631677732180751194613665083642724755339477569341224829185386933128010878182357885877403256829313593081997704261673936852463288984462923248429324136863158

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code18 : code (18 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 18 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits18/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod18 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 18 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[18]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 18

private def fastDigits19 : ℕ := 2764551669625852006352213808469638103662392659600303512064494682040828934207726149511985486005070920043478166490402985781621384120898035183864589034708717247922196088877394670429881498511728702959586841687369553695081882760543930598648135010510493003657084477328464880382346841014709776449243179767427687320707071253236491933430390072507894557600133743806450614107057487170598787299

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code19 : code (19 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 19 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits19/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod19 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 19 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[19]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 19

private def fastDigits20 : ℕ := 624655269652731975568523361316582907867753223354260824189857893586119220024314015482145996647044957986899836273729984286820188335575454900766153134111060933184842254859449302963686338710279799969298120459866600685035325595270818459727645428431129161444924862300256383665528754251660784553842168811080930980471027631856419205888877067985957854466582728022252679298693030375294838931

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code20 : code (20 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 20 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits20/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod20 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 20 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[20]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 20

private def fastDigits21 : ℕ := 367990757676865797352369401589296509638365148547143138796351431371695159138286378317105041173625320927616029616135519967594775605738720993627146618137453904735309484022100568257552182405353110341289720308297828590333524695154108695243496642874033182501352371229970245831459274932295770793493828385005597711208749753998032364229318371200625046489278483757760185672847592293914360042

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code21 : code (21 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 21 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits21/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod21 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 21 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[21]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 21

private def fastDigits22 : ℕ := 2780012955241942169564948619398588498356391467762106817978800983055007775139235121851684263624332828270514550346150572393664104470932780725211481740768352602581004356631791840510128225333524936002439309336792253301280433413071000984236255750610980874476239968213094479257999303339563657095004574687355408294355098580383742728524404402550492702539589384513644888574691361474399511317

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code22 : code (22 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 22 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits22/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod22 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 22 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[22]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 22

private def fastDigits23 : ℕ := 884410130034632156546119850030868226571488782037268713687991647706710725489036597822391877443673372609190180789272491179098113129818027919467295406085491320174806744555187567555481125423183477140686958743729370281295876234571041606379014776081475104498349770979341271470215065988431503617092844866206297373933817248546000722173459027840148894856244242037088002801712678093908786073

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem code23 : code (23 : Fin 128)=PackedProduct.packNat (base 128)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) 23 j).val) := by
  rw [fastA_eq]
  apply fastCode_of_chunks (g := fun j => (fastDigits23/1009^j.val)%1009)
  · decide +kernel
  · intro b
    fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prod23 : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code 23 := by
  unfold rowCheck V
  rw [PackedChunkedRows1009.rowSum_eq vrows code _ codes.toList fastCode_list]
  change (Nat.digitsAppend (base 128) 128
    (PackedChunkedRows1009.dotList 1009 codes.toList (vrows[23]?.getD 0))).map (fun x => x%1009)=_
  packed_row_close1009 vrows, codes, 23

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
