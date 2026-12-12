import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16FastLayout
import ResearchVerification.Friedland.SquareH2.ReducedFactorLookupTransport
import ResearchVerification.Friedland.SquareH2.PackedChunkedRows1009
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4PackedData

/-! Same retained matrix, re-encoded once. Every row equality still
checks the original coefficient expression in bounded coordinate groups. -/
namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
open Matrix PackedRectangular1009
open EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

private def fastYRows : Array ℕ := #[
981624148596630941791838466570259586854215245475,
335670120356060936387587757959088949751999320635,
463810884201094496519588929432617357467166837063,
900102235891660384742046600404160995059266352478,
171327520058328834987677193619954890634563876216,
781798755191085936184786362932010896986169464580,
694898684297088918714762669272640696203814457024,
933618500255964469268787848648378953989879287035,
975787683182465371243494326472762684155818073636,
821907423465761447290748454780650954828009642626,
846523629809653695898503568042419466503099195453,
611436857557110511575686690237900350349986995758,
574956092253803524728806847893175249830154488878,
1100069006607466635501703874052254196688608567378,
538123765739570976245229004905516161458273988601,
450884180657393012135553754690824110025369647598,
33436894995256216641880711690799936860822846346,
797547535947095685660885871372700404803849255567,
981376946274998935344667552938023010824669967645,
182742270688168328683966559431384521614499257550,
323591193520233307956583225664428063043724260747,
626915138973839582269003679071485150195709274141,
666775034334838130148766811650463876512387425899,
272981541282500295823404276353326971991356023019,
249899240518621922932941088042487095681394275108,
294427424510497390418590917986333272256458542274,
779996699033767591726440275852980821072837350600,
926226402418122593283765986906139362682662998852,
890855456473178523086668565782728171744848519597,
1075839528991153166250953706914159358342486112709,
308018098369347314353125772705374998539653056954,
264659583620183751854879846814039400965420721748,
578015653295279659219341867051587962744939076035,
739237879379520483489221788409236364371873559908,
227710634250390256123953108765586709712482853291,
873641427266059218496209158181593238923731383160,
208031201674832990442156183559126765168675980091,
609549178015291009549248259782634783064478234298,
68130364875897077385930377375229320727664989976,
1089659737686233798147973969799755399845011932066,
120248318660678458586044241592461292262684454003,
918937988724950866644943266034509925834267418334,
898134713898898655643568799293170336451941712430,
966602495263780090414618084425211263255155558922,
961509891827888791126134357590835930614371180677,
640399630621115526778889950222046695017362013964,
1111245021130505759540451816867806055391329698881,
881937157753873599979736105877403516965407115115,
779446196507637266784647878582348777188353036863,
511745158730917540499802617792538211578257025860,
483617290655830735219799031163480682011651944086,
1,
1009,
1018081,
1027243729,
1036488922561,
1045817322864049,
1055229678769825441,
1064726745878753869969,
1074309286591662654798721,
1083978070170987618691909489,
1093733872802526507260136674401,
1103577477657749245825477904470609,
1113509674956668989037907205610844481
]
private def fastZRows : Array ℕ := #[
505628973061923533023825278043342698370978899547,
34704292437358652733528963093072805863646374910,
277497907895173168719070691915849186450966521607,
439942660276035942331324930849104446162983649992,
37558756269575917974394289136180902622327661298,
838731275090745016204588681151661694907004992691,
1116278681398064313326716451797294825374401668246,
337730341613072039327322314423613363774947231926,
383065213038443117515488847860181934309078578482,
34324081133432233505040024459239632301923452354,
913500356081358160559323818240414313891117651275,
183411431696619099605285998113268370279160739641,
648248360235656048229835567824887554076667873847,
432286208987547411715148091498660188453903897717,
399159118156984058900925481405220347347205107665,
807435874412880435412648006288706853669896067469,
721017698686199207217081449106671524306462988380,
942328962409500852438837460136101504078273998853,
729473971058790372458646752948463613676048949691,
872870353853829043464459798104290078717805670931,
415487636064010327680603490580931047237867610740,
570703307676449982100120869473791319385238555545,
141180116084902425885789414529583028486645574727,
244607814301102244054474166786550704779096859832,
1031899318515556677017435099216286477925642298277,
761566220191380189561495683963229993693911387113,
116339024630110876332018680651463246685711620800,
1067692714815497325005574888883573303784980309514,
1030290880705685301203614176786241659207285495670,
634969695047395092224173000345113387255179862452,
453286432374703672599293479371968880813264680958,
525270739110247880516337080855863781625042539053,
882676395665501249966197534554397415087050039398,
1058095487684171254589418986825142121851422252260,
108968573819454607876365237108352693514484647448,
870123586904662214333984664269719672777692191997,
366589490214734345811587287057287152730898454441,
187474108773736965374828706062696019736105941678,
987144881343353387420817480974341881992314627657,
867363625137163686506323374617604163536348313858,
792620196627075702319889834320248366117775476406,
23307589364715800257555594099164674913772848761,
719384875371752774401803056848278719678401716192,
516593327756359889272049100608974764725064280968,
466004617981073924400884923708587898705372361063,
74604130354775973121144624549853676318322296340,
95072919408939124966133507392507707256633058130,
501384045061973626808231467538440701964811264943,
818388122777913313447624210618534095879300546917,
861108294548554622717977049529659506537432175910,
572074672104981244462482159539743669154385506561,
1,
1009,
1018081,
1027243729,
1036488922561,
1045817322864049,
1055229678769825441,
1064726745878753869969,
1074309286591662654798721,
1083978070170987618691909489,
1093733872802526507260136674401,
1103577477657749245825477904470609,
1113509674956668989037907205610844481
]
private def fastY : Fin 64 → Fin 16 → ℤ := packedFactor fastYRows
private def fastZ : Fin 64 → Fin 16 → ℤ := packedFactor fastZRows
private def fastData : ReducedData :=
  ⟨⟨rx_0,sx_0,#[],#[],columns_0,pivots_0⟩,own_0,coords_0⟩

def fastA : Matrix (Fin 102) (Fin 102) ℤ :=
  fastMinor literalLayout fastData 4 (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

private theorem ySize0_1 : (yy_0).size=128 := by
  decide +kernel

private theorem ySize1_1 : (yy_128).size=128 := by
  decide +kernel

private theorem ySize2_1 : (yy_256).size=128 := by
  decide +kernel

private theorem ySize3_1 : (yy_384).size=128 := by
  decide +kernel

private theorem ySize4_1 : (yy_512).size=128 := by
  decide +kernel

private theorem ySize5_1 : (yy_640).size=128 := by
  decide +kernel

private theorem ySize6_1 : (yy_768).size=128 := by
  decide +kernel

private theorem ySize7_1 : (yy_896).size=128 := by
  decide +kernel

private theorem ySize0_2 : ((yy_0 ++ yy_128)).size=256 := by
  simp only [Array.size_append,ySize0_1,ySize1_1]

private theorem ySize2_2 : ((yy_256 ++ yy_384)).size=256 := by
  simp only [Array.size_append,ySize2_1,ySize3_1]

private theorem ySize4_2 : ((yy_512 ++ yy_640)).size=256 := by
  simp only [Array.size_append,ySize4_1,ySize5_1]

private theorem ySize6_2 : ((yy_768 ++ yy_896)).size=256 := by
  simp only [Array.size_append,ySize6_1,ySize7_1]

private theorem ySize0_4 : (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384))).size=512 := by
  simp only [Array.size_append,ySize0_2,ySize2_2]

private theorem ySize4_4 : (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))).size=512 := by
  simp only [Array.size_append,ySize4_2,ySize6_2]

private theorem ySize0_8 : ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))).size=1024 := by
  simp only [Array.size_append,ySize0_4,ySize4_4]

private theorem yLookup0 (i : ℕ) (hi : i < 128) :
    (d4.factors.yy)[i]? = yy_0[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_0 ++ yy_128))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_2]; omega)
    _ = (yy_0)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_1]; omega)

private def yLocalRows0 : Array ℕ := #[981624148596630941791838466570259586854215245475,335670120356060936387587757959088949751999320635,463810884201094496519588929432617357467166837063,900102235891660384742046600404160995059266352478,171327520058328834987677193619954890634563876216,781798755191085936184786362932010896986169464580,694898684297088918714762669272640696203814457024,933618500255964469268787848648378953989879287035]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat0 :
    yy_0 = flat (packedFactor yLocalRows0 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow0 (u : Fin 8) :
    yLocalRows0[u.val]?.getD 0 = fastYRows[0+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk0 (u : Fin 8) :
    ∀ j : Fin 16, (yy_0[16*u.val+j.val]?.getD 0) =
      fastY ⟨0+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_0 16 u.val j.val = _
  rw [yLocalFlat0, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow0 u)

private theorem yLookup1 (i : ℕ) (hi : i < 128) :
    (d4.factors.yy)[128+i]? = yy_128[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[128+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_0 ++ yy_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_2]; omega)
    _ = (yy_128)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_1 (by omega) (by omega)

private def yLocalRows1 : Array ℕ := #[975787683182465371243494326472762684155818073636,821907423465761447290748454780650954828009642626,846523629809653695898503568042419466503099195453,611436857557110511575686690237900350349986995758,574956092253803524728806847893175249830154488878,1100069006607466635501703874052254196688608567378,538123765739570976245229004905516161458273988601,450884180657393012135553754690824110025369647598]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat1 :
    yy_128 = flat (packedFactor yLocalRows1 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow1 (u : Fin 8) :
    yLocalRows1[u.val]?.getD 0 = fastYRows[8+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk1 (u : Fin 8) :
    ∀ j : Fin 16, (yy_128[16*u.val+j.val]?.getD 0) =
      fastY ⟨8+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_128 16 u.val j.val = _
  rw [yLocalFlat1, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow1 u)

private theorem yLookup2 (i : ℕ) (hi : i < 128) :
    (d4.factors.yy)[256+i]? = yy_256[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[256+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_2 (by omega) (by omega)
    _ = (yy_256)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize2_1]; omega)

private def yLocalRows2 : Array ℕ := #[33436894995256216641880711690799936860822846346,797547535947095685660885871372700404803849255567,981376946274998935344667552938023010824669967645,182742270688168328683966559431384521614499257550,323591193520233307956583225664428063043724260747,626915138973839582269003679071485150195709274141,666775034334838130148766811650463876512387425899,272981541282500295823404276353326971991356023019]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat2 :
    yy_256 = flat (packedFactor yLocalRows2 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow2 (u : Fin 8) :
    yLocalRows2[u.val]?.getD 0 = fastYRows[16+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk2 (u : Fin 8) :
    ∀ j : Fin 16, (yy_256[16*u.val+j.val]?.getD 0) =
      fastY ⟨16+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_256 16 u.val j.val = _
  rw [yLocalFlat2, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow2 u)

private theorem yLookup3 (i : ℕ) (hi : i < 128) :
    (d4.factors.yy)[384+i]? = yy_384[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[384+i]? = (((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [ySize0_4]; omega)
    _ = ((yy_256 ++ yy_384))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_2 (by omega) (by omega)
    _ = (yy_384)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize2_1 (by omega) (by omega)

private def yLocalRows3 : Array ℕ := #[249899240518621922932941088042487095681394275108,294427424510497390418590917986333272256458542274,779996699033767591726440275852980821072837350600,926226402418122593283765986906139362682662998852,890855456473178523086668565782728171744848519597,1075839528991153166250953706914159358342486112709,308018098369347314353125772705374998539653056954,264659583620183751854879846814039400965420721748]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat3 :
    yy_384 = flat (packedFactor yLocalRows3 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow3 (u : Fin 8) :
    yLocalRows3[u.val]?.getD 0 = fastYRows[24+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk3 (u : Fin 8) :
    ∀ j : Fin 16, (yy_384[16*u.val+j.val]?.getD 0) =
      fastY ⟨24+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_384 16 u.val j.val = _
  rw [yLocalFlat3, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow3 u)

private theorem yLookup4 (i : ℕ) (hi : i < 128) :
    (d4.factors.yy)[512+i]? = yy_512[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[512+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_512 ++ yy_640))[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_512)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_1]; omega)

private def yLocalRows4 : Array ℕ := #[578015653295279659219341867051587962744939076035,739237879379520483489221788409236364371873559908,227710634250390256123953108765586709712482853291,873641427266059218496209158181593238923731383160,208031201674832990442156183559126765168675980091,609549178015291009549248259782634783064478234298,68130364875897077385930377375229320727664989976,1089659737686233798147973969799755399845011932066]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat4 :
    yy_512 = flat (packedFactor yLocalRows4 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow4 (u : Fin 8) :
    yLocalRows4[u.val]?.getD 0 = fastYRows[32+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk4 (u : Fin 8) :
    ∀ j : Fin 16, (yy_512[16*u.val+j.val]?.getD 0) =
      fastY ⟨32+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_512 16 u.val j.val = _
  rw [yLocalFlat4, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow4 u)

private theorem yLookup5 (i : ℕ) (hi : i < 128) :
    (d4.factors.yy)[640+i]? = yy_640[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[640+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_512 ++ yy_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [ySize4_2]; omega)
    _ = (yy_640)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_1 (by omega) (by omega)

private def yLocalRows5 : Array ℕ := #[120248318660678458586044241592461292262684454003,918937988724950866644943266034509925834267418334,898134713898898655643568799293170336451941712430,966602495263780090414618084425211263255155558922,961509891827888791126134357590835930614371180677,640399630621115526778889950222046695017362013964,1111245021130505759540451816867806055391329698881,881937157753873599979736105877403516965407115115]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat5 :
    yy_640 = flat (packedFactor yLocalRows5 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow5 (u : Fin 8) :
    yLocalRows5[u.val]?.getD 0 = fastYRows[40+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk5 (u : Fin 8) :
    ∀ j : Fin 16, (yy_640[16*u.val+j.val]?.getD 0) =
      fastY ⟨40+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_640 16 u.val j.val = _
  rw [yLocalFlat5, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow5 u)

private theorem yLookup6 (i : ℕ) (hi : i < 128) :
    (d4.factors.yy)[768+i]? = yy_768[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[768+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[256+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_768 ++ yy_896))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_2 (by omega) (by omega)
    _ = (yy_768)[i]? := by
      exact Array.getElem?_append_left (by rw [ySize6_1]; omega)

private def yLocalRows6 : Array ℕ := #[779446196507637266784647878582348777188353036863,511745158730917540499802617792538211578257025860,483617290655830735219799031163480682011651944086,1,1009,1018081,1027243729,1036488922561]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat6 :
    yy_768 = flat (packedFactor yLocalRows6 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow6 (u : Fin 8) :
    yLocalRows6[u.val]?.getD 0 = fastYRows[48+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk6 (u : Fin 8) :
    ∀ j : Fin 16, (yy_768[16*u.val+j.val]?.getD 0) =
      fastY ⟨48+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_768 16 u.val j.val = _
  rw [yLocalFlat6, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow6 u)

private theorem yLookup7 (i : ℕ) (hi : i < 128) :
    (d4.factors.yy)[896+i]? = yy_896[i]? := by
  change ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = _
  calc
    ((((yy_0 ++ yy_128) ++ (yy_256 ++ yy_384)) ++ ((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896))))[896+i]? = (((yy_512 ++ yy_640) ++ (yy_768 ++ yy_896)))[384+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize0_4 (by omega) (by omega)
    _ = ((yy_768 ++ yy_896))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize4_2 (by omega) (by omega)
    _ = (yy_896)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ ySize6_1 (by omega) (by omega)

private def yLocalRows7 : Array ℕ := #[1045817322864049,1055229678769825441,1064726745878753869969,1074309286591662654798721,1083978070170987618691909489,1093733872802526507260136674401,1103577477657749245825477904470609,1113509674956668989037907205610844481]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalFlat7 :
    yy_896 = flat (packedFactor yLocalRows7 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem yLocalRow7 (u : Fin 8) :
    yLocalRows7[u.val]?.getD 0 = fastYRows[56+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem yChunk7 (u : Fin 8) :
    ∀ j : Fin 16, (yy_896[16*u.val+j.val]?.getD 0) =
      fastY ⟨56+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt yy_896 16 u.val j.val = _
  rw [yLocalFlat7, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (yLocalRow7 u)

private theorem yGrouped (b u : Fin 8) (j : Fin 16) :
    valueAt d4.factors.yy 16 (8*b.val+u.val) j.val =
      fastY ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j := by
  have hi : 16*u.val+j.val < 128 := by
    have hu := u.isLt
    have hj := j.isLt
    omega
  fin_cases b
  · calc
      _ = (yy_0[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.yy)[(8*0+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*0+u.val)*16+j.val=0+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup0 (16*u.val+j.val) hi)
      _ = _ := yChunk0 u j
  · calc
      _ = (yy_128[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.yy)[(8*1+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*1+u.val)*16+j.val=128+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup1 (16*u.val+j.val) hi)
      _ = _ := yChunk1 u j
  · calc
      _ = (yy_256[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.yy)[(8*2+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*2+u.val)*16+j.val=256+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup2 (16*u.val+j.val) hi)
      _ = _ := yChunk2 u j
  · calc
      _ = (yy_384[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.yy)[(8*3+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*3+u.val)*16+j.val=384+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup3 (16*u.val+j.val) hi)
      _ = _ := yChunk3 u j
  · calc
      _ = (yy_512[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.yy)[(8*4+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*4+u.val)*16+j.val=512+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup4 (16*u.val+j.val) hi)
      _ = _ := yChunk4 u j
  · calc
      _ = (yy_640[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.yy)[(8*5+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*5+u.val)*16+j.val=640+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup5 (16*u.val+j.val) hi)
      _ = _ := yChunk5 u j
  · calc
      _ = (yy_768[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.yy)[(8*6+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*6+u.val)*16+j.val=768+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup6 (16*u.val+j.val) hi)
      _ = _ := yChunk6 u j
  · calc
      _ = (yy_896[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.yy)[(8*7+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*7+u.val)*16+j.val=896+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (yLookup7 (16*u.val+j.val) hi)
      _ = _ := yChunk7 u j

private theorem yFlat : flat fastY=d4.factors.yy := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact ySize0_8
  · intro t j
    let b : Fin 8 := ⟨t.val/8,by have ht := t.isLt; omega⟩
    let u : Fin 8 := ⟨t.val%8,Nat.mod_lt _ (by decide)⟩
    have he : 8*b.val+u.val=t.val := by
      change 8*(t.val/8)+t.val%8=t.val
      exact Nat.div_add_mod t.val 8
    calc
      valueAt d4.factors.yy 16 t.val j.val =
          valueAt d4.factors.yy 16 (8*b.val+u.val) j.val :=
        congrArg (fun n : ℕ => valueAt d4.factors.yy 16 n j.val) he.symm
      _ = fastY ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j :=
        yGrouped b u j
      _ = fastY t j := congrArg (fun t' : Fin 64 => fastY t' j) (Fin.ext he)

private theorem zSize0_1 : (zz_0).size=128 := by
  decide +kernel

private theorem zSize1_1 : (zz_128).size=128 := by
  decide +kernel

private theorem zSize2_1 : (zz_256).size=128 := by
  decide +kernel

private theorem zSize3_1 : (zz_384).size=128 := by
  decide +kernel

private theorem zSize4_1 : (zz_512).size=128 := by
  decide +kernel

private theorem zSize5_1 : (zz_640).size=128 := by
  decide +kernel

private theorem zSize6_1 : (zz_768).size=128 := by
  decide +kernel

private theorem zSize7_1 : (zz_896).size=128 := by
  decide +kernel

private theorem zSize0_2 : ((zz_0 ++ zz_128)).size=256 := by
  simp only [Array.size_append,zSize0_1,zSize1_1]

private theorem zSize2_2 : ((zz_256 ++ zz_384)).size=256 := by
  simp only [Array.size_append,zSize2_1,zSize3_1]

private theorem zSize4_2 : ((zz_512 ++ zz_640)).size=256 := by
  simp only [Array.size_append,zSize4_1,zSize5_1]

private theorem zSize6_2 : ((zz_768 ++ zz_896)).size=256 := by
  simp only [Array.size_append,zSize6_1,zSize7_1]

private theorem zSize0_4 : (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384))).size=512 := by
  simp only [Array.size_append,zSize0_2,zSize2_2]

private theorem zSize4_4 : (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))).size=512 := by
  simp only [Array.size_append,zSize4_2,zSize6_2]

private theorem zSize0_8 : ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))).size=1024 := by
  simp only [Array.size_append,zSize0_4,zSize4_4]

private theorem zLookup0 (i : ℕ) (hi : i < 128) :
    (d4.factors.zz)[i]? = zz_0[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_0 ++ zz_128))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_2]; omega)
    _ = (zz_0)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_1]; omega)

private def zLocalRows0 : Array ℕ := #[505628973061923533023825278043342698370978899547,34704292437358652733528963093072805863646374910,277497907895173168719070691915849186450966521607,439942660276035942331324930849104446162983649992,37558756269575917974394289136180902622327661298,838731275090745016204588681151661694907004992691,1116278681398064313326716451797294825374401668246,337730341613072039327322314423613363774947231926]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat0 :
    zz_0 = flat (packedFactor zLocalRows0 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow0 (u : Fin 8) :
    zLocalRows0[u.val]?.getD 0 = fastZRows[0+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk0 (u : Fin 8) :
    ∀ j : Fin 16, (zz_0[16*u.val+j.val]?.getD 0) =
      fastZ ⟨0+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_0 16 u.val j.val = _
  rw [zLocalFlat0, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow0 u)

private theorem zLookup1 (i : ℕ) (hi : i < 128) :
    (d4.factors.zz)[128+i]? = zz_128[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[128+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_0 ++ zz_128))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_2]; omega)
    _ = (zz_128)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_1 (by omega) (by omega)

private def zLocalRows1 : Array ℕ := #[383065213038443117515488847860181934309078578482,34324081133432233505040024459239632301923452354,913500356081358160559323818240414313891117651275,183411431696619099605285998113268370279160739641,648248360235656048229835567824887554076667873847,432286208987547411715148091498660188453903897717,399159118156984058900925481405220347347205107665,807435874412880435412648006288706853669896067469]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat1 :
    zz_128 = flat (packedFactor zLocalRows1 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow1 (u : Fin 8) :
    zLocalRows1[u.val]?.getD 0 = fastZRows[8+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk1 (u : Fin 8) :
    ∀ j : Fin 16, (zz_128[16*u.val+j.val]?.getD 0) =
      fastZ ⟨8+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_128 16 u.val j.val = _
  rw [zLocalFlat1, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow1 u)

private theorem zLookup2 (i : ℕ) (hi : i < 128) :
    (d4.factors.zz)[256+i]? = zz_256[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[256+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[256+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_2 (by omega) (by omega)
    _ = (zz_256)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize2_1]; omega)

private def zLocalRows2 : Array ℕ := #[721017698686199207217081449106671524306462988380,942328962409500852438837460136101504078273998853,729473971058790372458646752948463613676048949691,872870353853829043464459798104290078717805670931,415487636064010327680603490580931047237867610740,570703307676449982100120869473791319385238555545,141180116084902425885789414529583028486645574727,244607814301102244054474166786550704779096859832]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat2 :
    zz_256 = flat (packedFactor zLocalRows2 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow2 (u : Fin 8) :
    zLocalRows2[u.val]?.getD 0 = fastZRows[16+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk2 (u : Fin 8) :
    ∀ j : Fin 16, (zz_256[16*u.val+j.val]?.getD 0) =
      fastZ ⟨16+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_256 16 u.val j.val = _
  rw [zLocalFlat2, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow2 u)

private theorem zLookup3 (i : ℕ) (hi : i < 128) :
    (d4.factors.zz)[384+i]? = zz_384[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[384+i]? = (((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)))[384+i]? := by
      exact Array.getElem?_append_left (by rw [zSize0_4]; omega)
    _ = ((zz_256 ++ zz_384))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_2 (by omega) (by omega)
    _ = (zz_384)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize2_1 (by omega) (by omega)

private def zLocalRows3 : Array ℕ := #[1031899318515556677017435099216286477925642298277,761566220191380189561495683963229993693911387113,116339024630110876332018680651463246685711620800,1067692714815497325005574888883573303784980309514,1030290880705685301203614176786241659207285495670,634969695047395092224173000345113387255179862452,453286432374703672599293479371968880813264680958,525270739110247880516337080855863781625042539053]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat3 :
    zz_384 = flat (packedFactor zLocalRows3 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow3 (u : Fin 8) :
    zLocalRows3[u.val]?.getD 0 = fastZRows[24+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk3 (u : Fin 8) :
    ∀ j : Fin 16, (zz_384[16*u.val+j.val]?.getD 0) =
      fastZ ⟨24+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_384 16 u.val j.val = _
  rw [zLocalFlat3, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow3 u)

private theorem zLookup4 (i : ℕ) (hi : i < 128) :
    (d4.factors.zz)[512+i]? = zz_512[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[512+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_512 ++ zz_640))[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_512)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_1]; omega)

private def zLocalRows4 : Array ℕ := #[882676395665501249966197534554397415087050039398,1058095487684171254589418986825142121851422252260,108968573819454607876365237108352693514484647448,870123586904662214333984664269719672777692191997,366589490214734345811587287057287152730898454441,187474108773736965374828706062696019736105941678,987144881343353387420817480974341881992314627657,867363625137163686506323374617604163536348313858]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat4 :
    zz_512 = flat (packedFactor zLocalRows4 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow4 (u : Fin 8) :
    zLocalRows4[u.val]?.getD 0 = fastZRows[32+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk4 (u : Fin 8) :
    ∀ j : Fin 16, (zz_512[16*u.val+j.val]?.getD 0) =
      fastZ ⟨32+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_512 16 u.val j.val = _
  rw [zLocalFlat4, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow4 u)

private theorem zLookup5 (i : ℕ) (hi : i < 128) :
    (d4.factors.zz)[640+i]? = zz_640[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[640+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_512 ++ zz_640))[128+i]? := by
      exact Array.getElem?_append_left (by rw [zSize4_2]; omega)
    _ = (zz_640)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_1 (by omega) (by omega)

private def zLocalRows5 : Array ℕ := #[792620196627075702319889834320248366117775476406,23307589364715800257555594099164674913772848761,719384875371752774401803056848278719678401716192,516593327756359889272049100608974764725064280968,466004617981073924400884923708587898705372361063,74604130354775973121144624549853676318322296340,95072919408939124966133507392507707256633058130,501384045061973626808231467538440701964811264943]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat5 :
    zz_640 = flat (packedFactor zLocalRows5 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow5 (u : Fin 8) :
    zLocalRows5[u.val]?.getD 0 = fastZRows[40+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk5 (u : Fin 8) :
    ∀ j : Fin 16, (zz_640[16*u.val+j.val]?.getD 0) =
      fastZ ⟨40+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_640 16 u.val j.val = _
  rw [zLocalFlat5, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow5 u)

private theorem zLookup6 (i : ℕ) (hi : i < 128) :
    (d4.factors.zz)[768+i]? = zz_768[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[768+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[256+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_768 ++ zz_896))[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_2 (by omega) (by omega)
    _ = (zz_768)[i]? := by
      exact Array.getElem?_append_left (by rw [zSize6_1]; omega)

private def zLocalRows6 : Array ℕ := #[818388122777913313447624210618534095879300546917,861108294548554622717977049529659506537432175910,572074672104981244462482159539743669154385506561,1,1009,1018081,1027243729,1036488922561]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat6 :
    zz_768 = flat (packedFactor zLocalRows6 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow6 (u : Fin 8) :
    zLocalRows6[u.val]?.getD 0 = fastZRows[48+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk6 (u : Fin 8) :
    ∀ j : Fin 16, (zz_768[16*u.val+j.val]?.getD 0) =
      fastZ ⟨48+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_768 16 u.val j.val = _
  rw [zLocalFlat6, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow6 u)

private theorem zLookup7 (i : ℕ) (hi : i < 128) :
    (d4.factors.zz)[896+i]? = zz_896[i]? := by
  change ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = _
  calc
    ((((zz_0 ++ zz_128) ++ (zz_256 ++ zz_384)) ++ ((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896))))[896+i]? = (((zz_512 ++ zz_640) ++ (zz_768 ++ zz_896)))[384+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize0_4 (by omega) (by omega)
    _ = ((zz_768 ++ zz_896))[128+i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize4_2 (by omega) (by omega)
    _ = (zz_896)[i]? := by
      exact ReducedFactorLookupTransport.append_right_at _ _ _ _ _ zSize6_1 (by omega) (by omega)

private def zLocalRows7 : Array ℕ := #[1045817322864049,1055229678769825441,1064726745878753869969,1074309286591662654798721,1083978070170987618691909489,1093733872802526507260136674401,1103577477657749245825477904470609,1113509674956668989037907205610844481]

-- The original 128 coefficients are checked as one bounded array.
-- The global packed array is consulted only for eight row codes.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalFlat7 :
    zz_896 = flat (packedFactor zLocalRows7 : Fin 8 → Fin 16 → ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zLocalRow7 (u : Fin 8) :
    zLocalRows7[u.val]?.getD 0 = fastZRows[56+u.val]?.getD 0 := by
  fin_cases u <;> decide +kernel

private theorem zChunk7 (u : Fin 8) :
    ∀ j : Fin 16, (zz_896[16*u.val+j.val]?.getD 0) =
      fastZ ⟨56+u.val,by have hu := u.isLt; omega⟩ j := by
  intro j
  change valueAt zz_896 16 u.val j.val = _
  rw [zLocalFlat7, valueAt_flat]
  exact congrArg (fun n : ℕ => (((n / 1009^j.val) % 1009 : ℕ) : ℤ))
    (zLocalRow7 u)

private theorem zGrouped (b u : Fin 8) (j : Fin 16) :
    valueAt d4.factors.zz 16 (8*b.val+u.val) j.val =
      fastZ ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j := by
  have hi : 16*u.val+j.val < 128 := by
    have hu := u.isLt
    have hj := j.isLt
    omega
  fin_cases b
  · calc
      _ = (zz_0[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.zz)[(8*0+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*0+u.val)*16+j.val=0+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup0 (16*u.val+j.val) hi)
      _ = _ := zChunk0 u j
  · calc
      _ = (zz_128[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.zz)[(8*1+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*1+u.val)*16+j.val=128+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup1 (16*u.val+j.val) hi)
      _ = _ := zChunk1 u j
  · calc
      _ = (zz_256[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.zz)[(8*2+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*2+u.val)*16+j.val=256+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup2 (16*u.val+j.val) hi)
      _ = _ := zChunk2 u j
  · calc
      _ = (zz_384[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.zz)[(8*3+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*3+u.val)*16+j.val=384+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup3 (16*u.val+j.val) hi)
      _ = _ := zChunk3 u j
  · calc
      _ = (zz_512[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.zz)[(8*4+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*4+u.val)*16+j.val=512+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup4 (16*u.val+j.val) hi)
      _ = _ := zChunk4 u j
  · calc
      _ = (zz_640[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.zz)[(8*5+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*5+u.val)*16+j.val=640+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup5 (16*u.val+j.val) hi)
      _ = _ := zChunk5 u j
  · calc
      _ = (zz_768[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.zz)[(8*6+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*6+u.val)*16+j.val=768+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup6 (16*u.val+j.val) hi)
      _ = _ := zChunk6 u j
  · calc
      _ = (zz_896[16*u.val+j.val]?.getD 0) := by
        change ((d4.factors.zz)[(8*7+u.val)*16+j.val]?.getD 0) = _
        rw [show (8*7+u.val)*16+j.val=896+(16*u.val+j.val) by omega]
        exact congrArg (fun z : Option ℤ => z.getD 0) (zLookup7 (16*u.val+j.val) hi)
      _ = _ := zChunk7 u j

private theorem zFlat : flat fastZ=d4.factors.zz := by
  apply ReducedFactorLookupTransport.flat_eq_of_valueAt
  · exact zSize0_8
  · intro t j
    let b : Fin 8 := ⟨t.val/8,by have ht := t.isLt; omega⟩
    let u : Fin 8 := ⟨t.val%8,Nat.mod_lt _ (by decide)⟩
    have he : 8*b.val+u.val=t.val := by
      change 8*(t.val/8)+t.val%8=t.val
      exact Nat.div_add_mod t.val 8
    calc
      valueAt d4.factors.zz 16 t.val j.val =
          valueAt d4.factors.zz 16 (8*b.val+u.val) j.val :=
        congrArg (fun n : ℕ => valueAt d4.factors.zz 16 n j.val) he.symm
      _ = fastZ ⟨8*b.val+u.val,by have hb := b.isLt; have hu := u.isLt; omega⟩ j :=
        zGrouped b u j
      _ = fastZ t j := congrArg (fun t' : Fin 64 => fastZ t' j) (Fin.ext he)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastA_eq : A=fastA := by
  have hy : flat fastY=d4.factors.yy := yFlat
  have hz : flat fastZ=d4.factors.zz := zFlat
  have hd : withFactors fastData fastY fastZ=d4 := by
    change withFactors d4 fastY fastZ=d4
    exact withFactors_eq d4 fastY fastZ hy hz
  unfold A
  rw [layout_eq]
  change EvenReducedCertificate.minor literalLayout d4 4
    (by decide : 0 < 64) (by decide : 0 < 16)=fastA
  rw [← hd]
  exact minor_eq literalLayout fastData 4
    (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

def fastChunk (b : Fin 7) (k : Fin 16) : Fin 102 :=
  ⟨(16*b.val+k.val)%102,Nat.mod_lt _ (by decide)⟩

theorem fastCode_of_chunks (c : ℕ) (f g : Fin 102 → ℕ)
    (hc : c=PackedProduct.packNat (base 102) g)
    (h : ∀ b : Fin 7,∀ k : Fin 16,f (fastChunk b k)=g (fastChunk b k)) :
    c=PackedProduct.packNat (base 102) f := by
  have he : f=g := by
    funext j
    let b : Fin 7 := ⟨j.val/16,by have hj := j.isLt; omega⟩
    let k : Fin 16 := ⟨j.val%16,Nat.mod_lt _ (by decide)⟩
    have H : fastChunk b k=j := by
      apply Fin.ext
      change (16*(j.val/16)+j.val%16)%102=j.val
      rw [Nat.div_add_mod,Nat.mod_eq_of_lt j.isLt]
    simpa only [H] using h b k
  rw [he]
  exact hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastCode_list : List.ofFn code=codes.toList :=
  PackedChunkedRows1009.ofFn_getD 102 codes (by decide +kernel)

#print axioms fastA_eq
#print axioms fastCode_of_chunks
#print axioms fastCode_list
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part4
