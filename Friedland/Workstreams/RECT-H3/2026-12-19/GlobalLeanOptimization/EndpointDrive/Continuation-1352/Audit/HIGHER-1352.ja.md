# 13:52 P37 HIGHERの実消費

既受理の同一P・実アンカー、純コア追加、初期コア標識、持続スロット読戻しを不変のまま使用。今回の検証対象は元の三所有者コアの実消費経路に限定した。原本文の import だけを置換し、逆変換でバイト一致を確認した。

- PureCoreAppend → TwoEdgeAppend → OwnerIteration → OriginalMarks。
- InitialCoreLabels と凍結された PrivateSplit → ThirdOwnerInitial → ThreeOwnerCore。
- OwnerIteration と SlotReadback → PreservedLead。
- PhysicalAnchor、ThreeOwnerCore、OriginalMarks、PreservedLead、凍結 FixedPFromSelectedRecord → OriginalCoreFromRetained。
- OriginalCoreFromRetained と凍結 RetainedFullOwnerGuard → RetainedEval。実保持変数の同一点で、3種の対単射、全所有者単射、全三つ組全射、指定多項式の非消滅を同時に供給する。GridSpan をまだ主張しない。
- RawOpen が直に要求する独立の OriginalSlots も、ScalarSlotIndex と OriginalMarks から供給する予約を入れた。これにより旧章末の17候補をまとめて再実行する必要はない。

元のP37 9 HIGHER/FIVECORE最前線の exact object と、本枝での別名 .olean は別。EXACT-RESTORATION.md に原オブジェクト候補の状態を分けて記載。RELINK-SOURCES.tsv は原ソースと別配線ソースのSHAおよび import 対応。検証結果は受付票の生成時のみ ACCEPTED-ALTERNATES.tsv に反映する。公式除外・提出なし。

## 依存だけを短縮した2経路
- RetainedEvalの旧importから実際に使用したのは HigherMarkedOwners1732 n の省略定義だけ。定義を (Bool ⊕ Unit) ⊕ Fin n と展開し、原 FullOwnerGuard による純粋な実証明を残した。旧重い経路の投入を見合わせ、HigherActualRetainedEval1759Thin1352 を投入。後段RawOpenはOriginalCoreの実定理も別に消費するため、明示的に両方をimportする準備ソースを held/ に保存した。公開定理名は一つだけ。
- 1237 Schubert literal support は原型と署名がバイト一致し、元の HigherActualSchubertFromRawOpen1759 の m=0・j=L−w 呼び出しへ直接供給可能。HigherActualRawGS1732 の構造体と producer theorem は別宣言なので、構造体を原文のまま独立モジュールに切り出した。NativeSamePoint と Schubert consumer はこの構造だけを仮定の型に使い、証明生産者をimportしない。producerの分割後ソースは別保管で未投入。追加の仮定・公理はないが、実packet供給は後段で必要。
- SCHUBERT-SPLIT-SOURCES.tsv、SCHUBERT-INTERFACE.md、THIN-RETAINED-PROVENANCE.json がソース・仮定・検証前状態の記録。

## 受理済み：既存1237 Schubert供給を実消費
- HigherActualRawGSType1352: 元packet構造体の型。strict 3.038秒、独立4.107秒。元のproducerをimportしない。
- RectangularH3.SharedSpine.Literal.higher_actual_native_same_point1759: strict 4.249秒、独立4.098秒。供給された元packetを、元のx/y/z・最大余法線・radical/outside条件と同じ点で使う。
- RectangularH3.SharedSpine.Literal.higher_actual_schubert_from_raw_open1759: strict 4.475秒、独立4.427秒。元のSchubert supplierをimportせず、既受理1237別名物を実際に呼び出した。上限 2765316 / 2399880 KiB、標準3公理。受理されたのは既存のrawOpen入力下の評価、無条件GridSpanまたは公式除外ではない。
- SPLIT-RESUME-PLAN.tsv と held/ は型分離を保つ後続消費者。RAW-PACKET-SOURCES.tsv と raw-packet-next/ は、JoinedTensorから未使用のSpareQuotientOnto import を外し、既受理JoinedKernelの定義を直接使う別の短縮源。後者はraw roster/referenceから既存packetを生産する入口であり、CoreFibreNormalizedの実全射条件を省略しない。
- RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759 まで受理。厳格9.491秒・個別監査1.710秒・独立カーネル合格。実Schubertの1237別配線と、凍結した公式数式・実余法線の消費を同一依存鎖で確認した。型は STRICT、L<E≤2L、E<c、元の有理反対予算、全非零Qに対するrawOpenを入力し GridSpan a b c (expected a b c) を返す。rawOpen実供給は未完成で、今回の新規無条件領域/公式除外は0。
- 上記StaticGridの独立は5.238秒、厳格／独立ピーク2,886,252／2,425,872 KiB。型の未消費幾何入力は、同じ r=expected・E=deficit・f=E−L・元0の二因子座標埋込みについて、全 pa,pb と全非零 Q から Nonempty HigherActualRawGS1732 を実際に返す rawOpen。次の生産者は higher_actual_t0_raw_open1759。個別の正階数標本や normalized-to-packet の条件付き消費だけではこれを満たさない。両者の完全型を RAWOPEN-EXACT-OBLIGATION.lean.txt に同居させた。
- 生産者自体は数学的新規欠落と扱わない。旧1828 R4原環境には higher_actual_t0_raw_open1759 のstrict 4.536秒・独立4.948秒（両Exit 0、標準3公理）、source c6af5da0b209ab7bee4eb1b806a71e5d4f9aa61d15dd3b7c0454eaae069ecbd0、olean 3a13ce180a00e651881f191b50722110d83589956dab3aea7a3d40b0361dff53 が保存されている。今回は分割した同一構造体の再利用と対応する縮約型に合わせ、旧生産者の実証人を新しい同一依存閉包へ読み戻す検証が残る。
