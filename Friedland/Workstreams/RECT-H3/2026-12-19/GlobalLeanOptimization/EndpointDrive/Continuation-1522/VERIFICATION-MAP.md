# 受理・未受理の見分け方
厳格と独立checkerの両方を通った証拠は各モジュールの受理マニフェスト、ログ、オブジェクトで特定する。Strictのみ・数値候補・条件付きの型と、無条件GridSpan・公式除外を区別する。全ての新規受理宣言の公理は propext、Classical.choice、Quot.sound の範囲内。大きなバイナリは .partNN を昇順に連結し、ARCHIVE-SHA256SUMS で照合してから再開。

- BAND/BandCoordinatePairFull1522.lean: RectangularH3.BandCoordinate1458.actual_pair_kernel1522 (V : Fin 13 → Fin 13 → ZMod 1009) (hv : Gale.pairZero1422 rawX rawY V) : ∃ z, ∀ j i, V j i = fullN.mulVec z (j,i)。厳格2.375秒、独立3.195秒、ピーク3,105,892／2,695,436 KiB。BAND/log/BandCoordinatePairFull1522.{strict,kernel,accepted}。
- BAND/BandCoordinateGrid1522.lean: grid_13_13_95_of_coordinate_arms1522。厳格3.530秒、独立4.131秒。物理対は解消、残る hArm（17標点の実腕解を各Hの像に入れる）と hRed（同じHの実混合の単射）が真の仮定。公式除外ではない。PILOT-SCOPE-AUDIT.ja.md に将来の切断入口。
- Arms/GaleSparseArms1522.lean、Arms/GaleArmFibers1522.lean、Arms/BandArmFibers1522.lean、Arms/BandArmPhysicalRead1522.lean。合法な保持セルの列挙、両軸の実腕を支持に制限、24実腕の疎係数への読戻し。BANDの固定51×34のNを51行パックとして受理し、全標点の正規化に再利用可能。
- Mixed/GaleDonorElimination1522.lean: galeReduced_inj_of_donorReduced1522。元のL donor単位行、同じHの選択自由座標の恒等、donorReduced1522の実単射から galeReduced1422 の単射。最後の仮定は実BAND/D8にまだ未供給。厳格3.373秒、独立2.524秒。
- Higher/Verified/HigherActualAllSpareCore1522.lean: higher_actual_all_spare_core1522。全予備行の帰納は受理済み。厳格2.866秒、独立4.098秒。
- G9/ThirdG7{ActualTransition,NextPhysicalIncidence,OrderedDonor}1522.lean: 実donorの選択中心を追加した状態、次の中心への実交差の読戻し、全順序実donorの同値を各々受理。単一の実全射化には未到達。
- Mixed/BandMixedFoldedEntry1522.lean: band_first_left_inverse_two_marks1522 は実H/LのBAND120縮約で、第0左逆行のうち最初の2 ordinary標点×10出力のみ。正しいdonorの折畳みを含む受理3単位の純時間は厳格8.265秒、独立9.533秒。残り第0行100出力、他119行未受理。単射性の全証明や全工程の高速化とみなさない。
- Arms/BandArmMark0Rows{0to6,6to12,12to18,18to24}1522.lean: BAND標点95の新実24腕から読んだ各34係数について、計816成分を受理。厳格9.196秒、独立12.500秒（固定Nのワード作成・照合、守衛待機、正規化、最終消費別）。詳細 Arms/PILOT-MEASUREMENT.ja.md。
- Higher/Verified/HigherActualSpareLabels1522.lean と HigherActualSpareRowSum1522.lean: 全予備行を元の行添字 I⊕Fin n に戻し、全純積核を実際の行和に移す。厳格2.559/2.775秒、独立3.979/3.813秒。原GS非消滅は別。
- Arms/BandPhysicalArm951522.lean: RectangularH3.BandCoordinate1522.actual_mark95_arm_containment1522 (z : Fin 34 → ZMod 1009) (hz : armsZero1422 rawX rawY (.inr 0) (fun j i => fullN.mulVec z (j,i))) : ∃ w, z = hMark.mulVec w。hMarkはMixedが固定した同一のHの donor .inl 0。厳格3.035秒・独立3.585秒、ピーク3,242,420／2,826,848 KiB。標点95の実腕だけが閉じ、残り16標点。対核・同じ実座標・同じHを使用。
- Higher/Verified/HigherActualSpareLoad1522.lean: higher_actual_spare_load1522、厳格2.653秒・独立3.752秒、元係数の零延長と三つのスロットの荷重式。
- D8/D8CoordRoster1522.lean と D8CoordLabels1522.lean: 実437ラベル、座標純積補集合、e8/e2元ラベルの一致。配列全体の一括照合はメモリで失敗し、同じ写像をビットパックで検証した（Roster厳格4.119秒・独立4.558秒）。
- D8/D8CoordNormAll1522.lean と D8CoordPairReceipts1522.lean: 物理57×114の正規化全成分を型付きで供給。初回の統合・モノリシック核consumerの厳格22秒打切りは失敗ログを保存。合格した型付き等式を消費して D8CoordPairCompose1522 は縮約核を厳格3.181秒・独立4.003秒で受理。
- D8/D8CoordKernel1522.lean: RectangularH3.D8Coordinate1522.actual_pair_kernel1522 (V : Fin 38 → Fin 13 → ZMod 1009) (hv : RectangularH3.Gale.pairZero1422 actualX actualY V) : ∃ z, ∀ j i, V j i = fullN.mulVec z (j,i)。厳格2.030秒・独立2.983秒、ピーク3,106,580／2,695,448 KiB、標準3公理。D8の未供給は57腕の実核包含と大小実縮約の単射性。
- G29/Final904/G29Temporal01LActual904Joined.lean と G29Small01LeftPolyPrefix904.lean、両方合格。厳格3.663/3.019秒、独立5.610/5.441秒。22モジュールの受理表 G29/ACCEPTANCE-20261221T063631Z-22sealed.tsv、復元 G29/SNAPSHOT-20261221T063631Z-22sealed.md。旧872からの追加アーカイブであり、非特異性や局所全射性とは別。
