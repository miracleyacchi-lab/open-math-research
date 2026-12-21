# BAND pilot 1353: 実前三角照合と最初の実スライス (13,13,95;135)

旧実点、元pair N、同じG29/D8共有パック健全性を維持。新しいチェッカー・逆行列・他端点の再計算なし。D8のLQや物理Aとは別。保存済み実対の物理行0と固定L/Uをそのまま import する。

- band_actual_pivot_PLU_first_row_cols8to15_1353：元実ピボット行0・列8–15と固定L・Uの積の厳密な一致。下三角Lの先頭行は先頭1項に圧縮。既合格先頭2×8の再検証を行わない。Strict 3.715s/3,118,720KiB、独立3.370s/2,696,628KiB、標準3公理。全ピボットが非特異であることは未証明。
- 行0の旧方式 Array.extract 全尾部試験はinterpreter memory exception、Strict 10.875s/4,211,996KiB、独立未実施。元物理入力の差ではなく資源障害。旧方式は再走しない。
- initial_slice0_physical_tail1353 (off : Fin 2) (j : Fin 34)：初期実スライス0の保持行10・11、それぞれ全34列の物理Aと保存Aを照合。元の自由座標区間に落ちる物理Cの式を消費しており、Nの大きな全展開なし。Strict 10.285s/3,414,528KiB、独立5.146s/2,976,732KiB、標準3公理。
- initial_slice0_physical_AN_row10_1353 (j : Fin 10) : (win0SlicePhysical 0 * win0K 0) 10 j = 0。元のYとKの13×10局所語、実自由区間の恒等性、既受理パック健全性を消費。Strict 13.743s/3,357,420KiB、独立6.325s/2,833,560KiB、標準3公理。実ANの行10だけであり、全核完備性・実carryではない。

残：Window0のhA 374/720、全実対AN 4,585/4,590は変更なし。初期スライスの物理AやANをこれらの数に加算しない。全ピボット一致・単射性、初期および新規の実スライス完備性、無条件の窓間連鎖・端点GridSpanは未達。公式新規除外なし。

旧Array.extract失敗の後、同じ入力ArrayのtoList上で drop 16 と take 135 の短い定義的等式に切替。band_actual_pivot_PLU_first_row_cols16to134_1353 (j : Fin 119) は新規の実ピボット行0・列16–134すべて。Strict 2.957s/3,118,684KiB、独立3.578s/2,696,592KiB、標準3公理。旧先頭許容済み8列を再計算せず、今回の列8–15と合わせ127実成分追加。全行列の単射性ではない。List suffixの前2回は単なる長さ/添字インスタンス指定不備、元係数の不一致なし。
- 行0の正準joinも完了：RectangularH3.LowDeficit.BAND.band_actual_pivot_PLU_first_row1353 (j : Fin 135) : (pairPivotLower1200 * pairPivotUpper1200) 0 j = pairActualPivot1015 0 j。既受理先頭2×8を消費し、新規の列8–15・16–134と結合。Strict 3.381s/3,121,280KiB、独立3.555s/2,697,460KiB、標準3公理。1行全135係数の実一致で、135行全体や単射性ではない。
