# 13:28 HIGHER / FIVECORE 別依存経路

原定理・公式根のソースは上書きしない。13:00の保留ソースを 13:28 の別ステージから再開した。公式除外数はこの担当では0で、P37/P38は別担当の合成結果を待つ。

- RecordLoads・TwoContactPhysical・ObstructionPullback→Hit→WholeRecord→CoreScalarFibre→AnchoredFibre および ProjectedCells→FixedCoreSlotHit→SlotReadback が受理された。Pullback初回停止は FiveCoreSpareCoreMap のショート名解決不足に限られ、既受理の exact 4ファイルをハッシュ照合して単独で追加した。証明本文は変更なし。
- P37境界の直接消費者である CanonicalScalar1552Light1828、SpareCoreBasis1445、PureCoreAppend1159、InitialCoreLabels1226 を新しい輸入名で受理。CanonicalScalar の軽い伴走群は原受理物のみを独立 pin。旧物は上書きしていない。採用した完全な型は元の宣言名のまま。
- Retained 側は同じ 1034 受理環境でヘッダだけを読み、選択を固定した。CrossDoubleCost の .olean は 09:41 の original replay と byte 一致し、ContactOpen は 13:00 pin と byte 一致。追加確認用の Single-P / ScalarFibreHit / PhysicalAnchor は同一別経路の source candidates／新受理票で扱う。ヘッダ読込だけでは検証としない。
- 最短の残存選択は、既受理 PureCoreAppend → TwoEdgeAppend → OwnerIteration→OriginalMarks→OriginalSlots と、既受理 CanonicalScalar → ScalarSlotIndex → OriginalSlots。予備行側は SpareCoreBasis+PureCoreAppend → SpareCoreAppend → AllSpareCore (+OwnerIteration)→Labels→RowSum→SpareLoad→SpareScalarJoin (+RecordLoads)→SlotLoadEval (+ObstructionHit)。原 core への必要候補は ThirdOwnerInitial・ThreeOwnerCore・PreservedLead と PhysicalAnchor・OriginalMarks の同一閉包での結合 → OriginalCoreFromRetained → RetainedEval。さらに実 normal chart、CoreFibreRawGS、StaticGridOfRawOpen を同じ互換閉包で実消費する必要がある。先行の HIGHER 定理は再計算していない。
- 最強の明示済み消費定理の完全型は THEOREM-TYPES.lean.txt。証明には非零証人または実配置の仮定が残る。今回この担当の新しい無条件 GridSpan は無い。
- CURRENT-STATE.tsv は受理と candidate を分離。ACCEPTED-ALTERNATES.tsv は各 receipt 4ファイルのハッシュを再確認し、純strict/監査/独立時間・ピーク・公理を抽出。LIGHT-CUSTODY.tsv と RETAINED-PINS.tsv は凍結オブジェクトの場所と SHA を記録する。

## 同一P・実アンカーの受理
- RectangularH3.LowDeficit.higher_actual_anchored_original_test1624 は strict 2.668 / audit 1.591 / 独立 2.564 秒で受理。元の右左ブロックを使い、同一商上のアフィン読戻しを保持した非零テストを一つのアンカー表で実現する。
- RectangularH3.LowDeficit.higher_actual_physical_anchor1624 は strict 3.197 / audit 1.838 / 独立 2.462 秒、2,523,228 / 2,178,044 KiBで受理。hQSame（同じ商）、hKeep（固定所有者）、hQ≠0、hT/hS単射、hRange の仮定は完全型に残る。物理分割への読戻しは受理、無条件GridSpanそのものではない。
- 受理済み型から HigherWideSqrtScope1828 までの旧ヘッダ逆向き候補は HIGHER-REMAINING-GRAPH.tsv。既にステージした枝とは別に、17件が追加 relink 候補。FINAL-RELINK-PLAN.tsv の17ソースは元 import を逆変換すると原本文に一致し、一件も検証キューに投入していない。旧ヘッダに載らない20件は未証明の意味ではない（CrossDoubleCostは今回別途凍結pin、他は主にSharedSpine）。
- 13:38:41時点の16受理分は純strict 43.684秒、名前付き監査27.061秒、純独立40.433秒、最大ピーク2,783,872 / 2,428,992 KiB。待機はこれらに含めない。追加の全RawOpenヘッダ確認は共有ロック待機込み22秒で出力なし。Lean証明の失敗には数えない。
