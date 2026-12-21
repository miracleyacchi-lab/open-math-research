# 実証拠と残存仮定 (Continuation-1445)
以下の strict/K は別々に測定。ロック待ちを純検証に混ぜない。標準3公理のみ。無条件 GridSpan・公式除外と条件付き消費・物理入力・数値準備を区別する。

| ブロック | strict / 独立秒 | ピークKiB | 正確な型と未供給点 |
|---|---:|---:|---|
| BAND 実Pair/17実腕の変換 | 3.151 / 3.801 | 3,135,024 / 2,708,356 | BAND/Verified/src/BandPilotGalePhysical1445.lean。Pair実核復元、17実核包含、170縮約単射を仮定。 |
| HIGHER 同じ第三所有者と私有成分 | 3.191 / 3.383 | 2,429,192 / 2,103,916 | Higher/Verified/HigherActualThirdOwnerInitial1445.lean |
| HIGHER 同一点で全所有者の列ランク+Q | 2.449 / 3.424 | 2,425,956 / 2,102,868 | Higher/Verified/HigherRetainedFullOwnerGuard1445.lean |
| HIGHER 選択済みスロットに合わせた核基底 | 1.993 / 3.314 | 2,347,748 / 2,037,624 | Higher/Verified/HigherActualSpareCoreBasis1445.lean |
| HIGHER 実予備行1本の追加 | 3.597 / 3.695 | 2,791,412 / 2,437,936 | Higher/Verified/HigherActualSpareCoreAppend1445.lean。全予備行・スカラー荷重を元配置へ統合してGSが残る。 |
| G7 元行列→有効座標の対評価 | 2.890 / 3.307 | 2,403,128 / 2,086,004 | G9/ThirdG7DonorCoordinates1445.lean |
| G7 元の先行ラベル→残余rank | 3.100 / 3.272 | 2,411,456 / 2,088,260 | G9/ThirdG7DonorResidual1445.lean。全入射・投影・元の接写像はまだ。 |

各 archive の分割 part は昇順にバイト連結、ARCHIVE-SHA256SUMS の外側と archive 内部の受理SHAを照合。同じ合格オブジェクトの検証をやり直さない。

## 新しい座標候補と停止した旧固定候補
- CoordinateCandidate/numeric.jsonl, trial.py：外部法1009計算。D8およびBAND seed 1 の同一支持で必要階数を確認。NPZを新旧で混同しない。
- CoordinateCandidate/GaleCoordinateComplement1458.lean：外側零化、支持制限、零延長の全引数。対応するlogは同名。
- CoordinateCandidate/BandCoordinateNormPacked1458.lean：RectangularH3.BandCoordinate1458.normalization_packed1458 (i : Fin 17) (w : Fin 51) は ∑ k, (u i k : ZMod 1009) * physical k w = (rhs i w : ZMod 1009)。生の積を基数2^36で検査、桁上界と余り回収をStrict/Kで確認。
- D8Pair/Verified/D8PairRow0Normalized1445.lean：pair_row0_normalized1445 は最初の437単位座標と57自由座標を保証する一行判定。全437行ではない。
- D8Marks/376/D8ActualKernel3761445.lean：actual_mark376_arm_containment1445 は armsZero1422 x y (e8 (.inl 1)) (fun j i => Matrix.mulVec N1422 z (j,i)) → ∃ w, z = Matrix.mulVec (sharedH1422 (.inl 1)) w。旧候補の合格。
- G29/CHECKPOINT-872.md、G29/ACCEPTANCE-20261221T060027Z-22sealed.tsv：Actual872Joined、Prefix872の検証ログ・ハッシュ、次904の再開手順。条件付き非特異定理の末尾は未供給。
- CoordinateCandidate/BandCoordinateRoster1458.lean：retained_cell1458、raw_coordinate_zeros1458、raw_pair_restriction1458 を厳格12.485秒／独立11.207秒、ピーク2,941,372／2,514,804 KiBで受理。118非マークの補集合座標と保持51セルの順列、実17マークの元座標から対評価を定義。新配置の元標点側から同じ正規化行列を実消費する。
- CoordinateCandidate/BandCoordinatePairFree1458.lean と BandCoordinatePairFormula1458.lean：fin_id、normPivot、normFree は厳格3.711/4.999秒、独立4.942/5.485秒。BandCoordinatePairKernel1458.lean は供給先の全型を保存したが、厳格22秒壁時計制限で止まり独立未実施。actual_pair_kernel1458 はまだ受理宣言ではない。
