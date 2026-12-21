# BAND 座標Gale：実標点腕の受理記録
基準 3987975e / Continuation-1522。固定入力は Continuation-1445/CoordinateCandidate/BAND-coordinate-seed1.npz（SHA-256 818247ae39623db5ccd19bcae0eea89db02f68d39104bcd451c330580cdc58cd）。旧BAND窓の証人ではなく、118個の座標純積＋17実標点の同一座標Gale証人。既合格の135対を復元する actual_pair_kernel1522、最初の donor .inl 0（標点95）の腕、保持51行Nの共通パックと支持の読戻しは再検証しない。

各 BandPhysicalMark<k>1552 は実24腕×34列（816係数）の読戻し、左正規化、34→10の片側核復元を元の同じHに供給する。旧95の4×6区間を変えず、一標点一モジュールへまとめて依存の再ロードを削減。元の行列とパックは二段とも明記し、数値結果をそのまま定理にしない。最初の mark1（実ラベル96）は strict 12.683秒/3,435,196 KiB、独立7.149秒/2,823,556 KiB、標準3公理で受理。証拠は log/*.accepted に記録し、各ソース、olean、strict・独立ログへのSHA-256が一致する単位だけを受理と数える。

再開: 既存ワークスペースで bash h3-publish-1552/BAND/run-remaining.sh "$PWD" <未受理mark番号>。各markは通常共有flock・MemAvailable 4,450,000 KiB・strict -j1 -M3350/warningAsError/22秒、独立 leanchecker -v/17秒。数字1〜16は正規形ラベル番号で、実ラベルは donor95〜99, owner0〜11。再生成は OPENBLAS_NUM_THREADS=1 python tools/render_all.py と python tools/render_exit.py。受理済みファイルに対して再生成・検証はしない。

BandPhysicalArmsComplete1552 は全17腕を統一して既合格の pair＋標数0＋大小gluingに供給する予定。候補ソースの存在と厳格/独立受理を区別する。混合の単射性（donor 消去後120×120）および最終GridSpanは別義務。公式除外や提出はまだ行わない。

## 最終受理（この回）
固定のmark95と今回新規1〜16の **17/17が厳格・独立・公理監査に合格**。BandPhysicalArmsComplete1552 の合成も 2.837秒 / 3,141,264 KiB（厳格）、2.990秒 / 2,718,940 KiB（独立）、標準3公理で合格。未供給は単一の120×120縮約だけで、物理Pair・腕の仮定は消費済み。

```lean
RectangularH3.BandCoordinate1522.grid_13_13_95_of_coordinate_1201552
    (h : Function.Injective (donorReduced1522 lInt H pi eta).mulVec) :
    GridSpan 13 13 95 135
```

通常の厳格・独立検証は一標点ごとに取得・解放。Guard待ちを証明時間に含めない。既合格分・小代表の再検証なし。実120行列の単射性、無条件GridSpan、公式残存域の除外はまだ合格していない。
