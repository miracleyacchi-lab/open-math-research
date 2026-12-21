# 長方形H3 継続 0005

起点 6a1abb4539597e6722aa43502bab820c479b5ff5（P32）。旧版・旧受理物は上書きなし。
更新は研究ブランチのみ。公式提出・PR・論文改訂なし。H3Exact 全域は未完。

## 公式根の接続

`RectangularH3.Backwards107.official_after_d2_first_pressure_0005 :
H3Exact ↔ Ends scopeAfterD2FirstPressure0005`（P33）。
`scopeAfterD2FirstPressure0005 = afterHit scopeAfterMixedD2Literal2342 d2FirstPressureHit0005`。
`d2FirstPressureHit0005 a b c` は `(a,b,c)=(4,11,25)`。
P32の実Scope+Capを同じファイルで証明してから切断を消費した。
新たな公式除外はその1点 `(4,11,25;29)`。この1点用の歴史的GF(5)実証人
`RectangularH3.Packed5.Odd5_4_11_25.grid :
GridSpan 4 11 25 (expected 4 11 25)` を正規環境へ復元。
実証人の Strict 13.415s / 2,650,316 KiB、独立 2.507s / 2,159,264 KiB。
最終同値は Strict 5.164s / 3,195,796 KiB、独立 2.388s / 2,733,440 KiB。
許容3公理。ソース・両原ログ・objectは `General/P33/`、
元のGF(5)依存21件は `Archives/GF5Restore411250005.tar.gz` の分割部品。
祖先Capを外していない。第2欠損全域を証明したとは数えない。

## 不要作業の除去

V22 V.10の偶数 t=2w と単独余りの u は一様Matchingの min(w,u) に帰着。
`RectangularH3.Backwards107.p32_no_even_pair_one_0005 :
  scopeAfterMixedD2Literal2342 a b c → ¬ evenPairOneHit0005 a b c`
も Strict 5.002s / 3,175,992 KiB、独立 2.441s / 2,726,324 KiB。
既存Matching切断に含まれ、新規除外ではない。
重い直接幾何の別証明は停止し、既存の奇数Pencilや三切片の意味を変更しない。

## 残る証明と検証

版22の論文との差、中央第5判定の実型、12/13ではなく13枝すべての
Strict+Scope+Capへの逆算は `Audit/P32-RESIDUAL-AND-PAPER.ja.md`。
紙面の 2,567,068 一点判定を現公式残数と扱わない。
各担当の実測・次の原ファイルと状態は各担当の STATUS/RESUME と受理台帳へ。

`RectangularH3.Backwards107.p32_second_exact_four_0005` により
P32の第2欠損右端は厳密に4点だった（Strict 5.706s、独立 2.745s、標準3公理）。
P33の新しい切断が外すのはこのうち (4,11,25) だけ。
残り (4,25,66), (4,27,72), (6,11,43)。
(6,11,43) の原GF(2)法の小型依存7件を復元したが、
`MixGF2Data6_11_43` はStrict22.084sで時間切れ（3,111,280 KiB）、
独立未実施。原証人を分割して再接続する位置であり、数学的反例ではない。
他2点も旧GF(5)の物理記録は確認済みだが現行の二相受理はない。

G29: 同一の nativeM と元608ラベルで hcol/hY/hOwn/hPrev が両相受理。
`RectangularH3.G29OneTarget.g29_grid_of_exact_projected2342` は
`t : RawYZ2320 → ℂ`、`ht : G29RawFrame2320 t` と
`hTail : Function.Surjective ((g29NativeQuotient2320 t).comp
  (nativeM2342.map (eval (physicalSeed2342 t))).mulVecLin)`
を仮定して `GridSpan 25 47 75 608` を返す。Strict2.557s、独立3.838s。
受信先0の原係数パックと補完列の完全な局所全射、全25の共通点でのhTailは未供給。
旧34/38は変更なし。旧1192時点を受理、1224生成のみのまま再走しない。

G9: 重み付き原接列から同じ実行列のhzeroを消費してGridSpanへ戻す定理は両相受理。
共有橋を一度だけ計上する符号付き予算は、その実損失・実余次元の仮定からの含意。
全占有チャートで実際に成立する `hLoss/hChart` と共通点hzeroは未証明。
WeightedDualは独立オブジェクトのログを保存、strict中に編集があり厳密な源泉対応から除外。
新規のG29/G9公式除外なし。

中央: `RectangularH3.V21Windows.centralRank_eq_expected0005` と
`central_rank_box0005` が両相受理。元の臨界階数と長方形四隅からのrank包絡の
対応を示す。Strict4.841s / 2,574,132 KiB、独立1.971s / 2,149,076 KiB。
`CentralProofPilot0005.lean` の反映・具体箱は、R2では減算単調性・
暗黙引数・unused tacticの厳格エラー、修正版R3ではロック待ち75で両相未実施。
小実証全体・数十件〜10000件試験やGate→GridSpanを合格としていない。
同一剰余17（a=25、b=216..219、t=226..229）の具体例は原数値と試験用。
中央に新規公式除外なし。今回、他の一般領域の証明を代替する不透明な検証器は追加していない。

BAND: 固定Uの下三角の行0–105を両相受理、5,671/7,260成分、
残1,589。物理成分11,640/14,400、全幅88行は別集計。
次は行106–107の印0–5、以後120行を `grid_of_lower_rows1828` へ入れ、
`GridSpan 13 13 95 135` とP33の実Scope切断まで。P33用の消費は草稿。
新規Raw+Entryの純Strict61.230秒・独立67.694秒（待ちと行結合を除く）。
論文M.2の完遂費用がこれより短い証拠はなく、切替なし。
