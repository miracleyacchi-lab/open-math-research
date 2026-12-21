# D8: coordinate-complement witness (15:22)

固定入力は以前の物理候補ではなく、h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz のみ。380個の非マークラベルを座標純積にし、残る同じ57マークの適用先は元のラベル順を保持する。新しい支持 W は114セル。物理対線形系の左逆は第一57列、その自由座標は末尾57列であり、新しい N は Ntop と単位行列の組である。

D8CoordData1522 は整数の座標、支持、逆積候補、商と剰余のパック表。数値候補だけでは証明ではない。D8CoordPack1522 は beta=2^36、各座標10ビットと商26ビットの下で非キャリーを証明する。ブロックごとの words は実 x,y の成分積とパックの行ごとの一致、packed は同じ行列の左積の厳密整数等式である。全57物理語の照合なしに実正規化済み行を数えない。後続は実ロスターで座標補集合をゼロにし、実同一行列の正規化を既存の one-sided kernel theorem に渡す。

再生成 (未受理の別ディレクトリでのみ行い、合格済みソースを上書きしない):

    python3 generate.py /PATH/TO/h3-publish-1445/CoordinateCandidate
    python3 generate_kernels.py
    python3 combine_blocks.py
    python3 split_kernel.py

固定 Lean 4.33.1、strict -j1 -M3350 と個別の独立カーネル。小型チェックのグループ化は 41 秒のロック段階上限を保持し、各モジュールの strict22秒/独立17秒も保持する。受理ファイルはハッシュを比較するだけで再検証しない。公式提出なし。
4b9a56f970f9107ad605e79feab3933048bd2b1b6452368afbda6bc62503d839  ../../h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz

再開順序: D8CoordData1522 → D8CoordPack1522 → D8CoordBlock0to81522 と D8CoordRoster1522 → D8CoordFrame1522、D8CoordLabels1522、D8CoordFormula0to81522 → D8CoordBlock8to161522 以降の連続ブロック → D8CoordNormAll1522 → D8CoordKernel1522。D8ArmFibers1522 は次の腕の実読み戻し準備であり、それだけでは腕の階数、縮約行列の階数、GridSpanを証明しない。

## 結果
新seed1の57×114実正規化行列は全6,498成分合格。実際の入力を通じた RectangularH3.D8Coordinate1522.normalization_table1522、縮約内の reduced_pair_kernel1522、座標補集合38×13に戻す actual_pair_kernel1522 がすべて厳格Lean・独立カーネル合格（標準3公理）。同じ実標点のラベル e8/e2 と共通Nの自由座標は検証済み。pair核の主張は一方向包含（全実核ベクトルが同一Nの像に入る）である。腕の局所核・大小縮約の単射性・最終GridSpan/公式除外は未完成。

診断: 元の配列型ロスター（13.249秒・3,431,864KiB）は interpreter memory 例外、独立未実施。9bit桁の同じ順列に換えて厳格4.119秒・独立4.558秒で合格。57行の結合における暗黙述語を明示し、大規模定義を局所的に不可還元にして結合を通した。減約可能な beta には不可還元化を適用せず、上限や公理を変更していない。実対核の一括モジュールはタイムアウト、最終版は typed receipt → generic reduced kernel → full support extension の3個に分けた。再検証なし、公式提出・pushなし。
