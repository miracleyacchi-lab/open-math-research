# Friedland 長方形 H3 の U2　2027年1月2日

**公式提出は部分成果です。研究用の claudeU2Closed は未証明です。** この保存版には、提出済みの2ファイルと、提出後に行った研究用の追加証明を収めています。掲載した件数は判定対象となる集合を区別しています。

## 公式提出

[open-math-agents の PR #434963](https://github.com/lefttosolve2/open-math-agents/pull/434963) に分割と第1枝の証明を提出しました。提出コミットは 09928dc03cf7d6fdba80fae43483ca6a6af9a7c5 です。受付後の状態は上記リンクを参照してください。submit/receipt.json の記録時点で未マージです。

対象は Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R3.H2。親の例外条件を保ち、寸法 a,b と期待階数 r を固定して許容される c の最大値に移し、半径方向で割った商上の線形条件から元の格子上の証人を得ます。新たな R1 の main の型は H1 → H2 → H3 → H4 → 親命題です。

| 枝 | 定義域と状態 |
|---|---|
| H1 | 2群補間。提出した OMA.solution が H1 を証明します。5≤a≤8 の一様な帯域、整除または余裕を使う帯域、明示的な2種類の容量条件を含みます。 |
| H2 | 上端にある有界表。全域の証明は残っています。 |
| H3 | 上側の残る上端。全域の証明は残っています。 |
| H4 | c<a+b−2+5 の上端。全域の証明は残っています。研究側の CertificateScope.short と範囲が異なります。 |

原本は submit/reductions/ と submit/proofs/ のうち receipt.json にハッシュを記した2ファイルです。Lean 4.33.1 で、祖先から必要な宣言と格子補題の証明を抽出し、直上の分割を読み込んだ環境を使いました。公式の lint.py、oma_guard.lean の検査および leanchecker の再検査を通しました。提出証明にスタイル等の警告はあります。手元で公式プロジェクトの全依存を一括ビルドしたわけではなく、公式判定は提出先に委ねられています。submit/local/Reduce.log と submit/verified/First.log に検査結果があります。submit/archivecheck.py が提出原本の Git オブジェクト番号と、検査用コードを挿入したファイルの一致を検査します。

## Lean で再検査した研究成果

名前空間の共通部分は RectangularH3.U2Jan です。入口は work/U2Replay.lean と同名の .log、.check です。研究モジュールの一覧と検査順は modules.txt、出自とハッシュは catalog.tsv に記録しています。再検査には leanchecker を使いました。主要定理の依存公理は propext、Classical.choice、Quot.sound の範囲に収まります。

### 有限計算

- U2Cardinality と U2ExactCover の RankTable.mem、RankTable.exact_count、Endpoint.as_table により、上端の有限表とその格子証明への帰着を検査しました。
- U2Replay の Replay.all_sixtyOne は56,018組のうち61組で格子上と商上の証人の存在を証明します。cases.csv に個別の寸法、階数、体積、モジュール名があります。有限表の abc≤1583 の全組が含まれます。U2FiniteEdges の initial_grid により a=5 なら b<12、a=6 なら b<10、a=7 なら b<9 の表内全件が含まれます。
- Replay.reduction により、H2 を証明するには61組を除いた55,957組のうち Narrow.Left が成立する行を扱えば足ります。55,957は除外直後の集合の大きさで、残余の確定件数とは区別します。Replay.first_unlisted が (6,11,24) の所属と体積1584を確認します。U2FiniteEdges の first_gap は60組の時点の集合についての定理で、そこで挙げた (5,13,24) は Replay.resolved が解決しています。
- 56組では二元体上で証明し、残る5組では GF(16) の中で θ²=θ+1 を満たす θ を使い、二元体の行列を縦横2倍に展開しました。特に (5,12,24) と (5,13,24) は U2Paged の行分割と U2SplitMask の累乗分割を使い、各ステップをカーネルで確認しました。候補を作る Python とリテラル生成処理の成否は証明の仮定に入りません。
- 既存の Rank16.cpp 用に、U2Field16 の有限体、U2Word16 の任意長の4ビットごとの乗算と消去、U2Word64 の64ビットの xtime と XOR の各成分の正しさ、U2Sweep16 の消去列から張り条件を得る定理と、U2BandBlocks の区間の接続を証明しました。外部の全行のシードからデータを再構成して全ピボットを検査する処理は未完です。外部の成功ログを Lean の証明済み件数には加えていません。

### 補題8.10と同時実現

- 第24稿の原文は base/reference/Friedland-V24.tex の第8.60節から第8.62節です。work/U2Lemma810.lean の Repeat.lemma810 と lemma810_exists は、同じ第2部分空間を繰り返す場合の階数 min((p+e+q)(d+1),Kl) を扱います。前提は d+1<K、K+3≤p、3q+1≤p−l、2(p+e+q)≤5l です。紙面にある追加制約の一部を不要にしています。
- U2Concrete で複数の事象が同じ点対を使う場合に、各対と符号で関係を添字付けし、直交性と隣接群の容量を証明しました。U2FreePatch では行列を補正して関係式を満たし、指定した群上の値を保存します。U2Regular の regularize では、局所の張り条件を満たす疎行列が特異でも可逆なものを選び直せることを示しました。U2Raw の Compact.Plan.from_raw が各受け手のデータを全体の格子上の証明に接続します。
- U2RootBand の Room.root_band は、5≤a≤8、b≥2001、c=a+b−2+t、14b≤t²、5t+140≤b の全域で追加の整除条件なしに GridSpan を証明します。U2CoreBand の core_lower は Boundary.Core から14b≤t²を導きます。中央域の点数、各群の個数、送り先、隣接群の幅を layout、layout_size、assemble で具体化しました。

## 未解決の入力と検証範囲

研究用の原入力は Reduction980.secondPort1113 (Reduction980.after1267 (U2Sector40.trim1112 (Reduction980.tail1098 U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) です。base/lean/U2Consolidated.lean の original18 と base/lean/U2Envelope.lean の originalOfTables が従来の接続です。後者の finite と short は必要範囲を含む上位集合です。これら旧経路は参照用です。今回検査したモジュールに含めていません。

U2Submission の short_iff は別の中央有限表の残余を切り出します。b≥3185 の残余には t²<14b が必要です。central_iff は中央域の対象 P を保ちながら、Middle と Outer の Low、High に分割します。middle_of_arrays に必要な Raw は、各群で同じタグの異なる位置を分離する係数と、補正後の short191 が全空間を張る配列の存在です。これを全域で示すこと、外側の type73 と type86 の実配置を得ること、両有限表の検証を終えることが残ります。

Submission.examples で (8,41,78) が ShortLeft に、(7,20000,26673) が外側の Low に、(8,20000,33343) が外側の High に入ることを証明しました。後二例では第3座標 c を a+b−2+t に戻して表記しています。これらは判定後の集合が空でない証拠です。GridSpan の否定を意味しません。

## 再現

1. 完全保存版を展開し、sha256sum -c --quiet SHA256SUMS と python3 packsubcheck.py を実行します。GitHub の Source.zip はコンパイル済みオブジェクトを省いたソース保存版です。ソース版でも python3 submit/archivecheck.py で提出内容を照合できます。
2. Lean の再実行には hashes に記した既存3配布物が必要です。完全保存版の作業用コピーの data ディレクトリに置き、Linux で bash verifyU2.sh restore を実行します。再コンパイル中にログ等が変わるため SHA256 の検査は再コンパイル前に行ってください。既存の実行環境があれば bash verifyU2.sh replay で保存オブジェクトの再検査ができます。実行環境の復元後、bash checkSubmitted.sh で提出用の抽出環境をビルドできます。
3. base/README.ja.md に旧版の記録と出典、previous/ に今回の作業の途中経過を格納しています。件数は本ファイルと work/U2Replay.lean が最新です。

[先行研究の保存コミット](https://github.com/miracleyacchi-lab/open-math-research/commit/382e67d6280c8d277c877d8b199263a530e823fd) ／ [提出差分](https://github.com/lefttosolve2/open-math-agents/pull/434963/files)
