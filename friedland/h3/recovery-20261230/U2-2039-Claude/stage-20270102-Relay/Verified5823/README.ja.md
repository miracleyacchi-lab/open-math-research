# 第24稿 U2・FA・FB の Lean 検証記録

2027年1月2日　Lean 4.33.1

## 結論と判定基準

`claudeU2Closed` の無条件証明には未到達です。旧 U2 の上端条件、12 個の除外条件、`CurrentP71.hard` を保存した上で、`fabproof/PlusFocus.lean` の `Original.scope_exact` により、元の U2 と `finite1275` の連言を次の四命題の連言と同値にしました。

1. `secondPort1113 (sectionOf bounded)`。b < 3500 で、9 ≤ a ≤ 11 の場合には b < 70 です。12 ≤ a かつ 70 ≤ b の場合には追加の比率条件と超過条件があります。
2. `secondPort1113 (sectionOf unbounded)`。3500 ≤ b かつ 5 ≤ a ≤ 8 です。
3. `Box193 (PlusBoxes.rest A)`。
4. `Box193 (PlusBoxes.rest B)`。

この四命題自体には証明が残ります。両側で使った `focus` は `Narrow.Left`、新しい平面判定の不成立、157 形式のリスト外、短い帯の条件、中央帯の条件などを集めています。`Original.needed` は反例ならばこのすべてを満たすことを示します。証明対象を弱めて同じ定理名を付けることはしていません。

## 元の命題と照合した資料

- 基準稿は `base/reference/Friedland-V24.tex` の §6.161、補題 8.10、式 (69)、(77)、(85)〜(87) とその前後です。既存の引き継ぎ文書は `base/history/`、旧定義の出力は `base/reference/printed-types.txt` にあります。
- `fabproof/OriginalPort.lean` で `S` を `U2Sector40.trim1112 (tail1098 U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094)` とし、`Claim` を `secondPort1113 (after1267 S)` と定義しました。`OriginalPort.log` に元の量化と前提を出力しています。
- `H3_Common64_2.tar.zst` 所収の `H3Work/finish/M193/ScopeRankTopIncrement0711.olean` は、`H3_Proofs65.zip` の routes65.tsv と同じ SHA-256 `9748b39ae6a415f74555b517bbc39e25ee3bb2c755a10f80c6acefe65e86852e` でした。`CompareGuard.lean` で `ScopeRankTopGuard0711` の型、定義本体、宇宙パラメータ、安全性の一致を検査しました。
- 旧 U2 の 7 つの起点を、候補全体と採用元 71 ファイルだけの二経路で復元しました。採用した 106 宣言とその提供元が一致し、カーネル検査と leanchecker を通りました。`SelectedActualU2Original` と `SelectedActualU2Pin` は旧宣言を再構成したモジュールです。`BuildCheckedBasis.lean` が生成します。旧オブジェクトの出所には Recovery951、Reduction993、Join992、U2 Senders1011、V24 U2 2039 の各保存物を含みます。今回必要なものを `RAW5823.sha256` に固定しました。
- `work/Gemini*Core.lean` と `work/U2Arithmetic19.lean` の既存算術補題を再検査し、`OriginalBounds.lean` で U2 の元の定義に適用しました。旧 1716 系列 134 件のうち、旧セットでソース未収録の 21 件は引き続き検査済みオブジェクトに依存します。今回選択した旧宣言も含め、全履歴をソースだけでビルドできるという主張はしていません。

## 有限表

表の全体は `RankTable.whole` です。有限表の H2、旧 U2 本体、FA・FB は異なる命題なので件数を合算できません。

| 区分 | 形式数 | 検証箇所 |
| --- | ---: | --- |
| 表全体 | 56,018 | RankTable.exact_count |
| 既存の平面構成 | 5,690 | MultiJoint.finite_block |
| 個別の計算証明 | 119 | 既存 113 と追加 6 |
| 既存の平面構成と重なる個別証明 | 24 | リストのフィルタと非重複性 |
| 新しい平面構成で追加した重複なしの形式 | 38 | PlusAdvance.lean |
| 証明済みの明示集合 | 5,823 | MultiFinite157.count と proved |
| 明示集合の補集合 | 50,195 | MultiFinite157.exact_count |

`cases5823.csv` を添付しました。追加の個別証明は (5,14,30)、(5,15,28)、(7,10,30)、(7,12,25)、(7,11,28)、(8,8,33) です。先頭の 4 組には GF(4)、後ろの 2 組には GF(2) を使用しました。計算証明を複数モジュールに分割し、`U2WideBatch.lean` でビットシフトによる計算と元の計算の一致を示しました。判定には `decide +kernel` を使用しました。

`MultiFinite157.finite_iff` は補集合にさらに `Narrow.Left` と `PlusPlane.check=false` を課します。従って 50,195 は未証明数を意味しません。`PlusResult.lean` の `min_volume` と `first` は、同値な残余 `Remaining` の最小体積が 2,125 で、その実例が (5,17,25) であることを示します。これは元の数学的主張への反例ではありません。

## 平面構成と無限族

`PlusRaw.lean`、`PlusGlobal.lean`、`PlusArithmetic.lean`、`PlusPhysical.lean` が新しい一般定理を構成します。片方の軸を 2s、もう一方を B とし、r=sm+u とします。各平面の m 点に加え、残る u 点の第一方向の列を各受け手が使います。点の座標は全平面で共有されます。`PlusPlane.grid` が使う十分条件は次です。

- B < m、m+2 < 2B
- K = 2B−m−2 として ⌊(m−B)/K⌋+3 ≤ s
- (2B−m)c ≤ m(2s+B−2)+2u

`PlusPlane.sound` では m と u を期待ランクの商と余りとして両軸を検査します。`extends_check` は旧判定の成立から新判定の成立を導きます。

`PlusPell.lean` と `PlusInfinite.lean` は、旧 `Front109.Upper` が残す形式でこの拡張が必要になる無限族を示します。初期値は (b,u)=(76562,18849)、更新は (65b+264u+192,16b+65u+48) です。ここでの u は漸化式の変数です。平面構成での余りは 1 です。等式 2b(b+6)+1=33u² が保たれ、a=8、c=11u−b−6、R=4(2b−3u)+1 と置くと、R が期待ランクで c=⌊R(b+6)/(8b−R)⌋ です。8 と b のどちらも 2R を割らず、旧平面判定が失敗する一方、新判定が成立して `GridSpan` が従います。`strictly_more` は任意の下限を超える b の存在を証明します。旧 U2 の全除外条件がこの族で真であるとは主張していません。

## 補題 8.10 と中央帯の幾何

- `U2Common810.lean` の `Physical.simultaneous` は、各受け手に必要な座標の指定があるとき、異なる有限個の受け手に同じ Y、Z、傾き s と v を使えます。商写像、係数空間、共通の追加方向と階数条件が同じ配置で成立します。受け手の間で点群が交わっても構いません。各受け手について追加行はその受け手の Y の射影行と基底行から離す条件があります。
- 数値条件は d+1<K、K+3≤p、3q<P+q−l、2(P+q)≤5l です。第24稿の P=p+ε、A=P+q、n=d+1 に対し、p−l≥3q+1 はここでの第3条件を含意します。原稿で A>2l のときに課す p≥K+5 もここでの p≥K+3 を含意します。
- `U2Circuit86.lean` 以降は切り詰めた列にも共通の座標を使います。`U2Wire86.lean` の `layout` は指定された点番号を使い、隣接する 2 群から取る基底と追加行を構成します。`U2Inter86.lean` の `geometric` は W に属することと基本点の一次結合が指定の部分空間に属することの同値です。`U2Implementation86.lean` では `Params` と `ChecksRep` からこの構成、両方の射影の核、局所階数を同時に導きました。
- `U2Routed86.lean` の `High77.realized` は `Core`、非 `Edge`、43b<100t から、第77式の `Assembly.Restore` と `Applied` が同じ Y で成立することを示します。具体例 `routed8` は (a,b,t)=(8,20000,13337) です。
- 残っているのは、`Assembly` 側で選ぶ旗と傾き、`Applied` 内の追加列・切り詰め列などの局所パラメータが、全体の接行列の同じ変形から得られることの証明です。二段階の変形と補正を通して全体の `GridSpan` を導く箇所までの接続が必要です。共通の Y で二つの存在命題を示すだけでは、この接続は従いません。

## FA・FB と公式提出

`HalfBox.Half a b r` は a∣2r または b∣2r です。`PlusBoxes.both` は既存の Half を処理した後、`PlusPlane.check` が上端で成功する場合も除外した完全な同値です。元の `Box193` は上端、`Q193`、衝突・マークに関する条件を保っています。

`literal4125.csv` と `Literal4125.all4125` は、元の `literalFiniteWindow0031` を満たし、Half が不成立で、上端の期待ランクと `GridSpan` を証明した 4,125 組の明示リストです。a=13〜24 の 533 組と a=25〜47 かつ b<4a の 3,592 組です。先に計算した 4,017 組を含みます。`redundant` はこれらが任意の `PlusBoxes.rest S` に残らないことを示します。各組の `Q193` と残りの全前提は検査対象外であり、元の未解決数が 4,125 減少したことは意味しません。4a≤b の大きな範囲の全列挙は行っていません。

[公式 PR #434963](https://github.com/lefttosolve2/open-math-agents/pull/434963) で確認した変更は分割定理と H1 の 2 ファイルで、確認時点では未マージです。`PlusOfficial.lean` の `PublishedSplit.Plus.remaining_three` は H2・H3・H4 の連言を新残余と結びます。`reduce` は三つの残余の証明を引数に取ります。公式の完了証明としての追加提出はありません。

## 再検証

追加 75 モジュールの各検査に成功しました。これには旧宣言を再構成した 2 モジュールが含まれます。公理の出力 238 件は propext、Classical.choice、Quot.sound の範囲内で、同じ定理を複数の入口から検査した分を含みます。

- 累積版 U2_FAB_5823.zip の展開先で `bash verify5823.sh hash` を実行すると、旧台帳と追加ファイル、各検査記録、個数、追加の算術検算を照合します。
- 同じ Lean 環境で `bash verify5823.sh replay` は代表モジュール、`bash verify5823.sh all` は今回追加した全モジュールを leanchecker で再検査します。`bash verify5823.sh rebuild` は追加モジュールを依存順に再構築します。再構築には展開先の作業用コピーを使ってください。
- ランタイムと mathlib は別配布です。旧版と同じ `hashes` 所載の 3 ファイルを data に置けば `bash verify5823.sh restore` が使えます。
- GitHub の Source5823.zip は [前の保存点](https://github.com/miracleyacchi-lab/open-math-research/commit/8e7fab7c873257ce780c42fe96b90ad612c74dd2) からの追加ソースと検査ログです。旧オブジェクトとコンパイル済みモジュールは累積版に収録しています。主要な検査結果は `fabproof/PlusFocus.log`、`fabproof/PlusLiteral.log`、`live5823.log` にあります。
