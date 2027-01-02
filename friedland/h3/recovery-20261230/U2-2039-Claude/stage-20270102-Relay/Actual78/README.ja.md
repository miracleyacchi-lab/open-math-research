# U2・FA・FB の Lean 検証記録 78〜80

2027年1月2日　Lean 4.33.1

元の `claudeU2Closed` の無条件証明は未完です。今回の成果は、有限証明の追加、受け手ごとの次元条件から幾何配置を同時実現する証明、FA・FB の両軸の算術判定です。公式の完了提出は行っていません。

基準は [前回のコミット](https://github.com/miracleyacchi-lab/open-math-research/commit/09fc679a494297c2b712206c37733ac5b92e7637) と第24稿の `base/reference/Friedland-V24.tex` です。主に第8.44節、第8.49〜8.51節、第8.63〜8.64節、式 (54)、(77)、(78)、(86)、(87) を参照しました。元の定義は `fabproof/OriginalPort.lean`、`fabproof/FABRoot.lean`、`base/reference/printed-types.txt` にあります。

## 元の命題

`fabproof/Scope80.lean` の `Original.scope_exact80` は、`Original.Claim ∧ finite1275` と次の四つの連言の同値です。`Claim` は `secondPort1113 (after1267 S)`、`S` は `U2Sector40.trim1112` を含む元のスコープです。各ポートで上端条件、12個の除外条件、hard の前提をそのまま保持しています。

1. `secondPort1113 (scope80 bounded)` は b < 3500 の有限側です。
2. `secondPort1113 (scope80 unbounded)` は b ≥ 3500、5 ≤ a ≤ 8 の無限側です。
3. `Box193 (Box78.thin A)` が FA の残余です。
4. `Box193 (Box78.thin B)` が FB の残余です。

`scope80` は旧 `sectionOf` から表で証明済みのものを除き、該当する中心域で `High77.AtAll80` を使えるようにしています。上記四命題の証明が依然として必要です。

## 幾何の同時実現

中心域の入口は `work/U2Choices78.lean` の `localChoices78` です。c=a+b−2+t、n=expected a b c とします。正確な条件は `Boundary.Core a b t`、`¬Boundary.Edge a b t`、43b < 100t で、`Core` には a の範囲に加え b と t に関する条件があります。`localChoices8` は (8,20000,13337) の具体例です。いずれも `AssemblyResult78` を与えます。その最後の項は `Glue78.Relax.Each → Glue78.Relax.Realized` という含意です。

- `U2Incidence78`、`U2Room78`、`U2Max78`、`U2Columns78` で、共通列と追加列の各次元、両者の和の最大次元 min(K,d′+r) を証明しました。`U2Orbit78` から `U2Reach78` では二つの部分空間を一つの線形同型で運びます。`U2Family78.permitted` では交わりの射影像を保存する変換を全群で同時に実現しました。
- `U2Position78`、`U2Physical78`、`U2Defined78` で基本点、繰り返し点、追加点の番号、傾き、速度、順序付き基底、切り詰め位置を照合しました。第二方向の値を取る点は第三方向側の `right.keep` で指定し、第二方向側の射影を適用します。
- `U2MoveRows78` から `U2Spans78` では全受け手の直和に通常列と差商列を置きます。追加点で消える係数の高速成分が傾きの変形中もゼロであることと、各受け手が使う列が直和の初期列に現れることを証明しました。`Global78.rank_recovery` は共通の τ と非零 η で全体の階数を落とさず変形を戻します。`restore_full` は各受け手で生成性があれば直和全体が生成されることを示します。ここには局所列の一次独立の仮定は要りません。
- `U2Select78` の `Open78.together` は、第二方向を固定した状態で各受け手で別々に選んだ速度・第三方向を一つの配置にまとめます。第三方向の行列の全小行列式を非零にできます。
- `U2Weaker78` の `Glue78.Relax.Legal` では、各群 j の候補 F に三つの線形条件を課します。像が Uⱼ に入り、Wⱼ を Uⱼ と隣の群の交わりに送り、追加点で消す部分 Eⱼ を重み付き対角変換の後で射影核に送ることです。個々の候補の単射性は不要です。`U2RankOpen78` から `U2Reform78` で、これらの線形条件、元の基底の単射性、商空間での三つの階数から、全体で使用できる基底を構成します。
- `U2Relax78.lean` の `Each` は、各受け手に対して、これらの条件を満たす F と速度・第三方向が存在し、`Wins` の列がその受け手で全空間を張るという条件です。受け手ごとに F を変えられます。U、W、E と傾きは共通です。`glue` と `U2Simultaneous78.lean` の `Glue78.Relax.simultaneous78` が、この個別存在条件から、単一の配置で変形後の直和全体が生成されることまでを証明します。

残る幾何上の論点は、上記の制約を満たす `Each` の証人を全対象で実際に構成すること、さらに直和での全階数から元の接行列の `GridSpan` へ第7章の補正・極限操作を接続することです。既存の `Repeat.lemma810` は抽象的な列の一般性を与えます。基底の交わりの条件があるところで直接適用できるかは追加の証明を要します。前回の `changed_basis_required` があるため、変更前の点配置の全小行列式非零をそのまま流用していません。

## 射影と列の指定

第79段階の入口を `work/U2Final79.lean` の `High77.atAll79` とし、同じ中心域で `UniformResult79` を得ました。`atAll8` は上の具体例に対する強化版です。補題 8.10 の既存の Lean 版 `Repeat.lemma810` の条件は、記号を同ファイルに合わせると d+1<K、K+3≤p、3q+1≤p−l、2(p+e+q)≤5l です。共通枠の繰り返しを扱います。以下の射影条件の下で任意に全成分を選べるとは仮定していません。

1. `U2Lifting79.lean` の `Receiver79.lifting` は線形写像 Q と候補 L に対する持ち上げの必要十分条件です。元の全空間、W、重み付き対角変換を施した E、後二者の交わりについて、順に Q(U)、Q(U∩V)、Q(U∩H)、Q(U∩V∩H) に像が入るかを調べます。`U2Keep79` と `U2LiftEach79` は射影を決定する点群を元のまま残します。`U2Target79.brings_all` は商での各受け手の候補から `Each` を導きます。
2. `U2Vand79`、`U2Odd79`、`U2Uniform79` は、第24稿 8.64 節の指定座標を扱います。2d<p のとき、先頭 p 個の点で sᵢ−y の 1,3,…,2d−1 乗を取り、その他は 0 とします。重み (sᵢ−y)⁻¹ を掛けると 0,2,…,2d−2 乗になります。指定位置 I を除いた後も p−|I|≥2d なら、異なる傾きから作るヴァンデルモンド行列で独立です。2d≥p のときは元の構成を使い、基本点の指定数を 0 とします。
3. `U2Incidence79` から `U2Strong79` は、この選び方と共通列・追加列の最大階数を両立させます。`U2Basic79`、`U2Modify79`、`U2Free79` は、固定した受け手ごとに、消す群を除く全群の指定列を同時に動かします。群 j で指定できる基本点は任意の max(pⱼ−2dⱼ,0) 本までで、基本点以外はこの枠に数えません。W と重み付き E 上の写像の値、選択のない群、射影を保存します。`Receiver79.widths` は式 (86) の第2の場合に必要な v が全群のこの枠内であることを示します。ここで変更できるのは線形条件を満たす候補です。変更後の全列の独立性はまだ別の条件です。
4. `U2Hall79`、`U2Tail79`、`U2Criterion79` は、通常列の残りの第三方向を存在量化から除きました。中心列の張る空間を S、通常列 j が取り得るベクトルの集合を Dⱼ とします。各 j から一本選んで全空間 X を生成できる必要十分条件は、すべての部分集合 I について次式が成り立つことです。

   $$\dim X\leq \dim\left(S+\sum_{j\in I}\operatorname{span}(D_j)\right)+|I^c|.$$

   `Receiver79.hall_iff` は空でない各 Dⱼ に対して両方向を証明しています。`Receiver79.by_rank` は商での条件 `QuotientChoices` と `RankChoices` の同値です。`realize_by_rank` が後者から `Glue78.Relax.Realized` を導きます。

## 部分集合ごとの個別検査

最新の入口は `work/U2Final80.lean` の `High77.atAll80` です。上記と同じ中心域について、列を自由に動かせる共通の旗を取り、次の三つを同じ配置について証明しました。

1. `Pieces80.QuotientTests` から `IndependentTests` が従います。各受け手 i、各部分集合 I ごとに商上で L、速度、第三方向を個別に選んで当該不等式を一つ証明すれば足ります。`U2QuotTests80.lean` の `of_old` は従来の条件からもこの条件が従うことを証明します。
2. `IndependentTests` と `Pieces80.Reduced` は同値です。`U2Test80` と `U2Moving80` では、第二方向、速度、第三方向を同時に動かしたとき、各不等式を成立させる小行列式の非消滅が開条件になることを確認しました。`U2Pieces80.interchange` が、部分集合 I ごとに異なる三種類の変数を選ぶことと、全体で一つの候補を選ぶことを結びます。旗と傾きは固定します。各群の線形制約を保ったまま多項式の非消滅条件を同時に満たします。
3. `Reduced` から `Glue78.Relax.Realized` が従います。`U2ManyTests80` と `U2Available80` では、部分集合 I のうち、実際の点番号を用いて別々に指定できる r 本があり、r≤K と rℓ+|Iᶜ|≥Kℓ が成立する場合を扱いました。この r 本の第二方向に標準基底を割り当てると rℓ 次元が得られます。|Iᶜ|≥Kℓ なら r=0 で十分です。`U2Reduced80.already` はこの条件 `Available` の下で対応する不等式を証明します。`exact_reduction` は列指定の自由度があるとき、残る `¬Available` 上の個別検査と `Glue78.Relax.Each` が同値だと示します。

未証明なのは、`¬Available` に属する各部分集合について、対応する次元不等式と線形制約を満たす候補があることです。式 (86) の指定本数の証明だけではこの全称命題は従いません。ほかに、中心域の外の残余と、元の接行列への接続も未証明です。

## 有限表の検証

`fabproof/Tables79.lean` が現版です。5,823 例に `added79.csv` の 14 例を重複なく追加しました。各辺の大きさは `a,b,c`、期待ランクは `r`、サイズは `volume=abc` に記録しています。追加分のうち a=5 の 4 例は四元体、他の 10 例は二元体を用い、消去証明から `GridSpan a b c (expected a b c)` への既存の持ち上げを適用しました。

- `Tables79.count` と `Tables79.covered` は明示的な有限集合 5,837 件の濃度と各要素の証明です。`exact_count` は元表 56,018 件からこの集合を差し引いた濃度 50,181 を証明します。この差集合には別の一般定理が適用可能なものが含まれます。元の U2 の未証明件数とは一致するとは限りません。
- `Tables79.below` は `CertificateScope.finite a b c` の下で abc < 2250 の全域を証明します。`fabproof/Frontier79.lean` の `rest_iff` はこの有限表に対応する `Endpoint.H2` と `Rest` 上の全称命題の同値です。`minimum` と `edge5` により、この `Rest` の最小体積は 2250 で (5,15,30) が一例です。原予想への反例ではありません。
- `Tables78` と `Frontier78` は途中段階の 5,833 例と境界 2240 を記録するために残しました。追加の 4 例は (5,14,32)、(7,10,32)、(8,10,28)、(6,11,34) です。添付版の WORK78 と FAB78 が今回のモジュールの検査順です。

## FA と FB

`fabproof/Thin78.lean` の `Box78.FA78` と `Box78.FB78` は、それぞれ `Box193 (part A)` と `Box193 (part B)` を証明します。`part S` は S のうち、a または b が 2r を割り切るものと、次の二軸判定が成功するものです。

c を `smallRankHigh0225 a b r` とし、(x,y) を (a,b) または (b,a) とします。s=⌊x/2⌋、m=⌊r/s⌋ としたとき、x=2s、r=sm+1、かつ xyc−(r−1)(x+y+c−2) が s または x なら成功です。`pair_exact` が、元の窓の条件と両軸の非整除の下で既存判定との同値を示します。`Box78.fab78` が残余を `thin A` と `thin B` に限定します。

- `fabproof/Union78.lean` の `count78` と `grids78` で 4,125 件と 8,192 件の非交和 12,317 件をカーネル内で数え、各行のランクと `GridSpan` を証明しました。`Original.certified_away80` はいずれも `thin` の外にあることを示します。これら全行について、元の FA または FB に属するための全条件を確認したわけではありません。
- `LargeBox78.csv` には 571,886 行があり、Lean の実行プログラム `ReadBoxes78.lean` が算術判定、キーの狭義増加、件数、第一軸 263,008 件、第二軸 308,878 件を検査済みです。各行の成功を証明に変換する定理は `certified_grid` です。CSV 全行の成功や全探索の完全性を一つの Lean 定理としては証明していません。各表の件数は足し合わせられません。

## 検証と復元

本追補は Lean 4.33.1 用です。リポジトリの研究ブランチは `research/h3-u2-20270101` です。今回の Lean 証明を含む 191 モジュールはコンパイル時の警告をエラーにして型検査し、各モジュールを `leanchecker -v` で再検査しました。ワークフロー上で別に実行した CSV 読み込みプログラムは含めていません。`#print axioms` の記録は `propext`、`Classical.choice`、`Quot.sound` の範囲内です。今回の証明に新しい公理、未証明項、ネイティブ判定はありません。

1. 同じ作業ディレクトリに下表の累積版と前回追補を順に展開し、最後に今回の `U2_Actual78.zip` を重ねます。以前の環境の `rt`、`math`、`restore` を再利用できます。環境を復元する場合は累積版の `hashes` に記載のランタイム、Restore、Mathlib の 3 ファイルを data に置き、`bash verify5823.sh restore` を実行します。今回の ZIP はこの 3 ファイルを同梱していません。
2. `bash verifyActual78.sh hash` は親を含む整合性を検査します。`bash verifyActual78.sh replay` は主要定理を含む 10 モジュールを、`bash verifyActual78.sh all` は今回の 191 モジュールを再検査します。全再検査には大きな行列の消去を含みます。
3. GitHub の `SourceActual78.zip` はソース、証明書、ログ、生成コードを収録した軽量版です。単体で `bash verifyActual78.sh source` によりハッシュを確認できます。上記の親と環境がある状態で、別の展開先で `bash verifyActual78.sh rebuild` を実行すると今回のオブジェクトを作り直せます。`bash verifyActual78.sh rows` は必要なら CSV を再生成し、SHA-256 を照合して Lean で各行を再検査します。

| 先に展開するファイル | SHA-256 |
|---|---|
| U2_FAB_5823.zip | `536cab505dde0825f3fea2de2568129bb4ddc163632fa10b96d8fb2ea672f875` |
| U2_SharedBasis_77_86.zip | `530401ea5dbf95bdf2a797103c71816beec9f790e1ad68b2de5253586bd8364d` |

