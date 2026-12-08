# Friedland予想：共通第一方向の制限を越える検出定理と両偶奇の尾部

2026-12-08 JST。対象は
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`。
本成果は独立点検を終えた数学的証明と厳密計算の記録です。
新しい幾何学的定理のLean形式化、対象予想全体の解決、公式採択は主張しません。

## 最も強い結論

奇数 a>=257 に対し、

\[
r=R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil
\]

とします。mの偶奇にかかわらず、

\[
\boxed{m\ge\left\lceil\frac56a^2+\frac{11}{18}a+13\right\rceil}
\]

なら、ちょうど r 個の実際の因子の三組で、元の三つの接空間方向が
\(\mathbb C^a\otimes\mathbb C^m\otimes\mathbb C^m\) 全体を張ることを示しました。
したがってこの範囲で期待される generic rank に到達します。
因子の各座標は \(\{0,\ldots,2am^2\}\) 内に選べ、対象テンソル T を
全称量化する前に固定できます。最大テンソル階数がgeneric rankに等しいという主張ではありません。

正確な十分閾値は、h_nu=(a+nu-2)/2、

\[
Z_\nu(g)=ah_\nu^2-\frac{\nu a+g}{4}(a+2h_\nu-2),\qquad
M_\nu(g)=h_\nu+2\left\lceil\frac{Z_\nu(g)}g\right\rceil,
\]

\[
G_1=4\lfloor2a/5\rfloor-a,\qquad
K_3^+=\min\left(\left\lfloor\frac{41a-116}{45}\right\rfloor,
                         \left\lfloor\frac{10a}{11}\right\rfloor\right),
\quad G_3^+=4K_3^+-3a,
\]

\[
T_+(a)=\max\{M_1(G_1),M_3(G_3^+)\}
\]

です。全ての奇数 a>=277 では T_+(a)=M_1(G_1) まで簡約できます。
257<=a<=275 の10個の奇数は厳密な有限表で確認しています。
この区間の a=265,275 ではこの等式は成り立ちませんが、上の一様十分条件は成立します。

| a | 作業前の両偶奇の十分閾値 | 今回の T_+(a) |
|---:|---:|---:|
|257|65,666|55,210|
|259|67,222|55,777|
|301|87,791|75,018|
|501|238,735|208,362|
|1,001|922,791|833,390|
|10,001|90,222,397|83,333,890|

作業前は旧閾値と直前の9/10尾部の小さい方を採っています。
過去の全ての帯状の保証、片偶奇の保証、個別の形式はそのまま併用します。
この表は歴史的な全結果の和集合に対する最適性の主張ではありません。

## 証明の中心

[FULL_UNIVERSAL_DETECTOR.md](FULL_UNIVERSAL_DETECTOR.md) は、正の
gamma=a (mod 4) と所定の epsilon=0 または4に対して

    45gamma<=29a-464, 11gamma<=7a-epsilon

を満たす全gammaについて、適切な共通mixed tupleが存在し、その実際のcore conormalの
**任意のgamma次元部分空間**を、ある実際の幅2のheadが検出することを証明します。
headは部分空間に依存して構いません。因子、mixed correction、点数は元のものです。
特に5gamma<=3aの全範囲を含みます。小gammaでは継承した構成、大gammaでは新しいpaired構成を使い、
特殊な構成間で開性を逆向きに移すことはしません。

主な新しい構成要素は次のとおりです。

1. [関係空間の分類](relations/SHARP_RELATION_STRATA.md)。
   多項式関係空間が二点評価の次元上限に達する場合を一般に分類し、
   以前のincidence評価で余分に数えていた自由度を除きました。
2. [11次元の局所定理](relations/ELEVEN_LOCAL_COLUMN_THEOREM.md)と
   [結合した10次元の局所定理](controls/TEN_LOCAL_COLUMN_THEOREM.md)。
   同じ第一添字には同じベクトルを使う制約を保ち、全ての繰り返し型と任意の許容指数を扱います。
   最大列数で全指数が等しい場合だけは次元上不可能であることも特定します。
3. [順序を保つ配分と行列式](relations/GLOBAL_ORDERED_ALLOCATION.md)。
   局所的に許される配分を作るだけでなく、多重次数と先頭項を使って、
   全体の行列式の係数が相殺しないことを証明しました。
4. [8次元の結合構成](relations/EIGHT_LOCAL_COLUMN_THEOREM.md)。
   epsilon=4の境界d=gamma-delta=-1,0を埋め、整数の余剰次元に抜けを残しません。
5. [第一方向のstripe全体の構成](first_stripes/FIRST_STRIPE_CLASSIFICATION_AND_RECEIVERS.md)。
   共通reserveの外の方向と、epsilon=4で必要なW0/W方向を実際に検出します。
   出力がゼロのperfect4ブロックを、この用途に流用する誤りを避けます。

[FULL_THREE_FIFTHS_TAIL.md](FULL_THREE_FIFTHS_TAIL.md) は、この全平面定理から、
天井関数の全ての繰り上がり、正確な点数、固定整数因子の量化まで導きます。
[主定理の独立監査](FULL_UNIVERSAL_INDEPENDENT_AUDIT.md)、
[別の主定理監査](relations/FULL_UNIVERSAL_INDEPENDENT_REVIEW.md)、
[尾部定理の独立監査](relations/FULL_TAIL_INDEPENDENT_REVIEW.md)は対象本文のhashを記録しています。

## 計算とLean検証

計算は一般証明の代用ではなく、式の転記、全ケースの個数、局所行列の実体の確認です。

- [FULL_ASSEMBLY_CHECKS.json](FULL_ASSEMBLY_CHECKS.json)：346,856個の許容パラメータ組と
  49,873個の次元の端点、全7ケースの点数・reserve・余剰の整合を確認。
- [THREE_FIFTHS_ARITHMETIC_CHECKS.json](THREE_FIFTHS_ARITHMETIC_CHECKS.json)：
  正確な閾値とcritical ceilingの算術を確認。
- [原方程式の検査](controls/FIRST_STRIPE_RAW_AUDIT.md)：20個の正のactual-factor witnessと
  2個の意図した失敗を確認。失敗は構成方法の制限であり、予想の反例ではありません。
- 各局所定理のJSONとPythonは有理数・整数または記号計算による再現手順を含みます。

承認された[PR 1](https://github.com/miracleyacchi-lab/open-math-research/pull/1)は
merge commit `6c5a91cbc90d993148b9e76510fb50fcc4479fd7` でmainに取り込み済みです。
[mainの実行47989506823](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47989506823)
はstrict build、kernel recheck、axiom auditを全て通過しました。
このcommitでは262 active modules、1,736監査対象宣言です。
許容公理はpropext、Classical.choice、Quot.soundのみです。
さらに後続の[実行47990300988](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47990300988)
も成功しました。検証commitは `89dae0179772864c9f9167bedbd474ffaa45ff0e`、
263 active modules、1,739監査対象宣言で、同じ三つの厳格な検証を通っています。
これは全研究プロジェクトを含む宣言数であり、新しいFriedland定理の個数ではありません。
詳細は [LEAN_ENVIRONMENT_STATUS.md](controls/LEAN_ENVIRONMENT_STATUS.md) と
[実ログ・metadata](controls/MAIN_MERGE_VERIFICATION.json)にあります。

今回新しい幾何学的証明のためにactive Leanを変更していません。
SparseRootNormなど既存active補題の検証成功と、新しい全平面定理の形式化は別の範囲です。
並行更新で加わったCollisionDifferenceも、この後続の検証に含まれます。

## 過去の研究との関係・読み方

[HISTORY_AND_LITERATURE.md](HISTORY_AND_LITERATURE.md) は、直前の全履歴・文献監査を引き継ぎ、
今回の改善と作業中に追加されたcollision-normalized-jetsの違いを記録しています。
前回の索引は1,322の旧パスから1,105の異なる内容への対応と41チャット記録を照合済みです。
それは全アーカイブの再証明や全世界の未公開研究の網羅を意味しません。

局所原稿の末尾にある「global allocationが別途必要」「inside-W small projectionが残る」等は、
それぞれの補題を作成した時点の範囲を記録しています。
これらは本bundleのGLOBAL_ORDERED_ALLOCATIONおよびFULL_UNIVERSAL_DETECTORで解消しました。
独立監査のhashを保つため、局所本文の歴史的な範囲記述は変更していません。

現在の未解決事項は [OPEN_TASKS.md](OPEN_TASKS.md) にあります。
特に、保証より小さい幅を含む対象予想全体と、新しい幾何学的連鎖のLean形式化が残ります。

## 再現と版の固定

`python Friedland/Research/2026-12-08/beyond-common-reserve/verify_bundle.py`
は本文・監査・検査結果のhashと、固定したGit commitから読む継承入力を照合します。
過去の証明の依存を可変な最新root importに結びつけず、記録したsnapshotで検証します。
個別の再計算は同梱Pythonを実行してください。記号計算にはSymPyを使います。

完全な論証は上記Markdown本文にあり、検算だけを根拠に全次元の結論を付け加えていません。
