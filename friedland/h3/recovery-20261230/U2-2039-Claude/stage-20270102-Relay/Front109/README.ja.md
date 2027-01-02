# 長方形 H3 の U2　有限表109行と中央域の同時実現

2027年1月2日。Lean 4.33.1、名前空間 RectangularH3.U2Jan。研究用の最終定理 claudeU2Closed は未証明です。各範囲の最新の同値定理は work/U2Front109.lean にまとめました。旧 README.ja.md と previous/ の件数や残余はそれぞれの保存時点の値です。

## 今回の結論

L=a+b−2、c=L+t、R=⌈abc/(L+c)⌉、m=⌊R/a⌋、D=2m−b とします。期待階数と R の一致には LowLayout.expect を使います。引き算のある判定は Lean の自然数上の演算です。GridSpan は格子上で必要な接空間が全空間を張ることを表します。

- Boundary.Core は 5≤a≤8、2001≤b、5≤t、t+6≤L、19226≤b ならば b<4t+540、さらに b≤19225 かつ t<610 かつ D<260 となる場合を除外するという条件です。
- Core の中で、100t≤48b または 2t+92≤b のとき GridSpan a b c (expected a b c) を証明しました。Wider.up_to48 と Wider.near は Edge の除外も、合同条件も、幾何学的実現の仮定も要求しません。例えば (7,20000,29959) です。
- CertificateScope.short のうち、2001≤b かつ 14b≤t² のものを Short73.from_short で全て証明しました。この結果により旧 ShortLeft の第3分岐を取り除けます。
- 有限表の全56,018行に対し、109行の直接証明を収録しています。体積 abc≤1959 の表内の全行が含まれます。
- 高側では式（77）と、対応する差商列の極限からの復帰を High77.returns で構成しました。通常列と差商列を合わせた最終階数は未証明です。

## 同値定理と残余

| 定理 | 左辺 | 右辺に残した範囲 |
|---|---|---|
| Front109.finite_iff | Endpoint.H2 | Advance109.rest に属し Narrow.Left が成り立つ行で Endpoint.Radial を示す |
| Front109.short_iff | CertificateScope.short の全域で GridSpan | ShortLeft のうち b≤2000 または t²<14b で、さらに Latest.Miss となる行で Endpoint.Radial を示す |
| Front109.central_iff P | 追加条件 P を満たす Core かつ ¬Edge の全域で GridSpan | 同じ P を満たす Outer のうち 48b<100t、b<2t+92、High77.Returns、Latest.Miss を満たす行で GridSpan を示す |

Outer と ShortLeft は U2Submission、Core と Edge は U2Boundary、Miss は U2United に定義しています。Miss は全ての非負整数 z で Exact73.checkAt が失敗することを意味します。これは十分条件です。Front109.miss_of_size は m<3(D+2)+2 なら全ての z が失敗することを示します。

Front109.small_example は (a,b,c)=(8,41,78) が Small に属することを証明します。Front109.upper_example は (a,b,t)=(8,20000,13337)、すなわち (a,b,c)=(8,20000,33343) が Upper に属することを証明します。後者では High77.returns8 も成立します。これらは残余が空でない証拠です。GridSpan を否定する主張は含みません。

## 第24稿 §8.44–8.48 と今回の追加証明

1. U2Reverse と U2Twins で、互いに反対を向く2群の関係を対応付けます。向きごとの本数が大きい側の行を残し、少ない側を異なる逆向きの行に一つずつ割り当てます。同数の場合も向きを一意に決めます。
2. U2DualRows と U2ShapeMain で、対になった2行の和を一つの関係として使います。patch_fits は各々の行き先の群の外で元の係数が復元されることを示します。共有前の関係をただ削除する手順では成り立たない条件です。
3. U2MainCuts と U2MainHall で全ての群の部分集合に対する Hall 条件を証明します。2群だけの場合の必要本数は両方向の大きい方になります。U2MinorInverse、U2PickTwin、U2CoreCells、U2JointStart は対応する右逆行列と受け手ごとの射影を構成します。
4. U2Exchange73、U2TiedFeed、U2SharedSeats で式（73）の補間を満たす通常列と星の列に、共有関係を課します。U2JointChart で局所的な階数条件と射影条件を結合します。U2JointAdjacent は隣接する2群の全射性も同じ共有関係で証明します。
5. U2LiftJoint の Relay.Plan.from_joint で全受け手の条件を元の格子の問題へ戻し、U2WholeLow の LowLayout.grid_all で算術と接続します。U2CentralFinal の Latest.central_iff は任意の追加条件 P で中央域の残余を高側だけに還元します。

U2Band48、U2NearHalf、U2Sides48、U2Direct48 では p、q のずれを加法的に抑え、Wider.above43 で 43b<100t かつ上記の帯域に入る場合も直接証明しました。旧手法で全288通りの調整に失敗した (5,2001,2671) と (6,2001,2672) は Latest.two_endpoints で解決済みです。

## 補題8.10 と高側の幾何

補題8.10 は前の保存版の work/U2Lemma810.lean にある Repeat.lemma810 と lemma810_exists です。今回の U2Front109.log で依存公理を再確認しています。第24稿の原文は base/reference/Friedland-V24.tex です。原文の SHA-256 は 786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7 です。

U2Global86 の Repeat.Fill.Shared.ordinary86 は Core、¬Edge、43b<100t の下で Ordinary86 を証明します。U2Labels86、U2Assign86、U2Order86 で群と点の添字を Fin R に対応させます。U2Chart86 と U2Quot86 で選んだ群を消す全射と核を扱い、U2Minor86 で全受け手に共通な第二因子と第三因子の行列によって通常列に関する階数条件を同時に満たします。

1. U2Keep77、U2Send77、U2Eq77、U2Place77 は、必要な交わりだけを保って部分空間を延長し、基底変換で所定の二交空間に移します。U2Slots77、U2Diagonal77、U2Incidence77 で、基本点だけに台を持ちどの単独座標も含まない W と、その部分空間 W′ を構成しました。星があるとき h=d−r、なければ h=0 です。D₀W の商での階数は d、D★W の階数は d−h で、星があるときは r です。
2. U2Open77、U2Any77、U2Address77、U2Linked77 では、三重交差を積空間上の階数に変換し、通常列の階数条件を満たす行列 Y、Z と同じ群空間 Uᵢ 上で全ての式（77）を実現しました。High77.joint がこの同時存在を示します。
3. U2Speed77 と U2Motion77 は第24稿の式（54）の和を直接扱います。基本点では B 成分が消え、外側では η 倍した列が −P_B Ψ D w に一致します。星の点で消える係数は正確に W′ です。
4. U2Limit77、U2Restore77、U2Choice77、U2Entries77 で、基本点と星を固定して残る傾きを一変数で分離します。各列の分母を払って小行列式を使い、有限個の検査で同じ傾きと非零の η を選び、極限での階数以上を保ちます。速い列では η を掛けて残る B 成分だけに、衝突時の正則性を課します。
5. U2Assembly77 の High77.returns は Core、¬Edge、43b<100t の全域で、各群に共通の W、W′、Ψ を選びます。Assembly.restore はこの選択を固定した上で、任意の有限個の列検査と各群の速度に対し、同じパラメータで階数を保つことを示します。

**未証明の箇所**　Coupled は群空間 Uᵢ を共有します。通常列の行列 Y の各行と、式（77）の Ψᵢ が単位ベクトルを送る先との一致までは示していません。各群で基底を変えた後にも通常列と差商列の必要な初期階数を同じ配置で確保し、補題8.10 の局所変数と整合させる必要があります。また、Assembly.Cell の線形写像と固定列を実際の接空間に由来するものに指定し、§8.50–8.51 の本数と階数を検証して残りの極限を経て GridSpan へ戻す接続が残っています。極限からの復帰だけでは初期階数の下界は得られません。

## 有限計算

- U2Advance109 の Advance109.all_certified、small、minVol と first_unlisted により、直接証明した109行を除く集合は55,909行で、最小体積は1960です。(5,14,28) はこの最小体積で Narrow.Left にも属します。55,909 は Narrow.Left で絞る前の数です。元の U2 の未解決件数を表す数字としては使えません。
- 旧版の92行に二元体での13件と拡大体を二進行列に展開した4件を加えました。拡大体の4件は (5,15,25)、(5,13,29)、(5,14,27)、(5,16,24) です。外部探索で選んだ整数列とピボットを実際に Lean へ渡し、消去を分割してカーネルで検査しました。cases109.csv は個別のモジュール名、期待階数、体積の一覧です。
- U2Exact73、U2Test73 の Exact73.sound は表の各行・行の組の算術条件を判定する checkAt の成功から GridSpan を得ます。U2United では旧 ShortLeft に属する (5,51,71)、(6,51,72)、(7,63,90)、(5,120,175)、(6,116,170)、(7,143,210) も証明しています。これは上記109行とは別の集合です。

## 提出状況と保存

[公式PR #434963](https://github.com/lefttosolve2/open-math-agents/pull/434963) は4枝への分割と H1 の証明です。今回の追補は研究用で、公式の H2、H3、H4 の全域、旧経路の originalOfTables と original18 への接続、claudeU2Closed の無条件証明は残っています。各枝の定義域の相違と既提出分の検査条件は previous/submission.md、提出済みの原本と照合記録は submit/ にあります。

[基礎版のコミット](https://github.com/miracleyacchi-lab/open-math-research/commit/412e0a7f47dcfd12aa15d80e10f69ac78d5ad232) と [追補の前版](https://github.com/miracleyacchi-lab/open-math-research/commit/18885818d1cdf4fade06676fe4805be12cee9e57) に対応する履歴を含みます。現在の版の検査手順は START_HERE.ja.md にあります。
