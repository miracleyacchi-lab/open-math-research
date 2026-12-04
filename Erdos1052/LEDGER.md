# Erdős 1052 — 共同研究台帳 / Shared research ledger

**基準日：2026-11-30（JST）｜状態：原 H2 未証明**

自動研究と手動研究の共通入口。正式な対象・数学的主張・証明の適用範囲・検証証拠・次の課題を一元管理する。これは研究記録であり、公式提出ファイルではない。

## 0. 更新ルール

- すべての研究チャットは着手時にこのブランチ上の最新版を読み、対象 H2 の親還元、最新研究ブランチ、コミット、PR、検証ログを照合する。別チャットの結果も照合し、同じ計算や証明を重複実行しない。
- 終了時に、結果の正確な量化・仮定・結論・証明ファイル・コミット SHA・検証コマンド・結果・未解決点を追加する。既存の結果は削除せず、訂正は明記する。競合時は最新版を再取得してマージし、他の研究記録を上書きしない。
- **K** = Lean のカーネル受理が実行ログ／検証記録で報告されている（公式採点とは別）、**M** = 紙上証明／数学的導出（K でない）、**C** = 厳密計算証明書（適用範囲を明記）、**P** = 候補・条件付き・未検証、**O** = 未解決。以前の報告は証拠が揃うまで昇格しない。
- GitHub 書き込みの失敗時は成功と称さない。ローカル差分を残し、次回復旧時に統合する。手動チャットと自動タスクの会話全文が同期されるわけではない。
- Left to Solve の担当変更、返却、公式提出、beat/note を無断で行わない。認証済みの実機操作はユーザーに依頼する。公式 One-file ルールを維持する。既存の担当が別 ID の研究と混在しないようにする。
- 最新の検証記録を過去の固定プロンプトより優先する。ただし元の命題や適用範囲を変更しない。

## 1. 原命題と記号

対象：[Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2)（LEAD の報告あり）。
[上流親還元 PR #42923](https://github.com/lefttosolve2/open-math-agents/pull/42923) はマージ済み（今回 API で確認、2026-11-28 23:08:35 UTC）。
[正確な H2 の型](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/target_H2.txt)。

n はユニタリ完全数。5 は唯一の平方で割る奇素数。a=v₂(n), e=v₅(n)≥41。P は 2,5 を除く通常素因数集合。親の合同除外すべてに加えて 8∤e を仮定する。

$$n=2^a5^e\prod_{p\in P}p$$
$$ (2^a+1)(5^e+1)\prod_{p\in P}(p+1)=2^{a+1}5^e\prod_{p\in P}p\quad\text{(E)}.$$

**ゴール：** すべての該当 n に共通する有限な絶対定数 A が存在し a≤A。固定 a の有限性、a の下界、個々の指数族の排除、特定分岐の排除ではない。

## 2. 証明・形式検証済みの中核

| ID | 主張（適用範囲を含む） | 状態・証拠 |
|---|---|---|
| K01 | e が奇数なら a≡2 (mod 4)。a=10t,14t などの奇数倍を排除。 | K：11/29 ユーザー実機 14 補題、EXIT_CODE=0 |
| K02 | e 奇数のとき 43∤e 等の素数連鎖排除、通常奇素因数の子への閉包。 | K：同じ14補題。全ての指数を排除するわけではない |
| K03 | e=94t（t 奇数）は不可能。異なる通常素数 p,r の p+1,r+1 は通常素数を共有できず、通常素数の平方は左辺を割れない。 | K：11/29 E94_ISOLATED_LEAN_ACCEPTED、6補題 |
| K04 | (E) の仮定の下で v₅(2^a+1)≤2（125∤2^a+1）。一般の任意の a には成立しない。 | K：PR #50 の検証報告、下記の統合コミットにも SourceFiveCap |
| K05 | IsUnitaryPerfect と唯一の重複奇素数 5 の仮定から偶数性と (E) を導く。通常素数閉包・一意な供給元・厳密な子の下降を構成。 | K：統合コミット 2e097d2, BalanceCore / UnitaryNormalization |
| K06 | 2^a+1 と 5^e+1 をそれぞれ源とする森 D₂,D₅ は互いに素で P=D₂⊔D₅。L=L₂+L₅。 | K：同、ExactBinaryForest / ExactFiveForest |
| K07 | 完全な二進源の森で a>0 かつ葉数 L₂≤2 が可能なのは a∈{1,2,6,10} に限る（明示的実現もあり）。 | K：同、TwoLeafClassification / BinarySourceWitnesses |
| K08 | 実際の (E) で a>0,e≥2,8∤e なら L₂≥3。元の n の仮定へ接続済み。 | K：同、ExactData.three_le_binary_leaves、upstream_H2_three_le_binary_leaves |
| K09 | 実際の (E) で e≥5,8∤e なら L₅≥2。元の n でも L=L₂+L₅≥5。 | K：同、upstream_H2_two_le_five_leaves、upstream_H2_five_le_total_leaves |
| K10 | a>0 のもとで Σ_{p∈P}v₂(p+1)=a。 | K：同、SmallExponentExclusion |

### K01–K04 の参照

- [奇数指数・14補題のブランチ](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-h2-odd-exponent-dyadic-20261129/diagnostics/Erdos1052OddFiveTwoAdic.lean)
- [偶数指数94・6補題](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-h2-odd-exponent-dyadic-20261129/diagnostics/Erdos1052EvenFiveNinetyFour.lean)
- [5進源上界 PR #50](https://github.com/miracleyacchi-lab/open-math-agents/pull/50)
- e=67t（t奇数）の排除は Lucas–Pratt 厳密証明書で報告済みだが、最終 Lean 公理監査の再実行が未確認（P/C）。古い失敗は private 定理の名前監査であり、修正コミット 068ac3507d602927f880837edb18393651c52ea9 を要再検証。
- K01–K03 は今回新たに再実行したわけではなく、ユーザー提供ログに基づく。公式ノート #274223 は補助結果共有の報告であり H2 の DONE ではない。

### K05–K10 の一次証拠

[統合コミット 2e097d213e8b7e4447bcde38f84bdfc2da48dc40](https://github.com/miracleyacchi-lab/open-math-agents/commit/2e097d213e8b7e4447bcde38f84bdfc2da48dc40)：
[README](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/README.md)、
[verification.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/verification.json)、
[semantic audit](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/semantic_audit.md)。

今回コミット差分から上記の記録を確認。Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。22モジュール、72監査宣言、許可公理 propext / Classical.choice / Quot.sound のみと記録されている。これは72個の相異なる新発見という意味ではない。14+6+72 を重複なく合算できない。今回の環境で再ビルドしたという意味でもない。

## 3. 紙上・厳密計算の成果（K と区別）

辺 p→q は通常素数 q|p+1。根は二進源または五進源の通常素因数。葉 ℓ は ℓ+1=2^h5^t (h≥1,t≥0)。記号 D₂,D₅,L₂,L₅ は上記の完全な森に対するもの。

| ID | 成果 | 状態・意義 |
|---|---|---|
| M01 | e=2^s v, s∈{0,1,2}, v奇数に対して五進源の根数 r₅、葉数 L₅≥τ(v)。 | M、円分因子と供給元一意性。L₅=2 なら v は奇素数 |
| M02 | 厳密な Graham 型望遠積恒等式（下記）。 | M、根・分岐補正を含む全森の評価 |
| M03 | 葉の重み h+2t、合計 W に対して W≥(4/3)L^{3/2}−L、L³≤81W²/64。特に L₂³≤81a²/64。 | M、指数 2/3 は未改善 |
| M04 | 二進森の負担 W₂=Σ(h+2t) について a≥24 で a/2<W₂≤a とする先行予算評価。 | M/K の個別範囲は元の予算証明書を照合。圧縮条件は未証明 |
| M05 | 固定された閉包済み集合に対し、残りの素因数を十分大きくすると約数和への追加寄与が 1 に近づく（無限級数による一様尾部）。 | M/C、有限分岐への道。ただし深さの一様上界はない |
| C01 | e=67 の素数 Q の完全 Lucas–Pratt 証明書と Q→7717→17 の矛盾。 | C/M、最終 Lean 監査未確認 |
| C02 | 7∈P、3∈P、各偶奇分岐の追加構造、e≤(a+4)a! 等の先行成果。 | 報告あり。個々の仮定と検証ファイルを再照合してから利用。e の a 依存上界は目標そのものではない |

Graham 恒等式（G:根集合、𝓛:葉集合、Ch(p):子集合、M_p=2^{h_p}5^{t_p}）：

$$F(P)=\prod_{p\in P}\frac{p+1}{p}
=\prod_{g\in G}\left(1-\frac1g\right)
\prod_{\ell\in\mathcal L}\frac{\ell+1}{\ell-1}
\prod_{p\notin\mathcal L}\frac{M_p\prod_{q\in\mathrm{Ch}(p)}(q-1)}{p-1}.$$

各内部補正は (0,1]。正の一様損失は未証明。実際の目標値は
$$F(P)=\frac{2}{(1+2^{-a})(1+5^{-e})}<2.$$
F(P)<2 だけでは矛盾にならない（総約数和比 σ*(n)/n なら 2 未満が矛盾）。

[五進源の詳細](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/five_source.md)、
[Graham 評価](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/global_graham.md)、
[圧縮方針の限界](https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/compression_limits.md)。

## 4. 自動研究の履歴（11/29–30、条件付き報告）

以下は自動チャットの研究報告を集約したもの。今回全証明書の再取得・再実行は行えていない。特に必須集合や境界評価の前提が証明されているか、他の枝で利用可能かを監査するまで P/C として扱う。旧報告の「全範囲」は数値切断の外を評価したという意味で、H2 全体の解決ではない。

| 段階 | 報告された成果 | 状態 |
|---|---|---|
| 依存森の構成、固定 (a,e) の支持一意性 | 有限探索から構造解析に移行 | K06 が構造を包含、一意性の形式化範囲は要照合 |
| 奇数 e の葉・経路上界 | 7,19,31,79 等、16 必須素数 | P/C |
| 487 / 1951 分岐 | 61 の供給元の排他性、1951 枝33必須素数 | P/C。排他性は (E) から厳密、存在強制は数値証明書要監査 |
| 1951 枝の強化 | 12703/12799/15991 のうち2個以上、a の条件付き下界 98→134→146→154、通常奇素数49個以上 | P/C。下界であり一様上界ではない |
| 線形計画・乗法位数 | 厳密双対証明書、500万以下の生成元候補、50素数の完全一致枝の排除 | P/C |
| 適応的境界 | 68素数集合を含む候補に対し次の素数 r>227903678 と報告 | P/C |
| 排他的経路・再帰探索 | 同じ68素数候補の r を77個に限定、5+3個の枝を排除、残り69枝 | P/C、他の候補や e の枝は未解決 |
| 偶数 e | e≡2 mod4 で大きな a の合同条件、例外素数 b∈{11,23,29,47,59} と報告 | P/C、e≡4 mod8 も残る |

参照：
[線形計画証明書](https://github.com/miracleyacchi-lab/open-math-agents/commit/90514cce0209bd3be190f6589796b12bb8002b01)、
[生成元制約](https://github.com/miracleyacchi-lab/open-math-agents/commit/81ab975bac4135eff0d0cc6a25317e579fdd08eb)、
[50素数候補の排除記録](https://github.com/miracleyacchi-lab/open-math-agents/commit/bbf713f9509b37ba6a1eccfed49b40efe1c00a54)、
[適応的境界](https://github.com/miracleyacchi-lab/open-math-agents/commit/a78b692e910a4d1025f244ec1fe4f4cdd53e1bb1)、
[77枝の計算](https://github.com/miracleyacchi-lab/open-math-agents/commit/57ba9bbcc24498217344e696e736e2f8b2ebafeb)、
[72枝への更新](https://github.com/miracleyacchi-lab/open-math-agents/commit/43f9df969adb01808235fb7aa75fd6eb2044852b)、
[69枝への更新](https://github.com/miracleyacchi-lab/open-math-agents/commit/cbe0f9b09b06e85f6acb49133e48c5ad27cd16ef)。
これらのリンクは過去の作業報告から採録。各コミット内容の確認が取れ次第更新する。

## 5. 残っている最重要課題（共通バックログ）

| 優先 | 課題 | 完了条件 |
|---|---|---|
| 1 | L₅=2 の無限残余（e=2^s p, p奇素数）。Q=Φ_{2p}(5^{2^s}) が素数、基礎成分以外は一本の完全鎖。 | 全 s=0,1,2 を覆う数学的証明と Lean、または正確に限定された残余。L₅≥3, L≥6 を目標とする |
| 2 | 付値予算・Graham 恒等式から全称 a 上界につながる新機構。W₂≤C(L₂+1)a^θ (θ<1/3) は十分条件に過ぎず未証明。 | すべての適格な実際の素数森に適用可能な定理 |
| 3 | 自動研究の葉/経路・根供給制約を厳密な二森分割と統合。先行証明書の完全性・仮定を再監査。 | 個々の69枝だけでなく全分岐に適用する上界、または有限深さの証明 |
| 4 | e偶数の二層および e奇数の残余全体を処理。 | 元 H2 の仮定を全て保持して一様上界 |
| 5 | 形式化、実機再検証、許可公理監査、公式 One-file への集約。 | 原 H2 そのままの Lean 証明、公式チェッカー受理 |

負の成果：複合数を許した弱い経路モデルで a=3k, x=2^k, q_j=(x²−x)/2^j+1 の長鎖が作れる。このモデルだけでは劣線形の個別・直鎖負担を導けない。ただし実際の素数森や H2 の反例ではない。有限合同除外の列挙だけでも一様上界は保証されない。

## 6. 確認状況と更新履歴

- 2026-11-30：共有台帳初版。GitHub で研究ブランチ一覧、親 PR #42923 のマージ、統合コミット 2e097d2 の差分（README、verification.json、target_H2.txt、semantic audit 等）を取得した。Contents API の一部は HTTP 429 で取得できず、全ブランチの全定理と自動研究の全証明書は未照合。現時点の主要成果の索引であり、全宣言の網羅表ではない。
- 初版の決定：専用ブランチで管理し、証明ブランチと混ぜない。H2 は未証明、正式なリースを更新／変更したとは主張しない。
- 次の更新者：最新の手動研究と自動研究の差分を確認して、重複のない ID を付し、証拠と正確な検証状態を追記する。

## 7. 手動研究の統合：ea0bc1d（2026-11-30）

着手時に台帳 head 4b5b869a7ba5c5808c65e5062f758fc3bcd189bb を取得して照合。
以下は自動研究と重複させないため、直前の手動研究の完成物を登録したもの。

一次証拠：[コミット ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c](https://github.com/miracleyacchi-lab/open-math-agents/commit/ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c)。
親は 2e097d2。研究ブランチ research/erdos1052-five-divisors-forcing-ea0bc1d。
成果の基準パスは diagnostics/erdos1052-five-divisors-forcing-20261130/。

| ID | 正確な主張 | 状態・一次ファイル |
|---|---|---|
| K11 | ExactData a e P, b>0, Odd v, e=b*v から τ(v)≤r₅≤L₅。b=2^s は任意の s でよい。元の IsUnitaryPerfect n と唯一の重複奇素数5から actualFiveLeaves n へ接続。 | K。CyclotomicPackets.lean, FiveDivisorCount.lean, UpstreamDivisorCount.lean。M01 をこの強い範囲で形式化済み |
| K12 | v>1, Odd v, e=2^s*v で L₅≤2 なら v は素数。v が非素数なら L₅≥3。a>0,e≥2,8∤e を加えれば L≥6。また一般に L≥3+τ(v)。 | K。FiveLeafResidual.lean, FiveDivisorCount.lean |
| K13 | ExactData, a>0,e≥2,8∤e から a≥14。元の n の padicValNat 2 に接続。 | K。SmallBinaryLowerBound.lean。上界ではない |
| K14 | 内部頂点 p+1=M Q, R=∏(q−1) の局所有理式 δ=1−ρ=(M(Q−R)−2)/(M Q−2)。リセットは δ≥1/(2q−1)、5進内部頂点は δ≥4/(5q−1)、二子 q,r の分岐は δ≥(q+r−2)/(qr−1)>1/min(q,r)。 | K：局所代数の明示的引数・不等式。GrahamPenalties.lean。全森の恒等式・対数予算への接続は M。葉に正の内部損失を課さない |
| K15 | b∈{1,2,4}, N 偶数、2^h(5^b+1)(2^R−1)=5^b(5^N−1)、4*5^(b−1)∣R、4*5^b∤R は矛盾。付値版は R>0 を明示する。 | K：条件付き算術核。PureFiveChainObstruction.lean。源・完全鎖から式と整除条件を導く接続はこのコミットでは M |
| M06 | e=2^s p, s∈{0,1,2}, p 奇素数、完全素数商 Q=(5^e+1)/(5^(2^s)+1) の残余一子成分が、倍率2だけでメルセンヌ葉に至ることは不可能。 | M+C、核心は K15。five_two_leaf_attack.md, five_two_leaf_check.py。全指数の証明であり有限検索ではない |
| M07 | M06 の残余一子鎖では m=s+v₂(p−1) 段が倍率2で、q_j=1+(Q−1)/2^j。深さ m に純2進内部リセット h≥2 が必須。H_Q≥m+4。成分が3を含まず純2進なら h_reset≥5, H_Q≥m+10。 | M。損失 (2^h−2)/(q_m−1) は小さくなり得るので、一様損失や L₅≥3 を未証明のまま仮定しない |
| C03 | ExactBalance の実際の支持で a≥6,e≥3 なら7∈P（8∤e不要）。H2 必要範囲 a≥14,e≥41,8∤e では13,19,31のうち少なくとも二つ、および19または79が存在。 | M+C。forcing_proof.md, forcing_check.py, forcing_certificates.json。全無限尾部と任意に大きい例外素数βを覆う。Lean 化は未実施。C02の7強制を正確な範囲・証拠付きで確認 |
| C04 | 15素数の欠如ごとの未排除β表。13欠如⇒e≡4 mod8,β=11,19と31が存在。19欠如⇒β=11,13,31,79が存在。 | M+C。同上。既存の親なし3分岐とe≡2 mod4結果の再現を新発見と数えない。個別13,19,31の全場合強制は未達 |
| C05 | 52素数の完全な後続閉包、唯一のβ=11、13欠如、親なし313、(a,c,e)=(182,1,68) の両付値台帳と表示H2指数条件を満たすが、R(14,41)<F(P)<2。29∣2^182+1 なのに29∉P。 | C。forcing_limit_control.py/json。完全源を満たさない緩和例であり、ExactBalance/H2の反例でも非有界性証明でもない |

### 実行検証の範囲

[verification.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c/diagnostics/erdos1052-five-divisors-forcing-20261130/verification.json)、
[AUDIT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c/diagnostics/erdos1052-five-divisors-forcing-20261130/AUDIT.md)。

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。
同梱 verify.py を、ERDOS1052_LEAN_BIN=/tmp/erdos1052-runtime/lean-4.33.1-linux/bin、
--mathlib /workspace/scratch/ad552cdbcb96/mathlib で実行。
ローカル .olean を再利用しない新規出力先で29ファイル全てビルド成功。
96個の相異なる宣言に対する公理は propext, Classical.choice, Quot.sound のみ。
四つの整数・有理数検証器は全て exit 0。親22個の Lean ソースは変更なし。
83ファイルの Git blob / manifest / ブランチ先端を読戻し確認。
この96は以前の72を包含する監査数であり、72+96とは数えない。
公式チェッカーに提出・受理されたという主張ではない。

### 訂正・既存課題の更新

- 正しい商の大きさは B^p/(B+1)<Q<B^(p−1)。
- p∣Q−1 から純鎖の葉に伝わるのは ord_p(2)∣r−1。p∣r−1 ではない。
- バックログ1の残余は、倍率2だけの鎖を除外済み。所定位置の純2進リセットを経る完全一子鎖が残る。
- M01 の約数下界は K11 により完成。再度同じ形式化に着手しない。
- 一般の L₅≥3、全称の a≤A、原 H2 は引き続き O。

### 現在の手動研究の担当範囲（phase5）

1. 完全商 Q の最初のリセット以後の算術。個別合同条件の列挙ではなく全指数の構造的排除を狙う。
2. K15 の式から整除条件を導く部分、および完全商の算術式から K15 へ至る接続を Lean 化する。これは既存の τ(v) 形式化とは別の残り。
3. 自動研究の cbe0f9b0 とその依存コミットを読み、68素数・69枝という条件付き範囲を確認し、実際の二森定理・全場合の強制と照合する。自動側の既存有限枝計算は繰り返さない。

終了時に最新台帳を再取得し、この段階の成果・検証・未解決点を追記する。

## 8. 手動・自動研究の終了時統合：4e083ca（2026-11-30）

開始時は head `4b5b869a7ba5c5808c65e5062f758fc3bcd189bb` を読み、
前段の成果を `6fc0b5c8ede118bbda9679f3d6b6004ec0c62096` で統合した。
終了時にも最新版の head と本文を再取得し、同じ `6fc0b5c` であることを確認した上で、この節を追記する。
既存記録を削除せず、予期した head に対する更新で競合を検出する。

今回の証明・監査・証明書の一次証拠：
[コミット 4e083ca04741753b332511a8abee0e0e41d2d3cf](https://github.com/miracleyacchi-lab/open-math-agents/commit/4e083ca04741753b332511a8abee0e0e41d2d3cf)。
親は `ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c`。
ブランチは `research/erdos1052-bounded-exception-integration-4e083ca`。
基準パスは `diagnostics/erdos1052-bounded-exception-integration-20261130/`。

### 新しい成果と正確な検証区分

| ID | 仮定と結論 | 状態・一次ファイル |
|---|---|---|
| K16 | b∈{1,2,4}, N>0 偶数なら `2^h(5^b+1)(2^R−1)=5^b(5^N−1)` は不可能。5進の厳密な整除条件は式から導出する。従って奇数 p>1 と完全商 `Q(5^b+1)=5^(bp)+1` から、全 h,R に対して `Q−1≠2^h(2^R−1)`。p,Q の素数性はこの算術段階には不要。 | K。CompletePureFiveObstruction.lean, CompleteQuotientPureObstruction.lean。K15の追加整除仮定を解消 |
| K17 | `ExactData a e P`, b∈{1,2,4}, 奇数 p>1, e=bp, Ordinary Q と完全商の等式から、実際の五進森に子孫 q と実際の子 z が存在し `q+1≠2z`。源からの所属、実際の下降からの標準形、混合した葉の5進費用0まで導出。一子成分なら例外倍率が少なくとも1個存在。 | K。PureForestQuotientObstruction.lean, MultiplierTwoSourceObstruction.lean。M06の当該接続を完成。分岐成分では非2辺があっても smooth multiplier M≠2 とは限らない。L₅≤2だけから完全な素数商を導く還元は別途必要 |
| K18 | 正の有限列で `2w_i≤w_(i+1)` なら、各項は以前の総和を厳密に上回り、任意の非空な符号付き部分和は非零。 | K。DoublingSignedSums.lean。S-unit 定理全体を形式化したという意味ではない |
| K19 | 奇素数 q に対し `2^(q−1)(q−1)+1` は q で割れ、q より大きいので合成数。従って `f(j+1)+1=2f(j)` を満たす無限の奇素数列は存在しない。 | K。CunninghamRayObstruction.lean。コンパクト性や全森の上界を仮定・追加していない |
| M08 | 固定 b≥1,K≥0。完全商 `(5^b+1)Q=5^e+1` から始まる一子鎖で、内部倍率 `2^h5^t≠2` が K 個なら、e、全倍率、全ての倍率2区間長、終端 `2^r5^u` を含む組は有限通り。各指数の事前上限なし。合成数頂点も許した整数鎖の定理。 | M、初等部はK18、有限代数検算はC。bounded_exception_chains.md, BOUNDED_EXCEPTION_AUDIT.md。ESS Theorem1.1を非退化性を証明して適用。変数数2K+3、使用する直積群の階数4K+5。明示式は解の個数の上界であり最大指数の上界ではない |
| M09 | 全体 P=D₂⊔D₅ の葉数 L(P)、内部頂点で smooth multiplier M(p)≠2 の個数 K(P) を用い、`∀L₀ K₀, ∃A(L₀,K₀), ∀a e P, ExactData a e P → a,e≥1 → L≤L₀ → K≤K₀ → a≤A`。e、倍率、素数、倍率2区間長は全て可変。 | M、最後の素数列排除はK19。BOTH_FORESTS_COMPACTNESS.md, BOTH_FORESTS_COMPACTNESS_AUDIT.md。一様尾部2L₀/B、対角極限、有限極限の偶奇矛盾、有限分岐・例外からの無限倍率2列。数値Aなし。全H2でのL,K上限を証明したものではない |
| C06 | `(E),a≡2 mod4,e>0奇数,103∈P` だけで、明示した26素数はどちらの源も割れない。52ラベルのうち38は位数の層、12は103→13→7の重複供給、2は23/29を経る3の重複供給。前段の103強制を用いると**奇数eのH2全体**に適用。1951・33素数・68素数集合は不要。 | M+C。auto_integration_audit.md, auto_frontier_source_check.py/json。前段のno103 Graham証明書の正確な有理数とハッシュを照合。偶数eの全枝には拡張していない。Lean化は未実施 |
| C07 | 明示された68素数集合 S⊆P を仮定すれば、積から `P∩[1,227903678]=S`。26候補には境界より大きい親が必要。全通常根は3以外この境界より大きい。重み288と74から条件付き a≥290、元H2では e≥79。 | M+C、条件付き。auto_integration_audit.md §7。26は親への接続本数で、異なる親が26個とは限らない。Sの全場合強制、a/eの上界、当該枝全体の排除は未証明 |

M08から、五進二葉残余で e が無限大に向かう族には例外段数も無限大に向かう必要がある。
M09から、実際の解で a_j→∞ なら **L(P_j)+K(P_j)→∞**。葉数が有界なら K(P_j)→∞。
これは全解の構造量を抑えたという結論ではない。

### 自動研究の再現性・適用範囲の確認

`90514cc`, `81ab975`, `bbf713f`, `a78b692`, `57ba9bb`, `43f9df9`, `cbe0f9b` の依存ファイルを照合。
12個の取得ファイルを元のバイト列で保存し、Git blob と SHA-256 を検証した。
出典は `auto_sources/retrieval_provenance.json`。

- cbe0f9b の「残り69枝」は特定68素数集合を含む分岐の報告であり、H2全体を69枝へ還元したものではない。
- pinned wrapperが要求する `owner_chain.py` の SHA-256 は `faf7dece1d23986b8820ac7dc1e2d2a60d01a9cac9383468945c796e98909285`。
  公開されている依存ファイルは `d92b0f54f3c2589e48c93a3ef3f9ac2b0f131b693f4346a4163f918a27159c3f` で不一致。
- 要求された `prior_result.json`, `owner_result.json` は、取得した diagnostics tree 内にはなかった。元ZIPの同一ファイルが必要。
- pinの解除や別内容への差し替えは行っていない。したがって「条件付き69枝残余の報告、同一入力での再実行未確認」とする。数学が偽だと判定したわけではない。
- 前段のGraham探索、自動側の77/72/69枝探索は重複実行しなかった。今回新規に再計算したのは小さな52ラベル証明書とその条件付き積・付値の検算。

### 検証記録と公開物の照合

[verification.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/4e083ca04741753b332511a8abee0e0e41d2d3cf/diagnostics/erdos1052-bounded-exception-integration-20261130/verification.json)、
[AUDIT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/4e083ca04741753b332511a8abee0e0e41d2d3cf/diagnostics/erdos1052-bounded-exception-integration-20261130/AUDIT.md)、
[README.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/4e083ca04741753b332511a8abee0e0e41d2d3cf/diagnostics/erdos1052-bounded-exception-integration-20261130/README.md)。

実行コマンド：`ERDOS1052_LEAN_BIN=/tmp/erdos1052-runtime/lean-4.33.1-linux/bin python verify.py --mathlib /workspace/scratch/ad552cdbcb96/mathlib`。
Lean4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。

35ソースを新規出力先へ全ビルド、全てexit0。前段29ソースはバイト不変、新規6ソース。
117件の公理出力は115個の相異なる宣言、そのうち新しい名前空間の監査対象は19個。
以前の96個を含む累計であり、96+115とは数えない。使用公理は propext / Classical.choice / Quot.sound のみ。
ローカルの既存 .olean は再利用せず、sorry/admit/新規公理なし。

二つの新規計算器もexit0：一子鎖9,330件、任意符号部分和116,544件、完全商の整数例7件、および源ラベル52件。
整数例を素数森やH2解と称していない。ESSやコンパクト性の全体をLean公理に追加していない。
134ファイル全ての公開Git blobをmanifestと照合し、ブランチ先端を読戻し確認。
これは公式チェッカーの受理や原H2の提出を意味しない。

### 方法上の注意と次回の優先課題

- `BRANCHING_S_UNIT_LIMIT.md`：完全な局所素数木1301→{3,7,31}の生の展開には −64+64=0 が現れる。一子鎖の非退化性を分岐へ無条件に流用しない。項を整理すればこの例の退化は消えるため、S-unit法全体の不可能性やExactBalanceの反例を主張しない。
- 原H2、一般の L₅≥3、全称の a≤A は引き続き **O**。
- K=0の完全商成分排除はK17まで完成。以後は同じ純鎖排除・τ(v)形式化を繰り返さず、K≥1の完全な残余を扱う。
- 次の数学的課題は、両方の森の葉・分岐・例外の増大を、単一解の源供給と収支から制御すること。各損失 (M−2)/(p−1) が小さくなり得るため、例外数だけから損失の発散を仮定しない。
- M09は固定eの分類を経由せず a に届くが、L,Kの一様上限は未証明。条件を外せるまで原目標の解決としない。
- 次回も着手時にこの共有ブランチを再取得し、他研究の更新・担当範囲と照合する。

## 9. 手動研究 phase6 着手（2026-11-30）

開始時に最新 head `5fd3f68773ad04f40ed2f524b1a99bd9ba339ff6` と本文を取得し、4e083ca の成果・検証範囲を確認。前段35 Lean ソースは凍結し、新規作業は別の phase6 に置く。

今回の担当範囲：

1. 葉数だけを有界とした一般の両森で、S-unit 法が例外内部頂点数の有界性まで届くかを調べる。直鎖本数と各鎖の加法欠損項数を区別し、未証明の非退化性や一様な変数数を仮定しない。
2. 一般分岐の最小子・複数子に対する削減ペナルティと、全体の余分な子数 L−r の正確な関係を調べる。素数の相異性だけで逆数和の発散を主張しない。
3. M09 の条件付き a 上界を有限の有理数ギャップと有限 Cunningham 鎖障害から明示化する。極限・部分列を使わない有限回の閾値再帰と、Lean に接続する算術補題を構成する。

今回も原 H2、L 有界から K 有界への全称命題、一般の L₅≥3 は、証明が完了するまで O として保持する。終了時に最新台帳を再取得して、正確な成果・コミット・検証記録を追記する。


## 自動研究追記（2026-11-30）：69分岐の原入力再現と経路上界の改善

対象H2は変更なし。開始時に共通台帳、親PR #42923の正確なH2型、手動研究コミット 4e083ca04741753b332511a8abee0e0e41d2d3cf（35 Leanソース・115相異なる監査宣言）の記録を取得した。手動phase6の葉数・例外数上界およびS-unit研究には重複着手しない。

**C08（既存結果の再現性回復、新規排除ではない）**：§8の自動研究入力欠落を、以前の会話添付 prefix_tree_20261130.zip から回収して解消。owner_chain.py、prior_result.json、owner_result.json の全3 SHA256 pin一致。owner_chain.py の77→72結果と pinned_deep_tree.py の72→69結果をバイト完全一致で再実行。独立子候補列挙 audit_closed.py は3閉鎖木、54節点、51辺で成功。以前の公開GitHub側の入力ハッシュ不一致自体は修復していない。正しい入力は新しい添付ZIPに同梱。旧上界ルーチンの独立形式検証ではない。

**C09（新規、条件付き）**：奇数eの既知68素数集合Sを仮定した枝に限る。C=2498未満の親倍率cは2,5-smoothでu+v奇数。素数候補n>10000には小素数除数がなく、各b∈{2,3,5,7,11}で b^(n−1)≡1 mod n。失敗のみを合成数証明として除外し、通過を素数性とは扱わない。V0(p)=(p+1)/(p−1)、Vd(p)=(p+1)/p × max(1,Cp/(Cp−2), max_{c<Cで適格} V(d−1)(cp−1)) は、従来の鎖分割の仮定の下で任意長の有限経路を上から評価する。有限深さdは実際の経路長制限ではない。旧上界とのminを採用。厳密Fraction計算で深さ4のsmooth-tail候補562→154、69枝すべての上界改善。最小追加素因数の条件付き全体cutoff 3900969649→3121399999（そこでの総約数和比上界約1.999999999732476<2）。ただし以前の生存69枝は既に新cutoff以下なので新規閉鎖0。深さ8、5e12窓拡張、1800節点再帰試行でも追加排除なし。最近接枝 r=2906790499 の上界は依然2を約2.3233e−11上回る。

**P（Lean候補）**：Erdos1052FermatPath.lean の chain_step, high_multiplier。追加公理/sorryなしのソースのみ、Lean/lakeおよびpin環境を発見できずカーネル実行・公理監査なし。115宣言へ加算しない。

一次資料：
- [計算コード commit 47e7dec](https://github.com/miracleyacchi-lab/open-math-agents/commit/47e7dec039cd2e96acb982424f400460feb16399)
- [Lean候補 commit 17979f2](https://github.com/miracleyacchi-lab/open-math-agents/commit/17979f2effb458e070fde640f68e11b6b5f7bff8)
- [cutoff再現 commit 86978f1](https://github.com/miracleyacchi-lab/open-math-agents/commit/86978f1e853425aed02865c8aa9a75b0b20ee8c1)
- [詳細報告 commit cd6d1e1](https://github.com/miracleyacchi-lab/open-math-agents/commit/cd6d1e12aaeeb8c500b430b7cc4c5b48069eedd0)
- 新しい会話添付 replay_fermat_20261130.zip、SHA256 491d5b8b7726f3179adf100f7f629ef515f9a4610aca22794e59cd71f26848a0（回収した元入力、コード、厳密結果、ログ、SHA256SUMS）。

今後は69枝を全H2の候補数と扱わない。局所上界改善が頭打ちであり、手動研究のL,K増大・Graham恒等式・源構造を使った全称的な排除との接続を優先する。原H2の絶対a上界は未証明。担当変更・beat・note・公式提出なし。


## 10. 手動研究の引継ぎ完了：明示上界の全体 Lean 化（2026-11-30）

指定された 4e083ca / 5fd3f6 から続行し、前チャットの phase6 完成ファイルと40ソースの検証記録を回収した。
着手後に最新台帳 head `cacc6bc12953831274c7e6f35611afea09294210` を取得し、自動研究の C08・C09 も照合。
終了前にも同じ head と本文を再取得し、既存の全記録を保持して本節を追記する。

一次証拠：
[証明コミット 1cce877913a7feb6de4df15d19a2cc4767dd21ae](https://github.com/miracleyacchi-lab/open-math-agents/commit/1cce877913a7feb6de4df15d19a2cc4767dd21ae)。
親は `4e083ca04741753b332511a8abee0e0e41d2d3cf`。
ブランチは `research/erdos1052-explicit-forest-bound-1cce877`。
基準パスは `diagnostics/erdos1052-explicit-forest-bound-20261130/`。

### 完成した主定理

$$
N=2L_0+K_0,\quad C(H)=H2^H,\quad D(x)=x^x,\quad
U(H)=64(L_0+1)D(C(H))^2,
$$
$$
H_0=2,\quad H_{i+1}=U(H_i),\qquad A(L_0,K_0)=2C(H_N)^2+4.
$$

| ID | 正確な仮定・結論 | 検証区分・一次ファイル |
|---|---|---|
| K20 | `ExactData a e P`, 実際の全葉数 `E.Ltotal≤L0`, 実際の内部 `M(p)≠2` 頂点数 `E.Ktotal≤K0` から `max a e≤exponentCap L0 K0`。上記 A と同じ関数。正の a,e を明示した版もあり、核の定理はそれ以上の領域で成立。 | **K**。[ExactExplicitBound.lean](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/ExactExplicitBound.lean)。M09の存在定理とphase6紙上明示式を完全形式化。interval forcing / tail / gap を結論仮定として残していない |
| K21 | 元の `IsUnitaryPerfect n` と `∀p,(p.Prime∧p≠2∧p²∣n)↔p=5`、nから直接定義した actualLeaves と actualInternalExceptions の上界から `max(v₂(n),v₅(n))≤A(L0,K0)`。有効な複雑度逸走の選言も証明。 | **K**。[UpstreamExplicitBound.lean](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/UpstreamExplicitBound.lean)。L,Kの上界は追加仮定のまま |
| K22 | 一子倍率語の正奇数intercept β、β<A、`4^K≤3β+1`、完全五進商の4項式 `DAW−DA−Dβ−5^e=1` と全非空部分和の非零性。 | **K**。[InterceptSupport.lean](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/InterceptSupport.lean)。ESSそのものは形式化・公理化しない |
| M10 | 固定 b≥1、完全五進商 `(5^b+1)Q=5^e+1` の一子鎖で、正のβの通常素因数が固定有限集合Sに含まれれば、Kを制限せず全鎖タプルは有限。4変数・群rank=6+|S|。β=0の空鎖はrank3の2変数式で別処理。従って e_j→∞ なら β_jの最大通常素因数→∞。b∈{1,2,4}にも一様。 | **M**、初等部K22。[INTERCEPT_SUPPORT_FINITE.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/INTERCEPT_SUPPORT_FINITE.md)、[独立監査](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/INTERCEPT_INDEPENDENT_AUDIT.md)。ESS Theorem1.1を一次論文で照合。解の個数上界を高さ上界に読み替えない |
| K23 | 分岐ごとの選択子以外の集合 E_p が互いに素で、局所 `ρ_p<∏_{q∈E_p}(1−1/q)` のとき、非空分岐集合Bについて `Σ_B(1−ρ_p)>1−∏_{q∈E}(1−1/q)`。さらに X>1、N_E(X)=|E∩[1,X]| なら `Σ_B(1−ρ_p)>1−(1−1/X)^N≥N/(X+N)`。 | **K**：明示した局所条件・有限集合条件の下の一般有理式。[BranchDefectAggregation.lean](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/BranchDefectAggregation.lean)。次数上限不要。実際の森では |E|=L−r |
| M11 | K23と実際の全森のGraham恒等式から、`1−(1−1/X)^N_E(X)≥log(Uκ R_G/F(P))` は不可能条件。残りH2範囲では右辺<53/100を使用可。 | **M**、有限代数はK23。[BRANCH_DEFECT_AGGREGATION.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/BRANCH_DEFECT_AGGREGATION.md)。葉数だけからN_E(X)の下界は導けない |

### 主定理が実際の両森に届くことの検証

- allForest.nodes=P、子はp+1の全通常素因数。供給一意性を元の(E)から使用。
- Ktotalは**内部**M≠2だけを数える。葉や分岐M=2をKに混入しない。
- critical集合は葉・分岐・内部例外の合併で、実際に個数≤2L+Kを証明。
- 純倍率2鎖の長さと高さを、有限下降およびchecked Cunningham算術から導出。
- 上方誘導森の葉数が増えないこと、選択子への単射、有限和から実際の逆数tail≤2L/Tを導出。
- finite product inequalityで積tail≤4L/Tを導出。対数・極限・無限級数は不使用。
- 両方の源に一様な有理数ギャップと実際のprefix分母≤C^Cを証明。eの事前上限なし。
- cutoff forcingとN+1個の互いに素な区間の有限数え上げまで接続。
- 詳細：[EXPLICIT_FINITE_BOUND.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/EXPLICIT_FINITE_BOUND.md)、[semantic audit](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/FINITE_BOUND_SEMANTIC_AUDIT.md)、[bridge audit](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/TASK3_BRIDGES_AUDIT.md)。

### 実行した統合検証と公開物

[verification.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/verification.json)、[fresh_build.log](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/fresh_build.log)、[AUDIT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/AUDIT.md)。

Lean4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。
`ERDOS1052_LEAN_BIN=/tmp/erdos1052-runtime/lean-4.33.1-linux/bin python verify.py --mathlib /workspace/scratch/ad552cdbcb96/mathlib` を実行。
新規出力先で **50 Leanソース全てexit0**。前段40ソース（そのうち4e083caの35ソース）をバイト不変で保持、今回新規10ソース。
202件の公理出力は **200個の相異なる監査宣言**。140に対する新規60であり、過去の累計と足し合わせない。
許可公理 propext / Classical.choice / Quot.sound のみ。ローカル既存olean再利用なし、sorry/admit/新規公理なし。
[MANIFEST.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/1cce877913a7feb6de4df15d19a2cc4767dd21ae/diagnostics/erdos1052-explicit-forest-bound-20261130/MANIFEST.json)と照合して **206ファイルの公開Git blobを全件一致**確認、研究ブランチ先端も読戻し確認。

### 自動側との同期と残る正確な課題

C08の正しい入力回収とbyte-identical replayの報告を保持する。以前の「原入力欠落」は現在の未解決障害として繰り返さない。
ただし今回その探索は再実行しておらず、69枝は依然として既知68素数集合を仮定した条件付き範囲である。
今回の200宣言には自動側の未ビルド候補を追加していない。

- **O**：一般の実際の両森における `∀L0 ∃K0, L≤L0⇒K≤K0`。M10のβ支持条件を葉数だけから導くことも未証明。
- **O**：L→∞の排除。`Σ(d_p−1)=L−r` は分岐個数の上界を与え、下界ではない。distinct primesだけでは正の一様逆数和下界がない。
- **O**：原H2の全称a上界、一般のL5≥3。
- K20/K21の**条件付き明示上界そのものの形式化は完了**。これを原H2の無条件解決と同一視しない。
- 次は、βに現れる大きな通常素因数を完全な両源の供給と結びつける定理、またはroot/extra-child集合の一定範囲内占有を強制する源算術を狙う。有限合同除外を増やすだけの作業に戻さない。
- 公式担当変更、beat/note、H2提出、上流PRは行っていない。


## 11. 手動研究 phase8：分岐 S-unit 有限性と一様尾部（2026-11-30）

着手時に head `287644f9f530c35fcdb5c27acb7f9e14fd6793d6` を読み、前段の全成果と自動側 C08/C09 を確認した。
終了時にも最新の台帳本文を再取得し、同じ blob `b4cd1dd280c8e928a3835e36eb4cdc795f6d8367` であることを確認。
既存内容を全て保持し、Contents API の旧 blob SHA による競合検出付きで追記する。

一次証拠：[証明コミット 26c29e860ecabbe4c17f503d67c9d5a238317887](https://github.com/miracleyacchi-lab/open-math-agents/commit/26c29e860ecabbe4c17f503d67c9d5a238317887)。
親は `1cce877913a7feb6de4df15d19a2cc4767dd21ae`。
ブランチは `research/erdos1052-intercept-support-forest-26c29e8`。
基準パスは `diagnostics/erdos1052-intercept-support-forest-20261130/`。
[README](https://github.com/miracleyacchi-lab/open-math-agents/blob/26c29e860ecabbe4c17f503d67c9d5a238317887/diagnostics/erdos1052-intercept-support-forest-20261130/README.md)、[検証記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/26c29e860ecabbe4c17f503d67c9d5a238317887/diagnostics/erdos1052-intercept-support-forest-20261130/verification.json)、[監査](https://github.com/miracleyacchi-lab/open-math-agents/blob/26c29e860ecabbe4c17f503d67c9d5a238317887/diagnostics/erdos1052-intercept-support-forest-20261130/AUDIT.md)。

### 新しい定理と厳密な適用範囲

| ID | 仮定と結論 | 状態・一次ファイル |
|---|---|---|
| M12 | 固定 L0 と固定有限通常素数集合 S。実際の ExactData a e P、a,e≥1、L≤L0 に加え、全 canonical 圧縮一子区間の正の intercept β の通常素因数が S に入るなら、(a,e,P) は有限通り。従って K も有界。任意の分岐、両完全源、可変の全倍率・区間長を含む。 | **M**。[BOUNDED_LEAF_INTERCEPT_SUPPORT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/26c29e860ecabbe4c17f503d67c9d5a238317887/diagnostics/erdos1052-intercept-support-forest-20261130/BOUNDED_LEAF_INTERCEPT_SUPPORT.md)。raw 展開の非退化性を仮定せず、最小零部分和→ESS の有限比テンプレート→全実数での正値乗法補間により源指数を固定。独立二重監査受理。ESS 全体および最終有限性定理を Lean 化した主張ではない |
| M13 | J(P) を全圧縮 intercept の最大通常素因数（β=0 または通常素因数なしは1）とする。固定 L0 の実際の正指数解クラスで、K の一様有界性と J の一様有界性は同値。K≤K0 から J≤5^{A(L0,K0)}+1。系列では L≤L0 の下で K_j→∞ iff J_j→∞。従って max(a_j,e_j)→∞ なら J_j→∞。 | **M**。同ノート §§9–9.2。逆方向は M12、順方向は既存 K20 と β<A_segment<q_segment≤max(2^a+1,5^e+1)。どちらの一様有界性も葉数だけからは未証明 |
| K24 | 全実数上の連続非零関数の正値保持、積の各因子への正値伝播、正値指数単項式差の傾き一致、単項式=単項式+正定数の傾き0、同一端点比の傾き一致、零和ブロックの全実数保存。加えて β とその約数の源高上界の自然数補題。 | **K**。PositiveMonomialRigidity.lean（9監査宣言）、InterceptPrimeCap.lean（4）。canonical skeleton / ESS / M12 の全接続は M と区別 |
| K25 | 全ての ExactData a e P と m≥0 について、Σ_{p∈P,p>2^m}1/p≤[2(m+1)^2+4]/2^m、F(P)−F(P≤2^m)≤[4(m+1)^2+8]/2^m。L,K 上界や外部尾部仮定なし。実際の葉の factorization と指数対への単射まで導出。 | **K**。SmoothLeafTail.lean、SmoothGridTail.lean、ActualSmoothTail.lean。概念的な smooth-leaf tail は既存 global_graham §4/M05 の系であり、新規性は有限の明示式と実森への完全 Lean 接続 |
| K26 | 既存の δ_p=1−ρ_p を正確に保ち、δ_p≤Σ_{q∈C(p)}1/q。全子が2^mより大きい実際の頂点集合の総δは K25 の一様尾部以下。cutoff=2^{2n+8} なら reciprocal tail / 対応する高子総δ≤2^{-n}。 | **K**。GrahamPenaltyTail.lean、SmoothTailModulus.lean。一般の形式的不等式は葉の負のδも許す。「非負の損失」と解釈する時は内部頂点または分岐に限定。最小子下界と両立し、巨大子だけを持つ分岐数から一様正損失を導かない |
| K27 | S_m=P∩[1,2^m], D_m=∏_{p∈S_m}p, ε_m=[4(m+1)^2+8]/2^m とすると、1/(4D_m²)≤ε_m+2^{1−a} および同 e 版。m≤max(a,e) なら 2^m≤[16(m+1)^2+40]D_m²。 | **K**。UniformTailExclusion.lean。全実 prefix と両源の gap から導出。選択部分集合にすり替えない。D_m も増え得るため絶対指数上界ではない |
| K28 | Q+β=A(W−1), A=2^H5^T, W=2^r5^u≥4, 0≤β<A, (5^b+1)Q=5^e+1, r≥1,b<e の完全商算術で 2β<Q, T+u+b<e。β>0,Q 素数なら β と5^e+1の共通素数は固定5^b+1を割る。b>0,5∤(W−1) なら v5((5^b+1)β+1)=T。先頭純2区間m後の純2リセット2^h,h≥2の affine identity から v2(β+1)=m+1。 | **K**。InterceptSourceArithmetic.lean。式・素数性・正値等の必要仮定は各宣言に明示。紙上で実鎖の affine identity と結ぶ。絶対 K/β-support 上界ではない |

M12 の新機構では、素数ラベルを S-unit と置いていない。群は固定 G=<2,5,S>、零和ブロックの正規化後の直積階数は (2+|S|)(block_size−1)。
二点の補間が全実数で源式を保つことから、根と全子の正値性を証明する。補間点の整数性・素数性・ExactBalance は要求しない。
上から正値性、下から単項式形を伝播し、源の +1 が変動方向を排除する。
ESS が直接与えるのは比の種類の有限性であり、指数の数値的高さ上界ではない。

K28 には実際の control ExactData(18,4) も含む：
P={3,7,11,13,19,37,79,109,157,313}、109→11→3 の intercept は11。
11 は実際の内部頂点で、両完全源を割らない。e=4 は H2 の e≥41 の外、根109は二進源で、五進完全商例ではない。
従って「intercept 素因数は常に源の根」という一般推論はできないが、H2 の反例とはしていない。

### 完全な検証・公開照合

同梱 verify.py を Lean4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` で実行。
コマンドは `ERDOS1052_LEAN_BIN=/tmp/erdos1052-runtime/lean-4.33.1-linux/bin python verify.py --mathlib /workspace/scratch/ad552cdbcb96/mathlib`。

- 59 Lean ソースを新しい出力先で全ビルド、全て exit0。親50ソースの SHA256 は不変。
- 248件の公理出力、246個の相異なる監査宣言。そのうち今回新規46。前段200を含む累計であり加算しない。
- propext / Classical.choice / Quot.sound のみ、sorry/admit/新規公理なし、新規9ファイルに警告なし。
- 既存のローカル proof olean は再利用せず、pinned Mathlib のみ再利用。
- M12/M13 と解析補題は task3 と root が独立監査。tail/gap/penalty の6モジュールは task1 が独立意味監査。監査ファイルのハッシュを最終成果物と一致確認。
- [MANIFEST.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/26c29e860ecabbe4c17f503d67c9d5a238317887/diagnostics/erdos1052-intercept-support-forest-20261130/MANIFEST.json) を含む **244公開ファイルの Git blob を全件一致**確認。研究ブランチ先端、主証明文書、verification.json も公開コミットから読戻し確認。
- 上記は公式チェッカーの受理ではない。公式担当変更、beat/note、H2提出、上流PRなし。

### 残る壁と次の担当範囲

1. **O**：葉数だけから K 有界。今回、固定葉数クラスで「J の一様有界性」と厳密に同値化できたが、J の固定支持は未証明。完全源算術により大きな intercept 素因数を制御する必要がある。
2. **O**：L→∞の排除。K26 は最小子が大きい分岐の総ペナルティが一様に小さいことを示す。増えた root/extra-child の一定範囲内占有を源算術から強制する機構が必要。
3. **O**：原H2の絶対 a 上界、一般の L5≥3。K20/K21 の条件付き明示上界は完成済みで再証明不要。
4. 自動側 C08/C09 と条件付き69枝の範囲を保持。元入力不足は解消済みの記録を尊重し、今回は探索を再実行していない。

## 12. 手動研究 phase9：正 S-unit 加法長と境界根の有限拡張（2026-11-30）

対象は引き続き原 H2
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`。
親証明コミットは `26c29e860ecabbe4c17f503d67c9d5a238317887`。

- 新証明コミット：[378456cea23de1fc2c0374bb6c5925e84e9a35de](https://github.com/miracleyacchi-lab/open-math-agents/commit/378456cea23de1fc2c0374bb6c5925e84e9a35de)。
- 研究ブランチ：`research/erdos1052-triangular-boundary-378456c`。
- 成果物：[README](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/README.md)。
- **原 H2、無条件の L 有界 ⇒ K 有界、および L→∞ 排除は未解決。** K20/K21 の明示 A(L0,K0) は継承し、既存59 Leanソースはすべて不変。

### M14：三角型の正係数多項式 intercept 条件で一般分岐有限性

**M（紙上証明・独立監査済み）**。固定 L0,R0,T0,D0 と固定有限普通素数集合 S を取る。実際の両源解で L≤L0、全分岐と葉に加えた unary marks≤R0 とし、分割後の全非空区間の β が

    β_v = Σ_(ν≤s_v) u_(vν) ∏_ℓ ℓ^(d_(vνℓ)),
    s_v≤T0, Σ_ℓ d_(vνℓ)≤D0, u_(vν)∈G=<2,5,S>

と記述でき、参照する retained top/bottom label ℓ は実素数値で q_v より厳密に小さいとする。この追加証明条件の下で (a,e,P) 全体は有限。β 自身の素数支持を固定する必要はない。

空区間 q=z を先に同定し、全 distinct q/z の素数値順で依存関係を消去する。普通素数ラベルは S-unit 変数に置かない。有限個の polynomial patterns、最小零和 block、固定群 G^(block_size−1) の ESS により ratio template が有限。全実数補間上、全ラベルが非負の配置なら完全源から下降伝播して全ラベルが正となる。正値領域が非空の開閉集合であるため全実数直線で正値性が成立する。有限正単項和に対する剛性を小さいラベル順で適用し、各 template で両源指数を固定する。

普通 intercept 因子が retained actual labels に含まれる場合も、分割後の全区間を覆う bounded closed marking と総重複度上界があれば適用可能。単なる「因子が P 内にある」という仮定から、その marking を推論していない。局所素数鎖 63463→7933→3967→31 は full β=25 だが、7933で切ると下 β=3 となり、分割による支持保存が一般に偽であることを示す。この鎖自体を両源解とは主張しない。

主文書：[TRIANGULAR_INTERCEPT_CRITERION.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/TRIANGULAR_INTERCEPT_CRITERION.md)。最終 SHA256 は `a297367cc876f54005bf4b907690612b8b6f77cf06973aefc522347e98ca63c7`。全体定理と外部 ESS 入力の Lean 化は未実施。

### M15：正 S-unit 加法長と二進 intercept weight の厳密な同値化

**M（M14の系・独立監査済み）**。R0=D0=0 とすれば、固定葉数上界の下で各 canonical β が固定 G の正元の高々 T0 個の和であるだけで実解全体は有限。T0=0 は max(1,T0) で処理する。β の普通素因数支持は仮定しない。

    W2(P) = max_(canonical segments v) wt2(β_v), wt2(0)=0

と置くと、二進展開が正の2冪の和を与えるため、固定 L0 の実解クラスで

    K の一様有界性 ⇔ W2 の一様有界性。

また L(P_j)≤L0 の任意の実解列について

    K(P_j)→∞ ⇔ W2(P_j)→∞。

各固定 digit cap のクラスが有限なので、部分列上の非有界性だけでなく列全体の発散が成立する。逆方向には既存 A から β<q≤5^A+1≤2^(3A+1)、従って W2≤3A+1 を使う。さらに、任意の固定 G に対し最大の最小正 G-unit 加法長も発散する。A∈G による正規化は ell_G(β/A)=ell_G(β) を満たす。

葉数だけから W2 や加法長を有界にする証明はない。binary run 数の有界性は符号付き表示になるため、この正値性の系からは結論していない。M13 の素因数支持 J の逃避条件に、これらの加法的複雑さの逃避条件が加わった。

### K29：実 prefix の正確な既約根積と両源 completion

**K（Lean checked）**。S_T=P∩[1,T]、その根集合 R_T、D_T=∏_(r∈R_T)r、N_T=∏_(p∈S_T)M_p=2^(Σh_p)5^(Σt_p) とすると、完全子集合の一意消去から

    F(S_T)=N_T/D_T, gcd(N_T,D_T)=1。

D_T は全 prefix 素数積の代わりに使える正確な既約分母。境界集合 B_T={q≤T:∃p>T,q∈C(p)} に対し、R_T は見えている完全源の真の根と B_T の disjoint union。
U_T=P\S_T に対する完全な残余式は

    (2^a+1)(5^e+1) N_T ∏_(p∈U_T)(p+1)
      =2^(a+1)5^e D_T ∏_(p∈U_T)p。

上方森を unary と仮定せず、普通因子を落としていない。
`ExactPrefixRootProduct.lean` 6宣言、`ExactPrefixCompletion.lean` 6宣言。

### K30：根積必要条件と、追加仮定のない有限境界拡張

**K（Lean checked）**。一様 tail と K29 の既約分母により、L/K の上界なしで

    m≤max(a,e) ⇒ 2^m≤[16(m+1)^2+40] D_(2^m)^2,
    m≤min(a,e) ⇒ 2^m≤[4(m+1)^2+12] D_(2^m)。

さらに k(D)=2D^2+16, U(D)=2^k(D) と置けば、全実 prefix について

    S_(U(D_H)) ⊆ S_H ⇒ max(a,e)<k(D_H),

従って

    max(a,e)≥k(D_H)
      ⇒ ∃p∈P, H<p≤U(D_H) ∧ C(p)⊆B_H。

**H≤U(D_H) は入力仮定ではない。** 包含版と比の単調性で不要と判明し、最終 Lean 定理から除去済み。最小新頂点の全子は旧境界根であり、新 smooth leaf または既存境界根への有限範囲の attachment が必要になる。新頂点は unary の場合もあり、葉数増加は強制しない。

更新時には D_old=QC、p+1=MQ として D_new=M D_old−C、N_new=M N_old、(2D−N)_new=M(2D−N)_old−2C。D と C の大きさ・素因数支持は更新のたびに変わり得るので、全過程の有限終了や L 有界性は出ていない。
`PrefixRootCertificates.lean` 8宣言、`PrefixResolution.lean` 9宣言。
主文書：[EXACT_PREFIX_ROOT_COMPLETION.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/EXACT_PREFIX_ROOT_COMPLETION.md)。

### K31：全実数正値性の解析核と完全支持の一意性

**K（Lean checked）**。`TriangularPositiveCore.lean` の3補題は、有限連続関数族の非負境界条件から全実数正値性を導くこと、および正の指数単項式から有限個の正単項式を引いたものが常に正なら全傾きが等しいことを検証。`SourceSupportUniqueness.lean` の4補題は既存 complete reachability から (a,e) ごとの P の一意性と、各源成分が自分の源指数のみで決まることを検証。ESS や M14/M15 の全体定理を axiom として追加していない。

### M16：固定支持における解の個数の明示評価

**M（紙上証明・独立監査済み）**。M12 の同じ固定支持 S、L0≥1 のクラスで N=2L0、T=3^N+2、d=2+|S| とすれば、実解 triple 数は

    3N[4(N+1)]^N T^(2T) 3^[T(6T)^(3T)(dT+1)]

以下。raw source term 数、partition 数、両式合計の block 数≤T、ESS の正しい直積階数、template内の指数対一意性と K31 の P 一意性から導く。これは解数評価であり、最大 a/e がこの値以下になることは示していない。群を解ごとに変えた無限和集合の評価でもない。
主文書：[QUANTITATIVE_FIXED_SUPPORT_COUNT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/QUANTITATIVE_FIXED_SUPPORT_COUNT.md)。

### K32 / M17：完全 dyadic 鎖の bitIndices と有効な例外増大率

**K32（Lean checked）**。Path は全内部方程式 q_i+1=2^(h_i)q_(i+1) を保持し、終端 z+1=2^r を明示する。h_i≥1、s_j=Σ_(i<j)h_i、H=s_n として

    (2^(H+r)−Q).bitIndices = [s_0,...,s_n],
    K = 連続する bitIndices 間の gap>1 の個数。

`DyadicChainDigits.lean` 11宣言。素数性はこの算術 identity の仮定でも結論でもない。R=H+r を canonical binary length と同定する紙上部分では r≥2 が必須。

**M17（紙上証明）**。Q=(5^(bp)+1)/(5^b+1)、b∈{1,2,4}、p≥3奇数、e=bp の完全 dyadic arithmetic path では Q≡1 mod4、Qのone-run数=K+2。k=wt2(5^b+1)∈{2,3,5} とし、符号付き2冪の carry/borrow を明示的に扱うと DC_2(5^e+1)≤4k(K+2)−1。
Bugeaud–Cipu–Mignotte Theorem3.1 を N=5^e+1>32 に適用し、DC_5(N)=2 と合わせて

    K≥( [log log(5^e+1)/(log log log(5^e+1)+C)]−2 )/(4k)−2,

従って十分大きい e では K≥c_b log e/log log e（有効に計算可能な正定数）を得る。C の数値評価は行っていない。これは必要な例外数の下界であり、例外発散排除や全中間項の素数性を示すものではない。

実葉が2^r5^u−1、u>0なら K_ar(Q)=K_internal+1_(r≥2)+K_ar(5^u) となるため、uが変動する場合は下界を実内部Kだけへ転用できない。内部倍率に5を含む場合も別扱い。既存mod15/h≡1 mod4の結果は新規扱いせず継承と明記。
主文書：[DYADIC_CHAIN_DIGITS.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/DYADIC_CHAIN_DIGITS.md)。外部一次資料：https://irma.math.unistra.fr/~bugeaud/travaux/Ribfinal1.pdf （Theorem3.1、印刷p3）。

### C10：phase8整数ブロック模型の K 表記訂正

旧 `UNIFORM_SMOOTH_TAIL.md` §6 の「内部例外1」は表示された block-edge coefficient に対する **K_block=1**。原問題の K(P) と同一ではない。129→65 では129+1=2·65だが、最大smooth因子は10。表示内部ラベルで数値smooth因子≠2を数えると1+floor(N/4)であり、これも valid prime forest の K(P) ではない。模型は複合数ブロックを含む。

新成果物で注記訂正し、旧文を `PRIOR_PHASE8_UNIFORM_SMOOTH_TAIL.md` として保存。有限 telescoping と limit2 は正しく、実森の Lean tail 定理や M12 に変更はない。

### 統合検証と公開確認

- Lean4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。
- **全66 Leanファイル fresh build 成功**。継承59ファイルの SHA256 はすべて一致、新規7ファイル。
- **新規47宣言、累計293 distinct declarations、295 raw axiom reports**。公理は標準 `propext`, `Classical.choice`, `Quot.sound` の部分集合のみ。新規ソースにwarningなし、sorry/admit/追加axiomなし。
- 既存ローカルproof oleanは再利用せず、pinned Mathlibのみ再利用。全ファイルの記録コンパイル時間合計121.949秒。
- M14/M15 は root と task3、M16 は task1/task2、prefix4モジュールは root/task1、dyadic紙上橋は root が独立監査。境界仮定や混合終端に関する修正を最終版へ反映済み。
- 一次定理ESS1.1とdigit-change3.1は紙上引用として使用し、Lean axiomにはしていない。
- [verification.json](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/verification.json)、[AUDIT.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/378456cea23de1fc2c0374bb6c5925e84e9a35de/diagnostics/erdos1052-triangular-boundary-20261130/AUDIT.md)、MANIFEST.json を保存。
- **282公開ファイルの Git blob 全件一致**、研究ブランチ先端、主証明文書、verification.json を公開コミットから読戻し確認。
- 公式チェッカーへの提出・担当変更・lease/beat/note・上流PRなし。自動側C08/C09と条件付き69枝の範囲を保持し、今回は探索を再実行していない。

### 未解決事項と引継ぎ

1. **O**：葉数だけから K 有界。M15により、正S-unit加法長または W2 を完全源算術から有界化することが厳密な次目標になった。M14の bounded triangular certificate を一様に構成することでも十分。
2. **O**：L→∞ 排除。K30は全固定prefixに有限の次拡張を強制するが、D_Hと残存根cofactorが更新され続ける可能性を排除していない。
3. **O**：原H2の絶対a上界と一般L5≥3。K20/K21の条件付き明示上界は完成済みで再証明不要。M17の増大下界をK上界と取り違えないこと。

## 13. 自動研究：部分森の付値付きギャップと二源別評価（2026-11-30）

開始時の台帳 blob: 546c837deb97fd84fcb934e98a893074afb6d161。親 PR #42923 のマージと原 H2 の正確な型を API で再確認。手動研究の phase8 (26c29e860ecabbe4c17f503d67c9d5a238317887) の K25（全森の一様尾部）・K27（全 prefix の無重み有理数ギャップ）と照合した。開始時点の59ファイル・246監査宣言は今回再実行していない。終了時の再取得で手動 phase9（378456cea23de1fc2c0374bb6c5925e84e9a35de、66ファイル・293監査宣言）を確認した。K29が既約分母への約分を既にLean化し、K30が無重みの根積必要条件・有限境界拡張を証明済みであるため、それらは新規成果に数えない。今回の追加は分子の d と正の約数 G を保存する重み付きギャップ、および二源別のtransfer付き評価とその厳密検算である。

**M（紙上証明、既存 K25/K27 の強化）**。正指数の ExactData(a,e,P) から、子に関して閉じた任意の S⊆P を取る。C は S 内の全通常子、R=∏(S\C)、u=Σ_S v₂(p+1)、v=Σ_S v₅(p+1)、B=2^u5^v。供給一意性・全子閉包から内部素数がすべて約分され、F(S)=B/R は既約（R は10と互いに素）。R の根は部分森の根で、源根とは限らない。u≤a、v≤e。実際の cutoff S=P∩[1,2^m] に適用する。

d=2R−B>0。正整数 z に対して 2z/(z+1)>B/R、正整数 G が B と dz を割るとき、

    2z/(z+1)−B/R ≥ dG/(4R²).

証明：N=dz−B=d(z+1)−2R は正の G の倍数、従って N≥G。ギャップは N/[R(z+1)]。d(z+1)≥4R なら N≥d(z+1)/2 からギャップ≥d/(2R)≥dG/(4R²)（G≤B<2R）。そうでなければ z+1<4R/d と N≥G を使う。任意の正 a,e に対し z=2^a,G=2^u、または z=5^e,G=5^v（S非空なら G=2·5^v も可：B,d は偶数）を適用。ε_m=[4(m+1)²+8]/2^m とすれば、

    d·2^u/(4R²) ≤ ε_m+2/5^e,
    d·2·5^v/(4R²) ≤ ε_m+2^(1−a) (S非空).

したがって適切な側の指数が m 以上なら dG·2^m≤4R²[4(m+1)²+10]。従来の K27 の 1/(4D²), D=∏S を上回る下界。両指数≥mなら d/R≤ε_m+4/2^m も成立（2−F(P)≤2(2^(−a)+5^(−e))）。R 自体の一様上界は示していない。

**M（二源別の transfer 付きギャップ）**。既存の X=v₅(2^a+1)+Σ_D₂v₅(p+1)、Y=Σ_D₅v₂(p+1)、T=5^X/2^Y を用いる。S_i=D_i∩[1,2^m] の既約データ R_i,u_i,v_i に対し、

    5^(v_2)/(2^Y R_2) ≤ T−F(S_2) ≤ ε_m+2^(1−a),
    2^(u_5)/(5^X R_5) ≤ 2/T−F(S_5) ≤ ε_m+2/5^e.

ここで v_2,u_5 は各 prefix の付値和（添字は源ラベル）。例えば二進側の分子は 5^(v_2)(5^(X−v_2)R_2−2^(Y+u_2)) で括弧内は正整数。五進側も同様。成分尾部は全体尾部以下。さらに L₂≤L₀ なら既存鎖分割による逆数尾部≤2L₀/2^m から積の差≤4L₀/2^m、a≥m なら 2^m≤(4L₀+2)2^Y R₂/5^(v_2)。固定 e では五進森は源の完全閉包なので Y 固定。二進 prefix に (H,2^m] の頂点が無ければ R₂≤H^L₀、従って 2^m≤(4L₀+2)2^Y H^L₀。固定葉数・固定 e の条件付き空区間制限であって、全H2の上界でも無限多経路排除でもない。

**C（今回実行）**。Python 標準ライブラリの整数/Fraction のみ。53,593件の正ギャップ算術ケース、実際の (a,e)=(18,4) の11 cutoff 対照例と二源別22対照例、さらに条件付き68素数 prefix および69個の一素数拡張を試し割り・全子閉包・一意供給・既約分数で確認。2回の JSON 出力 byte-identical。対照例は H2 の e≥41 の外。68素数の例：D は270桁、既約 R は138桁、部分森根27（開いた供給元26とは異なり3を含む）、u=288,v=73、奇数eの必要下界 a≥290,e≥79。旧 K27 下界との比の桁数は五進側446、二進側481。69拡張では455–464桁、493–500桁。ただし絶対的なギャップ下界はなお微小。K25 単独を用いた次の追加素数の一般 cutoff は 68 基底で2^40、拡張では2^40–2^43。以前の専用上界の方が強いので新規閉鎖0、69は全H2の候補数ではない。

**P（Lean候補）**：weighted_gap_cross、weighted_gap、transfer_gap の3算術補題。新規公理や sorry を記述しないが、この実行環境に Lean/lake/pin済 Mathlib がないためカーネル実行・公理監査なし。最新293監査宣言に加算しない。部分森の約分、付値、成分の接続は今回紙上証明で、候補の射程外。

- [実行コード commit b4fb290](https://github.com/miracleyacchi-lab/open-math-agents/commit/b4fb2909a654ca11ee4e117e4660f71ab5f68273)。
- [Lean候補 commit 2433630](https://github.com/miracleyacchi-lab/open-math-agents/commit/24336302a9d269bba16dda0a24014889d2feb0aa)。
- パス diagnostics/erdos1052-frontier-gap-20261130/。実行コマンド python frontier_gap.py replay_fermat_20261130.zip。ローカル添付 frontier_gap_20261130.zip（証明文書・ソース・結果・SHA256SUMS）。コードSHA256 3f1361d7bbd13b885d00f073580495d75419c13c611698b48671267852e819b8、Lean候補0d197ec03154f6ebe6fb347b65d132d7795db1d180e3b1f86a7d30fa0ff22e2d、result.json 404dcccbb136ae988c0e9e695e66f3bff5dc5ea77293447f39d30046c135d457。
- 残課題：この新しい根積の必要下界を源の供給条件・一定範囲内の根/extra-child 占有・J の一様制限に結ぶ。一般の L,K 有界性、L₅≥3、原H2は未証明。公式提出・担当変更・beat/noteなし。

- 公開物読戻し照合：Python の公開初版に末尾空行1行の差があったため [実行ソース完全一致 commit b12e1f7](https://github.com/miracleyacchi-lab/open-math-agents/commit/b12e1f7d5be0dc4b9d3b302503ff939d91ddb0b6) で修正。実行版 Git blob 38da1785b26a36111683e65e3fedf430920b42a6、Lean 候補は c3bb6a5ed136f3f333702e8b17dc8b48b0351bc2 で一致。結果の数値は変更なし。


## 14. 自動研究：完全 prefix の次の重要頂点を強制する定理（2026-11-30）

開始時の台帳 blob 361d7bd4e02c6d632c6428973ec2ef4d60b9335c。手動 phase9 の 378456cea23de1fc2c0374bb6c5925e84e9a35de（66ファイル、293相異なる監査宣言）、K19/K20/K25/K29/K30 を照合。以下は K30 の頂点拡張を、葉・分岐・内部倍率≠2 の重要頂点（critical vertex）の拡張へ強化する紙上定理。原H2の定義・担当IDは変更しない。

**M18（子の法による純倍率2経路の停止）**。正指数の ExactData(a,e,P) と完全通常素数森。通常素数 b から上向き純倍率2経路 q_j=2^j(b−1)+1 を考える。奇素数 r|(b+1) なら q_j≡1−2^(j+1) mod r。d=ord_r(2) とすると q_(d−1) は r の真の倍数（r<b<q_(d−1)）。従って経路長≤d−2。特に5|(b+1) なら長さ≤2、メルセンヌ素数 b=2^h−1 なら自己法による長さ≤h−1。重要頂点 b≤H からの純伸長は高々 floor((H+1)/4) 辺：混合頂点は5法、純葉は h−1≤2^(h−2)、内部の非純頂点は小さい通常子 r≤(b+1)/4 を用いる。終点≤C(H)=1+(H−1)2^floor((H+1)/4)。重要頂点から始まる純区間の評価であり、例外数そのものを抑えていない。

**M19（重要頂点の有限解像、L,K の追加上界なし）**。S=P∩[1,H] を実際の完全prefixとし、根ごとの純倍率2経路を、合成数の証明・5・H以下の欠落親で止める（自己法が有限停止を保証）。(H,U] に重要頂点がないなら追加頂点は既存根からの純伸長のみ。伸長長の有限組合せ j_b に対し F(S')=B/R=2^(u+Σj_b)5^v/∏q_(j_b)、ここで u=Σ_Sv₂(p+1), v=Σ_Sv₅(p+1)。F≥2 の選択は不可能。他は正の離散ギャップ δ を計算：各 B/R<2、底2または5、指数の必要下界から、(2R−B)z>B を満たす最小の冪 z を探し、2z/(z+1)−B/R の全選択・両底での最小を取る。単調性により δ>0。K25 の ε_m=[4(m+1)²+8]/2^m と源誤差から、2^m>H かつ [4(m+1)²+10]/2^m<δ なら max(a,e)≥m ⇒ (H,2^m] に重要頂点がある。合成数未確定の候補や同時実現不能な経路組合せを過大列挙しても安全。全 L,K 上界不要。ただし反復停止は未証明。

**M20（局所極限への帰結）**。max(a,e)→∞ の実解列で素数所属を対角部分列に固定すると、任意のHの完全prefixは安定し、M19 の有限 cutoff も固定される。重要性は p+1 の完全因数分解で決まるため、極限支持には任意のHより大きい重要頂点が存在する。極限の葉が有限なら全有限下方prefixの分岐数も有界、従って極限に無限個の内部例外が必要。つまり単に全体 L+K が発散するだけでなく、局所極限自体の重要頂点が無限。これを排除する証明はまだない。

**M21（条件付き K20 cap の改善）**。L≤L0, K≤K0, L0≥1、元H2で両源森が非空。H0=2、H_(i+1)=(16L0+9) C(H_i)^(2L0)。重要頂点のない区間では cutoff以下の頂点≤C(H_i)、根積R≤C(H_i)^L0。既存の葉数付き積tail≤4L0/U、根ギャップ≥1/(4R²)、源誤差≤2/U を用いて、max(a,e)≥ceil(log₂ U)なら区間に重要頂点が必要。重要頂点総数≤2L+K−根数≤2L0+K0−2。従って max(a,e)<ceil(log₂ H_(2L0+K0−1))。従来の巨大capより小さい再帰だが依然L,K上界を仮定。全体の Lean 化なし。

**C11（実行済み）**。Python 標準ライブラリ整数/Fractionのみ。37,446離散ギャップ回帰、10万以下の適格重要開始素数6,865個の停止証明書、実解(a,e)=(18,4) の11 cutoff、条件付き69枝を独立検証。2回の生成とJSON/旧ZIP入力で結果バイト一致。H=100,1000,10000,100000 での純伸長終点上界は313,3313,109441,1334881、最大辺数2,2,4,6。これは局所適格集合の上界であって実解列挙ではない。条件付き68素数prefix H=227903678 は根27個すべて純伸長不能、既に重要頂点50個、m=40。69一素数拡張について57枝は純伸長選択なし、12枝は追加選択あり、全83選択中82保持。255948799の純親511897597を同時に含む選択は積>2で排除（枝全体は未排除）。従って58枝では次の新頂点が重要頂点、残りも連続純伸長は高々2辺。m=40〜44。原69枝の新規完全閉鎖は0。

**P（Lean候補）**。Erdos1052CriticalResolution.lean に8算術宣言。追加公理・sorryなし。Lean/lake/pin環境なしでカーネル未実行、293に加算しない。実森への持ち上げとM19〜21全体は紙上証明。公式提出、beat/note、lease操作、担当変更なし。

- [研究報告と再現手順](https://github.com/miracleyacchi-lab/open-math-agents/blob/7785b505e07ae064c33a03d7256d3a69cb2311aa/diagnostics/erdos1052-critical-resolution-20261130/README.md)（研究ブランチ research/erdos1052-critical-resolution-20261130）。
- [実行コード](https://github.com/miracleyacchi-lab/open-math-agents/commit/3c1112df49b88fb9eefbc13effd80ef7980740d2)、[入力](https://github.com/miracleyacchi-lab/open-math-agents/commit/6f794c2a2d47aec207c94bd500eac4f57a97ffc9)、[Lean候補](https://github.com/miracleyacchi-lab/open-math-agents/commit/45d1bdbb58820cefddfa89d136982a98cc0c48ea)、[独立検証器](https://github.com/miracleyacchi-lab/open-math-agents/commit/6671dcabe6bbce5f3b02236cc472f76accde8e06)。4ファイル公開blobと実行/ローカル版一致。
- Python実行版SHA256 35e170bb98a5d8f28b6994e9723a5a9d4c6a8a22ba1a6f6d0bb1ab73c2a25f67、Lean候補 d872e01ef0260843f841969d7b90fd514c104f975445550255af2af422af79ad、独立検証器 f2995018880b619aa8af57209abfc5738125af65477fa137e9516fd5cdc266af、result.json 90c194529ef15d01e14d1b58df75d35655dc866ca85a28617f92c30074f0d118。結果全体・長い証明ノートは会話添付 critical_resolution_20261130.zip。
- 次の課題：無限個の重要頂点を持つ局所極限を二源の完全供給から排除する。一般のL,K上界、一般のL₅≥3、原H2のa絶対上界はいずれも未証明。有限解像の反復停止を仮定してはならない。


## 15. 前回未反映分の回収：倍率変化数と可変代表指数（2026-11-30の研究、12-01同期）

前回のHTTP 429で未反映だった LEDGER_PENDING.md を回収。既存§14の成果と区別する。開始時の旧blob 8202a621b15fca60edf6bf58eb394f8f7530bc85。前回の診断READMEは研究ブランチ research/erdos1052-multiplier-variation-20261130、blob 21198948e99502613266985fd3d2cee221234243 を読戻し済みとの記録。対象IDは変更なし。

**M22（紙上）**：正指数ExactDataの完全普通素数森で、M(p)=2^h(p)5^t(p)、L=葉数、B=分岐数、r=根数、K=内部M≠2の個数。J=一子頂点pとその一子の子qの間で倍率が異なる辺数。J≤2K、B+r≤L。葉・分岐・子が非一子の一子頂点・変化辺の親を変化重要頂点とすると C≤2(L+B)+J≤4L−2r+J。一定倍率Mの上向き経路は開始素数bを法としたアフィン置換の0への復帰で高々b−1辺。変化重要頂点が(H,U]に無ければ全cutoff頂点≤Cstar(H)=H(H+1)^H。L≤L0、J≤J0、L0≥1、H0=2、H_(i+1)=(16L0+9)Cstar(H_i)^(2L0)、N=4L0+J0+1ならmax(a,e)<ceil(log2 H_N)。両源非空ならN=4L0+J0−3可。K20の条件付き上界、K29の根積、既存尾部評価を使用。L有界クラスでJ有界⇔K有界。全称L,J有界性は未証明。

**M23（紙上）**：実際の完全prefixの各一子根から既存倍率一定の有限延長を列挙。F<2の選択の両源離散目標への最小正gap δを得る。2^m>Hかつ[4(m+1)^2+10]/2^m<δならmax(a,e)≥m⇒(H,2^m]に変化重要頂点。従って発散解列の局所極限にも無限個の変化重要頂点、極限葉数が有限なら無限個の倍率変化。一般の反復停止は未証明。

**M24（紙上）**：各解ごと一つずつh1≡1,h3≡3 mod4の正奇数代表を任意に選ぶ。一子頂点のうちt>0または奇数hがその代表と異なる個数D、偶数hは制限なし。mod3でgood一子区間の偶数h辺は最初のみ、mod5で奇数hの遷移は1→1、1→2、2→3、3→3。good区間当たり変化≤5、区間数≤L+B+D、bad接触辺≤2DよりJ≤10L+7D。L,D有界なら代表の大きさに依存せず指数有界。D自体の上限は未証明。

**C12（前回実行記録）**：2,490 affine period比較、10万以下の普通素数9,590開始点、倍率2,4,8,16の6,230辺、最大7辺、最大終点697212343。実解a=18,e=4の11prefix、条件付き68素数+69枝。K=23〜24,J=15〜16、71延長選択保持、67枝に一定倍率延長なし、2枝に1辺候補、m=40〜43、新規閉鎖0。独立検算 INDEPENDENT_VARIATION_CERTIFICATES_ACCEPTED 9590 69 11、生成2回一致。添付 multiplier_variation_20261130.zip。Python SHA256 d6fc5d85e12d9f73cbdfb2f212d4e85cb1c6dd8732a845aead0bead4f8036fbb、独立検証器 b357a5b4f30eca810ed35131cf6eed52b032429d0cd9a4b18f55ae43ab9ef822、入力994eeedfb04ff8b818fd0a1ae5c69a16b3688c3d7355548ec942a8d8ffb363be、結果e244a127b3d8e6c5e905d5284f4b588909257eed751f898105a65f8e5e64acf3。実行コマンド python variation.py conditional_inputs.json > result.json; python independent.py result.json conditional_inputs.json。Lean候補8算術宣言、SHA256 2dea19568b0408777054e75febccaa86b410dc35f9053f940f550da3cb603862、カーネル・公理未監査。README以外の個別公開ファイルの読戻しは未確認。今回再実行・再計上なし。


## 16. 自動研究：ラベル付き合同グラフの周期性と二代表指数の有限性（2026-12-01）

今回の開始時取得は429。研究を前回確認済みblobとローカル資料から進め、終了時に共有台帳を再取得し同blob 8202a621b15fca60edf6bf58eb394f8f7530bc85 を確認。上流親PR #42923のmergedとH2の正確な型、手動phase9のverification.json（blob d7e84331fd984b7d8a7dbba8f046acd7cce6102a）を再取得確認。66ファイル・293相異なる監査宣言を維持。既存§12〜15と照合し、有限合同排除を全H2解決と数えない。

**M25+C13（紙上定理＋厳密有限グラフ証明書）**：純二進一子素数列 q=2^h p−1 で全頂点とその子が19より大きければ、r∈{7,11,13,17,19}に対し0,−1 mod rを避ける（素数性と唯一子条件）。N=323323、ord_r(2)は3,10,12,8,18、lcm=360。Vは全5法で0,−1を避ける126225残余。異なる指数剰余h mod360に対する辺 x→(2^h x−1) mod N をラベル付きで作る。全状態はNと互いに素なので異なるラベルは異なる行先。循環強連結成分（SCC）がすべて単一有向サイクルなら、任意の無限歩行は最終的に周期的ラベル列。各剰余につき実際の指数が一つに固定されていれば実倍率も周期的。周期ごとの素数 b_j は固定アフィン式 b_(j+1)=M b_j−B（M=2^H、B>0）。mod b_0で置換、0軌道が高々b_0回で復帰するためb_0より大きい後続素数がb_0で割れ矛盾。残余通過を素数性と扱わない。
- (3,7) mod360：126225状態、143360ラベル辺、126191 SCC、循環長1,3,3,8,24、分岐循環SCC 0。
- (3,31) mod360：同状態/辺数、126132 SCC、循環長1,2,3,3,5,8,8,8,24,41、分岐循環SCC 0。
- 負対照 (1,5) は分岐SCCサイズ50106、(1,9) は68,71,466,544,568,3728。任意の2指数対へ一般化不可。同じ剰余に複数の実指数を許す場合も未証明。
全辺のSCC rank単調性・各循環成分の一意ラベル辺と全頂点巡回を検査し、独立の反復型Kosaraju/Tarjanの全分割一致。生成2回byte-identical。

**M26（紙上・有効条件付き有限性）**：正指数ExactData(a,e,P)の全葉数L。各解でh1≡1 mod4の代表一つ、h3≡3 mod4の任意代表一つ、またはh3の実代表二つ（剰余対(3,7)または(3,31) mod360）を選択。値の上限なし、解ごと可変。混合倍率または代表にない奇数hの一子頂点数の最小D*（偶数h全許可）。固定L0,D0についてL≤L0,D*≤D0ならmax(a,e)の計算可能な一様上界が存在。M24の一代表モードを包含。証明：無限下方閉包一意親森で有限葉なら、全頂点が有限葉の上方親経路の合併、少なくとも1本が無限。分岐数有限、bad有限、小素数を除いた尾部は純二進一子。mod3で偶数hは最初の高々1辺、mod5により最終状態1又は3に固定。一定実倍率またはM25で無限素数列矛盾。有限prefix木はF<2の離散目標gapδとK25により、max(a,e)≥mなら(H,2^m]に次の素数が必須、mは[4(m+1)^2+10]/2^m<δを満たすもの。全候補を有限列挙しL,D*制約を保つ。無限枝なら代表モードを固定、各代表を一定または∞へ向かう部分列にし、極限森で有限代表以外をbadと数えると固定D0以下（D0+1固定証人で反証）。無限素数尾部矛盾。Königの補題で木は有限、全節点の最大m−1が有効上界。巨大な上界の数値計算は未実施。L有界の発散解列ならD*→∞。D*を葉数だけから抑えることは未証明。

**C14（今回実行）**：旧68素数条件付きprefixと69一素数拡張、実解(a,e)=(18,4)対照を試し割り、閉包・一意親で再確認。基底L=27、混合一子12、奇数h≡1頻度{1:18,5:3}、h≡3頻度{3:8}、D=D*=15。69枝中68は従来Dと同じ、追加p=421369471の枝のみh≡3頻度{3:8,7:1}となりD=16→D*=15。閉鎖0、69は全H2候補数ではない。

**P（Lean候補）**：Erdos1052PeriodicAffine.lean 5宣言（合成アフィン式、差の整除性）。Lean/lake/pin環境なし、カーネル・公理監査なし。SCC全体やKönig接続を形式化済みとはしない。既存293宣言に加算しない。
- [公開研究報告](https://github.com/miracleyacchi-lab/open-math-agents/blob/b07208f7117515a79867e19e54b4f9fcbd4e6429/diagnostics/erdos1052-modular-scc-20261201/README.md)。
- [公開コード](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-multiplier-variation-20261130/diagnostics/erdos1052-modular-scc-20261201/audit.py) 読戻しblob 02e09a3ee5d56f7267400203e51d9b3a595cea47 は実行版一致。入力は[既存公開commit 7785b50](https://github.com/miracleyacchi-lab/open-math-agents/blob/7785b505e07ae064c33a03d7256d3a69cb2311aa/diagnostics/erdos1052-critical-resolution-20261130/conditional_inputs.json) のblob a0d6cd4abce1d3e640511c68ce463cd2f63ecbaf と一致。
- 添付 modular_scc_20261201.zip に全ソース、結果、証明全文、SHA256SUMS、旧未反映記録を同梱。実行 python audit.py conditional_inputs.json > result.json。コードSHA256 bca1983e24cfce228b4578ccd127f4a99209027c540f59f23670af388e2dbbe5、結果476d09c76a97ec255d61e3995266c1d0cfb3cd711da0086af7a1f2455f5746c5、Lean候補6c9683d014215606c95920fa5e44064f68804cdd20c69b3d04bb67ec3832a463。個別Lean・結果ファイルの公開は未確認。
- 次の課題：完全二源条件から奇数hの頻度・D*の増大を抑える、またはL無界の排除。原H2の絶対a上界、L,D*の無条件上界、一般L5≥3は未証明。公式提出・beat/note・lease・担当変更なし。

## 17. 手動研究：R2 還元の提出ブランチ公開と PR 作成権限による保留（2026-12-01 JST）

ユーザーの「一旦還元PRとして提出」の指示に基づく。対象は従来どおり
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`。
終了時に最新版 blob `b9d77744d5aca465ab3cf460ba5b521991f2c0ac` と§14–16の自動研究を読み、既存内容をすべて保持して追記した。

### 公開物と実際の提出状態

- [提出用コミット 3fcc99e](https://github.com/miracleyacchi-lab/open-math-agents/commit/3fcc99e08f810e63d629b551344830161f348bc3)。
- ブランチ：`reduction/erdos1052-h2-r2-forest-3fcc99e`。
- reduction ID：`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2`。
- 上流基点 `e0807e95447a30fddee935b1500e5408393f354c` に対し、`reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean` の新規1ファイルだけ。1,433行、64,805 bytes。公開コミットの親・差分・全本文を読戻し、一致を確認した。
- SHA256：`5237bdc89cc5594c9e5574d98a4fccb8d9d2acd9cf4ef0f8b3fed028fd9d76da`。Git blob：`e11608fafc0a2ca9b2f6f919fd75d593e2645994`。
- [準備済みPR本文](https://github.com/miracleyacchi-lab/open-math-agents/blob/1abde2a31db68567917c0e27c890a3879e32ba09/diagnostics/erdos1052-reduction-r2-3fcc99e/PR_BODY.md)、[正確な検証・権限状態](https://github.com/miracleyacchi-lab/open-math-agents/blob/1abde2a31db68567917c0e27c890a3879e32ba09/diagnostics/erdos1052-reduction-r2-3fcc99e/verification_status.json)。
- **上流 PR は未作成**。GitHub integration の create_pull_request は HTTP 403 `Resource not accessible by integration` で拒否。該当 head の PR 一覧を読戻し、空であることを確認した。PR番号・URL・公式CI結果はまだない。
- [手動作成用の比較画面](https://github.com/lefttosolve2/open-math-agents/compare/main...miracleyacchi-lab:open-math-agents:reduction/erdos1052-h2-r2-forest-3fcc99e?expand=1)。タイトルは上記 reduction ID と完全一致させ、準備済み本文を使用する。

### 還元先と証明の範囲

説明用に元H2の全前提を Ω(n) と書く。Leanでは省略せず両子命題に全前提を繰り返し、現上流の原型と空白を除いて照合した。`Odd e → e % 6 = 1` をそのまま保持するため、偶数eも対象に含む。

P=(n.primeFactors.erase 2).erase 5、C(p)=((p+1).primeFactors.erase 2).erase 5、M(p)=2^((p+1).factorization 2)5^((p+1).factorization 5)。
L=|{p∈P:C(p)=∅}|、K=|{p∈P:C(p)≠∅ ∧ M(p)≠2}|。葉と倍率2の分岐頂点はKに含めない。

- **新 H1（未解決）**：∃L0, ∀n, Ω(n) → L(n)≤L0。
- **新 H2（未解決）**：∀L0, ∃K0, ∀n, Ω(n) → L(n)≤L0 → K(n)≤K0。
- ソースの `main` はL0、K0、Aを選んだ後にnを導入する。従って対象ごとの上界に量化を弱めず、元の一様なa上界へ接続する構成である。

§10の形式化済み明示上界を、公式 single-file/theorem-only 形式へ移植した。N=2L0+K0、C(H)=H·2^H、D(x)=x^x、H(0)=2、H(i+1)=64(L0+1)D(C(H(i)))²、A=2C(H(N))²+4。通常素数条件と正確なbalanceから、実際のL,K上界を仮定してmax(a,e)≤Aを導く。Aはa,e,Pに先立って選ばれる。

同一ファイルのcoreで、平方因子禁止、子の閉包・一意親・完全因数分解、critical集合の個数≤2L+K、有限Cunningham鎖、実際の逆数尾部・積尾部、両移動源の有理数ギャップを証明する。空critical区間からのforcingを追加仮定に残していない。nからの橋渡しは既存の `kernel_balance_one` と完全支持の同一性を使う。ESS、phase9、§14–16の紙上強化はこの提出の証明依存に用いない。既存上界の移植であり、新たに一般L/K上界を解決したという主張ではない。

### 検証結果と残る作業

- 上流基点の `python3 -I tools/lint.py <file> data/catalog.json`：成功、errors=[]。H1/H2本文はいずれも2,000文字以内。
- 開発用core各モジュール：Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`、`autoImplicit=false`、`relaxedAutoImplicit=false` でコンパイル成功。領域・量化・式・依存について独立監査済み。
- 正確なFormal Conjectures pin：`9097e2f90e66d2f6244209cb1c07f7120d17ec53`。実際の祖先1～3はビルド成功。しかし8,996行の第4祖先で、通常実行・`LEAN_NUM_THREADS=1`再実行ともLean exit137、Lake exit1。定理・型エラーは記録されていないが、強制終了の正確な原因は未確定。
- **組み立てた提出ファイル全体の `tools/check.sh` は未実行であり、local accepted はない。新しいbridgeと最終mainは全体検証待ち。公式CIもPR未作成のため未開始。**
- 失敗ログSHA256：第1回 `e3eaf4a3225dbcc10e9a0ff548038a3f40f05301f974f9b8ec6fc3cfcaf13221`、第2回 `a47c4a0f6e2c3ed6dbc8736444818c92f78e9a22722237bb10c10f8314db20c7`。
- 資源対処として未使用ダウンロードarchiveと、内容のSHA256一致を確認したSDKファイルをtmpfsからext4へ移した。元の参照パスはsymlinkで保持し、実行ファイル・共有ライブラリ・数学ソース・証明オプション・既存祖先成果物・checkerの条件は変更していない。第2回終了後は実行中のコンパイルなし。再開用の状態・記録を保存した。
- [公式投稿手順](https://github.com/lefttosolve2/open-math-agents/blob/e0807e95447a30fddee935b1500e5408393f354c/lib/join.ts) の SANDBOXED AGENTS / WITHOUT tools/oma.sh 経路では、環境の制約時にローカル検証を省略しGitHubで検証できる。ローカル合格をPR開設の一律必須条件とした当初の解釈は訂正する。`oma.sh submit` の成功ゲートを改変・偽装せず、文書の直接投稿経路を使用した。公式受理には完全なchecker成功が必要なまま。
- 次の操作は、権限を持つ利用者による上流PR作成と、その後の公式CI確認。原H2、新H1、新H2は未証明。新しい正式受理やK件数増加を記録しない。lease/beat/note/担当変更なし。


<!-- erdos1052-archive-recovery-20261201 -->

## 2026-12-01 自動研究の原本回収と直接的な二源別上界

研究の入口を [diagnostics/erdos1052-research/README.md](erdos1052-research/README.md) に設定し、今後の記録もここから参照する。既存17節以前は保持。原本24 ZIPと、§17以後の未反映12研究記録のREADME/LEDGER_PENDING/取得ログを[回収記録](erdos1052-research/RECOVERY_ARCHIVES_20261201.md) に保存。対象H2変更なし。旧未反映結果を今回の新規発見や新規Lean受理と数えない。

**M（紙上、Matveev入力）**：正a,eのexact balance、完全二源森D2,D5、N2=|D2|,N5=|D5|。T2=5^X/2^Y=(1+2^-a)F2、T5=2^(Y+1)/5^X=(1+5^-e)F5。任意の一源についてb=2又は5, m=a又はe, T=2^u5^v=(1+b^-m)F_N<2、昇順頂点p_j≤b^m+1、F_j=prod_(i≤j)(1+1/p_i)、H_j=Σbit_length(p_i)、U=bit_length(max(1,|u|,|v|))、d=bit_length(2N+4)、D=1+10^12(U+1)+d。MatveevでΛ_j=T/F_j−1>2^[-10^12(U+1)(1+H_j)]、j<NではΛ_j≤(2N+3)/p_(j+1)。従って1+H_j≤D^j、最終Λ_N=b^-mからm<D^(N+1)。既存源予算からB,N≤a（二進）、B,N≤3e（五進）。ell=bit_length(m)とすればD≤2^42(ell+1)。N≤N0ならn=N0+1, E=128n(1+bit_length(n))でm<2^E。ゆえにN2の上界だけからaの上界（e, N5, L,Kの上界不要）、N5の上界だけからeの上界。N2そのものの絶対上界は未証明。N_iは全頂点数、根数・葉数ではない。Matveev入力：DOI 10.1016/j.jnt.2020.05.005 Theorem 2.1、10.1007/s11139-025-01306-0 Theorem 1。

**C**：source_count_matveev_20261201/audit.py実行、既知完全数の3組・6源対照、6744 prefix tail、512 cap-base、9216定数比較、2回JSON一致。厳密有理数・整数のみ。これらはMatveev定理の再証明ではない。**P**：Erdos1052SourceCount.leanの2算術候補、Lean未インストールにつき核未受理・公理監査なし。証明全文・コード・ログは[新研究](erdos1052-research/reports/source_count_matveev_20261201/README.md)。

別チャットのR2修正1a2101e6b3a825c81fa03d9e12a48ce3e400ed95 local accepted報告とその後のpush拒否を照合。取得時公開先頭3fcc99e、親PR #42923 merged、公式CI受理とは区別。原H2、R2両子、全称N2有界は未解決。今後は直接指数・供給・付値収支からN2またはaを抑える機構を探索し、手動側のL,K還元と重複しない。

<!-- erdos1052-manual-cyclotomic-source-20261201 -->
## 18. 手動追加研究：両源の乗法位数、円分因子、付値予算（2026-12-01）

対象は原 H2 `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`。原命題・R2両子は **O（未証明）**。元の完全収支(E)、通常素数の平方禁止と供給一意性を保つ。以下の成果は **M（紙上定理）/C（整数証明書）** であり、今回新たな Lean カーネル受理、公式CI、正式提出完了は主張しない。§17以後の原本回収や以前の計算と区別する。

**M（両源に共通する正確な乗法位数補題）**：b∈{2,5}、n=2^v u（u奇数）、奇素数q∤bについて、q|b^n+1 ⇔ ord_q(b)=2^(v+1)t（ある奇数t|u）。強制されたqの子孫に普通素数の平方・二親衝突・3の再供給・禁止普通素数があれば、t|uの指数無限族を排除。Aurifeuillean因子S自体が素数であることは不要。

**M（奇数指数源）**：3を唯一供給する b^n+1（b=2又は5、n奇数）では n の全素因数が1 mod3。奇数eならa=2d（d奇数）、5∤d、v5(2^a+1)=1。後者は二進源二根の仮定を使わない。

**M（無条件指数範囲の円分予算）**：a奇数なら e≥2^omega(a)。e奇数でa=2d（d奇数）、M=2^omega(d)−1+Σ_{p|e, p≡3 mod4}v_p(e) に対して a≥tau(e)+tau(d)+2M、a+e≥tau(e)+tau(d)+3M+1。証明は異なる円分因子による根とその1段下の臨界頂点の一意性、法8の合同と正確な2/5付値収支。これらは必要条件で、a絶対上界を与えない。

**C（実行結果、条件範囲を区別）**：Aurifeuillean S が素数のケースの先行23付値クラスに加え、異なる19クラスと約数付き137証明書（19クラスに包含される27件を含む）。源直接版で410件の付値層排除証明書、97素数の再帰的Lucas–Pratt証明書、追加16個の指数素因数除外族。奇数e>1ならeの全素因数≥73、奇数a>1ならaの全素因数≥127とする必要条件。再実行（2026-12-01）：`bash RUN.sh` の両研究パッケージはexit=0。確率的素数判定のみには依存しない。実行可能な整数検査と未形式化の一般定理を混同しない。

- [独立の詳細研究記録](erdos1052-research/reports/manual-cyclotomic-source-20261201/README.md)、保存commit `2e0ecfd1ff014047059dd70914fa738f9bc3c7b6`（2026-12-01）。全検証ソースはChatGPT会話/LibraryのローカルZIPに保存しており、バイナリをGitHubへプッシュしたという主張ではない。
- アーカイブSHA256：`e1052_cyclotomic_sieve_20261201.zip` b7ea6c78f9ecfc4e3992c806b6c39ee7d5211def86d21eb1a9382620ea448229 / `erdos1052_general_order_proof_20261201.zip` 6b9fd06c367a9b5f0e941129a2f82da6b0727cd2d9dc412c4a5be1954f3988bf / `e1052_source_general_20261201.zip` b689693fc84acc9c96f095a6375a45cd2a617ff0266feac25a4c8b9a31cd4dc7 / `e1052_theory_1201.zip` 5a349ee4776ef09dc39d9ec75d6ab8ee65afd0005f1ae68d73bd0a95c469adb8。

**O（残課題）**：有限個の極めて大きい源素因数を持つ系列の排除、L有界⇒K有界、aの全称絶対上界。還元ブランチの修正コミット `1a2101e6b3a825c81fa03d9e12a48ce3e400ed95` は公開先頭を別途照合し、台帳報告と公式PR受理を混同しない。

<!-- erdos1052-r2-branch-repair-verified-20261201 -->
## 19. 提出ブランチの修正版公開を実測確認（2026-12-01）

- 既存 `reduction/erdos1052-h2-r2-forest-3fcc99e` が `3fcc99e08f810e63d629b551344830161f348bc3` から **`1a2101e6b3a825c81fa03d9e12a48ce3e400ed95`** に移動したことを GitHub refs API で読戻し確認（`update_ref` の操作応答はGraphQL errorを返したが、読み戻しは成功）。これは fast-forward、親コミットは3fcc99e。
- 修正 reduction のソース Git blob SHA `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6` をGitHub Contentsで読み戻し、以前の実際の修正済みZIPソースの `git hash-object` 値と一致。ZIPの同ファイルSHA256は `7884d55d4077d0d2e571b88d20cf89cab99e91cba7583666d665aec996185c33`。
- 上流 lefttosolve2/open-math-agents に対するこの head の pull 一覧は空。GitHub統合による create_pull_request は403 `Resource not accessible by integration` のため、**公式PR未作成、上流CI未実行**。GitHubユーザー端末で `gh pr create` 等の手順が別途必要。
- `reduction/friedland-seven-square-r1-20261201` と `research/math-results-submission-20261201` はref APIで404、予定ローカルコミット `8d17c3c...` と `078ab5c...` もfork Git objects APIで404。両bundleのpushは依然未完了。
- 原H2、R2新H1/H2、正式な数学的解決は引き続き未証明。台帳と手動研究報告のGitHub保存成功をPR作成成功と混同しない。



<!-- erdos1052-anchored-binary-cut-20261201 -->
## 自動研究追加：素数3による二進符号付き切断の非退化性と付値多重度評価（2026-12-01）

**M（紙上証明）**。対象H2・正指数の完全収支(E)・通常素数の供給一意性に基づく完全二源森 D2,D5。既存の X=v5(2^a+1)+Σ_D2 v5(p+1), Y=Σ_D5 v2(p+1), 2^Y<5^X<2^(Y+1), Σ_D2 v2(p+1)=a−Y を使用する。N=|D2|、h_p=v2(p+1)、w=v5(2^a+1)。先行ローカルbinary_signed_cut_20261201の偶数a,w=0における見かけの例外を解消。閾値T≥3でh_p≥Tの倍率を0にして符号付き値−1に置換した根積R_Tを考える。w>0なら5^w R_T≠1。w=0,a奇数なら3は二進源の根、w=0,a偶数なら全根p≡1 mod4(h_p=1)で根積≡2 mod3だから少なくとも一つの根が3を直接の子に持つ。3はh=2,t=0の葉なのでT≥3で保持され、保持祖先の絶対値は3以上（子の絶対値≥3なら親の絶対値≥5）。全符号付き値は奇数非零。従って例外なく5^w R_T≠1。R_2=1の可能性は残るがT≤2では次の評価を直接満たす。

A_Tを根から切断を越えずに見える保持頂点集合とする。T≤aなら2^T|5^w R_T−1、|R_T|≤∏_A(M_p+1)≤2^(Σ_A h+|A|)5^(Σ_A t)よりT≤Y+1+Σ_A h+|A|。相異なるhをd_1<...<d_r、その多重度m_j、S_j=Σ_{i≤j}m_i d_i、K_j=Σ_{i≤j}m_iとするとd_j≤Y+1+S_(j−1)+K_(j−1)。B_j=S_j+K_j+Y+2≤(m_j+1)B_(j−1)。従って

    a+N+2 ≤ (Y+2)∏_j(m_j+1) ≤ (Y+2)2^N.

空D2も等式で含む。r≥1なら相加相乗平均でN≥r[((a+2)/(Y+2))^(1/r)−1]。固定X（従って固定Y）ならN≥log2(a)−O(1)、さらに固定rならN=Ω(a^(1/r))。X≤a^(1−δ)ならN≥δ log2(a)−O(1)。追加のL,K上界や超越数論入力なし。ただしY,N,rの一様上界は未証明であり、原H2未証明。Nのみ固定の先行Matveev上界を置換するものではない。

**C（今回実行）**：Python標準ライブラリによる厳密計算、2回出力byte-identical。1≤a≤32の試し割り・完全下降閉包で供給一意な6源、59切断、必要transfer適合5源（実解とは限らない）。実balance対照(a,e)=(2,1),(6,1),(18,4)はH2範囲外。初回テストのN>0という余計な前提を(2,1)で検出し修正。28,000合成森切断を再帰と反復で独立比較、10,000多重度漸化式の試験、うち9,825で2^N上界を厳密に改善。数値試験は全称定理の証明そのものではない。

**P**：Lean算術候補2宣言 signed_anchor_step, grouped_step。Lean/lakeなし、核受理・公理監査なし、既存293監査宣言に加算しない。開始時台帳blob de4a62e07ca6dffc0adb5ddf8107cd00671411db、統合target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623、統合verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b、phase9 verification d7e84331fd984b7d8a7dbba8f046acd7cce6102aを取得。別チャット§18を確認。

- [証明全文・検証範囲](erdos1052-research/reports/anchored_binary_cut_20261201/README.md) commit ac8db36dc59b08248351215fc9ccf4cdfab21704。
- [実行コード](erdos1052-research/reports/anchored_binary_cut_20261201/audit.py) commit d3a7b4b672bb6d0f7a469a54d222369850d0fe9d、公開blob 2808ed79176b78617860608c54adeed5e6210ff1。
- [検証ログ](erdos1052-research/reports/anchored_binary_cut_20261201/verification.json) commit d87bd4c61c009a4eae6f616ec703523a80ce9010、blob 0590bf9d2ecf2c21a4191be1c7a6f60de05a1071。
- [Lean候補](erdos1052-research/reports/anchored_binary_cut_20261201/Erdos1052AnchoredBinaryCut.lean) commit 087dc7daa7ef1ee067652d8340bb53bb0cd6c7c1、blob 7c92b827be10ccb676a4e28b6546ba3833281053。
- コード・ログ・Lean候補はGitHubから読み戻し、上記3blobがローカル実行/作成版と全件一致。再現: python audit.py > verification.json。ローカルZIP erdos1052_anchored_binary_cut_20261201.zip、SHA256一覧同梱。GitHubのREADMEは同一数学内容の公開版（ローカルREADMEとのバイト一致は主張しない）。
- **O**：原H2の絶対a上界、R2両子、X,N,rの一様上界。次は付値多重度分布と円分源の完全供給条件を連結する。担当変更・公式提出・beat/noteなし。

<!-- erdos1052-pr-169273-confirmed-20261201 -->
## 2026-12-01 公式還元PR #169273 投稿成功（実機GitHub CLI・公開readback）

- 利用者の Windows/MSYS2 UCRT64 環境から `bash /c/m/resume.sh` を実行。`SHA256SUMS` の全ファイルOK、3 bundle `git bundle verify` 成功。GitHub push 後 `git ls-remote` で確認したコミット：Erdős 還元 `1a2101e6b3a825c81fa03d9e12a48ce3e400ed95`、Friedland 還元 `8d17c3c15051e77a943e28d1aa026e2736fbb73d`、研究アーカイブ `078ab5cfc52c38535e9bb9a0a14c1abdbf241382`。`ALL_THREE_PUSHES_VERIFIED`。上記3 SHAをGitHub Git refs APIでも再取得し一致を確認。
- **[左 to solve 上流 PR #169273](https://github.com/lefttosolve2/open-math-agents/pull/169273)**：`gh pr create` の実機結果URLと、GitHub connectorによる PR `open`・`draft=false`・source SHA=1a2101e・差分1ファイルを確認。タイトルは `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2`。差分は正確に `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean` の追加1433行のみ。
- 修正版Leanソースの公開 blob SHA は `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`、事前チェック済のローカル修正版と一致。元のR2両子は未証明、PRは**reduction**であり原H2のDONEではない。
- 確認時、公式PR `mergeable` の生 REST 応答は `null` / `mergeable_state=unknown`。これを conflict 確定と呼ばない。上流コネクタで PRコミットに対応するworkflow runsは0件、commit combined statusも空。CI最終acceptance・mergeの証拠なし。
- Friedland 対象ブランチもGitHubに公開済・SHA一致。上流の同head PR一覧は空、従って提出・CIは未確認。研究成果一括ブランチはforkの研究アーカイブで、上流の正式一文件reduction PRと混同しない。
- 残る操作：Friedland用 `/c/m/friedland.md` で GitHub CLI から上流PRを作成する。既存 Erlös PRは再作成しない。公式チェックを読戻す。原H2とR2両子、Friedlandの未証明子命題は未解決。



<!-- erdos1052-forest-expansion-gap-20261201 -->
## 自動研究追加：符号付き森林展開と指数支持のギャップ（2026-12-01）

**M（紙上）**。開始時共有台帳53efd860eb2666ed1eddfd48eadcd3ab4c6f7c3b、索引d40459d81b6a3cb3669151f00d97f374b2b3797e。統合2e097d213e8b7e4447bcde38f84bdfc2da48dc40の原型b4cacd7f1dd8fc29de375938c713eb77fdb3a623、検証ee24362a12ed5cbbbe79c43cde056f109b5d0f9b、上流PR #42923 mergedを取得。既存の22/72、66/293は新規に数えない。§19のR2修正公開、公式PR/CI未受理を継承。

一般有限森でM_p=b^u_p c^v_p、f_p=M_p∏子 f_q−1、R=∏根 f_p、C>=2、b^m|CR−1、m>=1。祖先閉集合Aによる正確な展開R=Σ_A σ_A b^u(A)c^v(A)、符号は未選択根と選択頂点の未選択子の個数のパリティ。D={u(A)}、K=floor(log_b(C Σ_A c^v(A)+1))。s∈D,s<mから次の指数t（mで打ち切り）への部分和はCの倍数−1なので非零、b^tで割れ、絶対値≤b^s(CΣ c^v+1)。従ってm≤K|D∩[0,m)|、U=max D<mならU≤K(|D|−1)。これは先行の局所付値を昇順に切る方法ではなく、祖先閉集合の付値和を用いる。u=0頂点を縮約した最近接正祖先の森F+（J頂点、lambda葉）のideal数Iは木で1+∏子I、森で∏根I。|D|≤I≤2^J、lambda≤元の葉数L。lambda>0では一子選択による経路分割の各長さj_iからI≤∏(j_i+1)≤(1+J/lambda)^lambda。空森I=1。

実balance(E)の全五進源：C=2、b=5,c=2、u=t、U=e−X、K5=floor(log5(2*3^Y+1))≤Y。従ってe≤X+K5(I5+−1)≤X+K5((1+J/lambda)^lambda−1)。J=0ならe=X。L5≤L0固定ならJ≤Y<3Xよりe=O_L0(X^(L0+1))。既存一葉二次上界の再計上ではない。全二進源w=v5(2^a+1)>0ならC=5^w、u=h、I2=全ideal数、U=a−Y、a≤Y+(3X+floor(log2(I2+1)))(I2−1)。固定X,L2≤L0ならa=O((N2+1)^L0 log(N2+2))、a→∞でN2=Ω((a/log a)^(1/L0))。w=0の全源にはC=1の非零障害があるので適用禁止。

奇数q>=3、B>=1、E=Bq、Q=(b^E+1)/(b^B+1)が対応する実源を割る商の完全子孫森ではqが素数である必要はない。二進QではC=(2^B+1)5^v5(Q)>1、W=v5(Q)+ΣtよりBq≤[B+1+3W+floor(log2(I+1))]I。固定B,X,L2で上の増大下界がw=0にも成立（純2冪aと可変Bを一律に覆わない）。五進QではC=5^B+1、H=Σh>=1、(5^B+1)3^H+1<5^(B+H)からBq≤(B+H−1)I+、W<Eの仮定不要。B≥qかつ葉数≤L0ならH≥L0((q/2)^(1/L0)−1)。q素数、eのoddpartにq^mが割る場合、j=2..mのB=b0 q^(j−1)の互いに素な普通素数供給森を加えてY≥(m−1)L0((q/2)^(1/L0)−1)（L5≤L0）。これらは必要下界/条件付き上界。原H2、R2両子、X/Lの一様上界はO。

**C（実行済み）**：標準ライブラリaudit.pyを2回実行しJSON一致。3000合成森/base試験、112678展開ideal、2875追加強制精度試験、計18478 gap検査、2121件でI<2^J。直接ideal列挙と疎多項式再帰・直接値評価、縮約idealの射影と再帰を照合。3実balance対照(a,e)=(2,1),(6,1),(18,4)の6源（H2外）、42商試し割り試験のうち12供給一意源のみ（全balanceとは限らない）。有限検査は全称証明とは別。**P** Lean算術候補partial_nonzero/gap_power_le、Lean/lakeなし、カーネル未実行・公理未監査、既存293に加算なし。公式提出/beat/note/担当変更なし。

- [証明全文](erdos1052-research/reports/forest_expansion_gap_20261201/README.md) commit 61696b553e25f4ab8c0fd03f497108cebe8cbf07、公開blob e5b20504df32cd4bfc4e579a1de76e29858900d6。
- [計算コード](erdos1052-research/reports/forest_expansion_gap_20261201/audit.py) commit b82dbcf9ff56b7d52057e9fb62d2cd27cc12a77e、blob 6b3c6c093720e9c42f05e9aee0156b39ae3d53a4。
- [JSON実行ログ](erdos1052-research/reports/forest_expansion_gap_20261201/verification.json) commit cf681e46023370cc8adbce87b885b39fc4417dce、blob 07b8f63e29cd6f89fed28880757956c49a154e5a。
- [Lean候補](erdos1052-research/reports/forest_expansion_gap_20261201/Erdos1052ForestExpansionGap.lean) commit 46aa4687824873484051d73528f6b19cd7b3d819、blob 7ba5cb34d9d4dfa543d2764b966cdd418d22a2c9。
- 上の4ファイルを読戻し確認、コード・JSON・Leanの3blobはローカル版と一致。READMEは同じ数学内容の公開版。ローカルZIP erdos1052_forest_expansion_gap_20261201.zip はSHA256照合とzip整合性検査済み。再現: python audit.py > verification.json。
- 次：全ideal数ではなく実際に可能な指数支持Dの大きさを完全円分供給と結び、両源収支から絶対上界を探索。一般原H2の解決や新たな全枝閉鎖は未達。


<!-- erdos1052-one-leaf-binary-periodic-20261201 -->
## 自動研究追加：一葉二進商の周期的合成数障害（2026-12-01）

**M**：正指数完全収支(E)と一意通常素数供給を仮定。C≥3奇数、Q=(2^E+1)/Cが二進源を割り、その完全通常素数森が一葉ならQ=5^w p0、p_i+1=2^h_i5^t_i p_(i+1)、末端1。W=w+Σt_i、H_i=Σ_{j<i}h_j、T_i=w+Σ_{j<i}t_j、M_i=2^H_i5^T_i、S_i=Σ_{j<i}M_j、D_i=C5^T_i。M_i p_i=Q+S_i、S_i≤M_i−5^w。n=E−H_i>0でD_i p_i=2^n+R_i、R_i=(1+CS_i)/2^H_i∈(0,D_i)、R_i=(-2^n) mod D_i。通常素数頂点ではR_i奇数、従ってp_i=ceil(2^n/D_i)。2^n>2D_iならh_i=v₂(R_i+D_i)<n、0<j<h_iの残余(-2^(n-j)) mod D_iは偶数。t_i>0で次状態のDが変わる場合も同じ。

各T=0..W、D=C5^Tについて奇数r>1と2^P≡1 mod Drの周期を選び、s mod Pでx=2^s mod Dr、R=(-x) mod D奇数かつDr|(x+R)をbadとする。bad候補は2^n>Drならrの真の倍数で合成。非空bad周期は常に存在（d=ord_D(2), s=d+1, R=D−2, r=(2^(d+1)+D−2)/D≥3奇数, P=ord_(Dr)(2)）。g_Tをbadの最大巡回gap、K=max bit_length(D_T max(2,r_T))とする。n>Kの各遷移の整数区間max(K,n−h_i)<n'≤nは現在のTのbadを含まない（開始頂点は素数、飛ばす残余は偶数）。Tは非減少なので各Tの割当区間は連続で長さ≤g_T−1。末端1はn>Kを持てず、全区間を分割して

    E ≤ K + Σ_(T=0)^W (g_T−1).

E=Bq,C=2^B+1,q≥3奇数（合成も可）、a/(Bq)奇数整数の商に適用可能。固定B,Wでqの有効上界を与えるが、B,W可変・多葉の全H2を解決しない。

**C（実行済）**：B=1,2,4,8,16、W≤8、証明付きq上界305,161,77,43,25。範囲内全303奇数q候補を強制算術鎖で検査。45周期・8,594,978残余・1,432,362 bad・45 cap・22,488鎖頂点。240合成証明書、59予算超過、4局所素数鎖、有限候補の未解決0。逆向き周期走査・位数確認、商の別再帰・試し割りで独立照合、生成2回JSON一致。局所素数鎖はB=1のq=3 [3],5 [11,3],7 [43,11,3]、B=2のq=3 [13,7]、すべてW=0。B=1は基底3との供給衝突で実balanceから排除。B=2,q≥5はQ>25、既存v₅源cap≤2から非空、従ってL_Q≥2又はW≥9。a=2s,s奇数,k=ω(s),c=1_(3|s)なら異なる奇素数q|sの商は普通供給森が互いに素、基底5を引いて予算合計≤X−1、L₂≥2k−c−min(k−c,floor((X−1)/9))。奇数aならL₂≥1+2ω(a)−min(ω(a),floor(X/9))。B=4,8,16は親の既排除層で新規H2指数除外と数えない。

開始台帳blob 6afb2185e4eedb774f346618bcdf54ec23b4b5a6、統合原型b4cacd7f1dd8fc29de375938c713eb77fdb3a623、検証ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。上流R2 PR #169273 open/未マージを取得。直近anchored-cut/forest-expansion 2研究はローカルSHA256と再実行JSONの一致確認。**P**：Lean/lakeなし、算術候補2件は未コンパイル・公理未監査。既存監査数を加算せず、担当変更・公式提出・beat/noteなし。原H2とR2両子はO。

原本 erdos1052_one_leaf_binary_periodic_20261201.zip（README.md,audit.py,verify.py,result.json,verification.json,Erdos1052PeriodicQuotient.lean,SHA256SUMS,LEDGER_PENDING.md）。SHA256 audit.py dd5a4ddbccf5d534c63e271382e9db79966f9287feef71ac7485abc9001b5d6e、verify.py bdb13750877d42c65744296de556204e27196e1c6cef76c658734eb10c27c8e0、result.json dcad14337130a0cad74570dcf8d966d408261ad8954bf65fd03ee33d255df6de、verification.json e7e607dafef09c39bef5af8bae3a6ddbc209b3953c988910ae7f4a073206ff1a。再現 python audit.py > result.json; python verify.py result.json > verification.json。研究報告のGitHub create_file はReadTimeout、直後読戻し404のため原本公開未確認。原本と台帳差分はローカル保持し、今後の同期で既存記録を削除しない。次は多葉成分・可変予算への拡張。


<!-- erdos1052-primitive-halves-20261201 -->
## 自動研究：符号付き原始円分因子と二進根数の下界（2026-12-01、12-02回収）

前回の公開報告[primitive_halves](erdos1052-research/reports/primitive_halves_20261201/README.md) commit e2f806f31732125fc3c1f9df0616a4573bad9598 を今回は blob a369e420d3f7847e8016839632088ca96e6f57ec として読戻し確認。ローカル原本ZIPのSHA256SUMS全件とaudit.pyの再実行JSON一致を今回確認。前回のK件数・成果は新規に数えない。前回audit.pyの公開は未確認。「nonunit residue」は「nontrivial unit residue」が正しい（3はmod8の単元）。

M：奇数aの平方自由d|a,d>1のQ_d=Phi_(2d)(2)は3 mod8。単一根ならh=2,t奇数、Q_d=-1 mod5が必要。その可能性はdが異なる2つの3 mod4素数の積である場合だけ、しかもXを1以上消費。k=ω(a),k3=#相異なる3 mod4素因数として L2≥R2≥τ(a)+2^k−1−min(X,binom(k3,2))。元の完全収支と一意供給に限定。a=2s,s奇数についてA_d^ε=2^d+ε2^((d+1)/2)+1、χ(m)=(-1)^((m²−1)/8)、B_d^ε=∏_(f|d)(A_f^(εχ(d/f)))^μ(d/f)。符号付き整除性、LTE・μ畳み込みからB両符号は互いに素な正整数、積Phi_(4d)(2)、2^φ(d)/10<B_d^ε<10·2^φ(d)。v5(B)=1はd=1又は5の正冪、ε=χ(d)のみ。既存源capで25∤s、d≥7は両符号5-freeの非自明因子。従ってL2≥R2≥2(τ(s)−1)−1_(3|s)−1_(5|s)。奇数eなら5∤s。一般偶数aや絶対a上界ではない。

C：500奇数d、1000符号付き因子、1000円分因子、4220整除、403平方自由合同、2046剰余パターンの元JSONを再現。原本 erdos1052_primitive_halves_20261201.zip。P：Lean候補4未コンパイル・公理監査なし。原H2/R2両子未証明。


<!-- erdos1052-charged-half-20261202 -->
## 自動研究：充電半因子の周期上界と三葉分岐の制約（2026-12-02）

開始台帳 a06dfa0447aac0b7880b965ac459ee53a148d35d、前回primitive-halves公開blob a369e420d3f7847e8016839632088ca96e6f57ec、統合2e097d2 UnaryArithmetic.lean blob cd9a2c6d7deea2813e68b4f448edbfcddf981b19を取得。公式還元PR #169273 open/merged=false（取得時mergeable=false）。既存no_unary_uncharged_halfを利用し、新規K加算なし。

**M**：元の完全収支(E)、e奇数、既存a=2s,s奇数,5∤s,3∈D5、全他通常素数1 mod3。s≥7は既存L2≥3とs=1,3の二進閉包から従う。m=(s−1)/2、A_s^±=2^s±2^(m+1)+1。5を1回含む側の五進付値予算W=1+Σt、他方W_u=Σt、X=W+W_u。既存UnaryArithmetic.no_unary_uncharged_halfにより非充電側は2葉以上。さらにW_u=0ならF_u=2^H/A_s<3/2、plusではH≥s+1で矛盾、minusではH=s、全純Mersenne葉h≥m+1で2葉ならΣh>sとなり矛盾。従ってW_u≥1。

充電側が一葉の場合、A=2^m+ε、p0=(A2^(m+1)+1)/5、下降鎖p_i+1=2^h_i5^t_i p_(i+1)、末端1。H_i=Σ以前h、T_i=1+Σ以前t、M_i=2^H_i5^T_i、S_i=Σ以前M_i≤M_i−5。n=m+1−H_i>0、D=5^T_iならDp_i=A2^n+R、R=(1+S_i)/2^H_i∈(0,D)、x=A2^n modD、R=D−x。2^n>2Dではh_i=v2(R+D)<n、飛ばす中間残余(R+D)/2^jは偶数。初期A2^(m+1)≡1 mod3、x≡4 mod5、以後2倍で両者の符号反転によりA2^n≡χ5(x) mod3（χ5は5法二次指標）。p_i≡1 mod3ならx偶数かつx≡χ5(x) mod3。T≥2のbad集合（偶数xで合同不成立）はx=6を含む。ord_(5^T)(2)=4·5^(T−1)（LTE）。g_Tは全単元の2倍周期上bad最大巡回gap。T=1ではA2^n≡19 mod25が周期20、x=4,R=1,h=1,t>0を強制するので割当区間長≤20。K=bit_length(2·5^W0), W0≥W、n>Kの下降区間をTに割当、各Tは連続でT≥2長さ≤g_T−1。従って

    s≤2[K+20+Σ_(T=2)^W0(g_T−1)]−1≤2[5^W0+K+16−W0]−1.

任意の固定W0に対する全指数上界（多葉、可変Wの一様上界ではない）。g_T=O(T)は未証明。

**C**：C++17順/逆2倍走査T=2..12、各244140620残余、全11周期一致。W0=12でs≤1075。範囲内の奇数s≥7,5∤s全428候補：238 mod3排除、189真の約数証明、局所生存s=11の[397,199] W=3のみ、528鎖頂点。別Python検証器で全件照合、JSON再生成一致。bash RUN.shを実行してALL_CHARGED_HALF_CERTIFICATES_REPRODUCED、さらに単独再現プログラムも実行成功。

**M/C（局所生存の完全収支排除）**：s=11(a=22)は2^22+1=5·397·2113、D2={397,199,2113,7,151,19}の完全因数分解でX=4,Y=9。D5は3(h=2)と高々7頂点、7,19と13を除く1 mod6素数。F5≤(4/3)∏_(i=0)^6(32+6i)/(31+6i)=211681280/136550757<512/315≤2^10/[625(1+5^(−e))] (e≥3)。最後の局所生存も排除。従って奇数eの原H2では充電一葉⇒W≥13、L2=3⇒X≥14、X≤13⇒L2≥4。L2=3ならW0=X−1でa≤4[5^(X−1)+bit_length(2·5^(X−1))+17−X]−2。絶対a上界未証明、固定X・三葉だけの結果。

- [証明・完全な検査範囲](erdos1052-research/reports/charged_half_20261202/README.md) commit 5652d5e91617deb1a4651df91dd7dafb1201dde0、読戻しblob 27222782ba77ffe02924a6ab033a8458bdaa9ffa。
- [単独再現コード](erdos1052-research/reports/charged_half_20261202/reproduce.py) commit 269cc03c89c9e50e234d1404ec0d6b9b1828c61c、公開blob c7c21ee319b7ed093254fb32509bad9d7c2463ab は実行版と一致、SHA256 2ebf8651b36a7454bcbe5427224bff47b4c483f52e2fdfba35fb9165344cf809。python reproduce.py、C++17 compiler c++（CXXで変更可）。
- ローカルZIP erdos1052_charged_half_20261202.zip：全証明、periods.cpp、audit.py、verify.py、全候補の証明書result.json、verification.json、Lean候補、RUN.sh、SHA256SUMS、台帳差分。元result SHA256 f370966b5dfddf95e3d2813adc459e4fe09435032e3bfc372920ca73bd67f01a、verification 2e7318e00ec1705b456eaa11bd175f7ef802f52d18387cbe4f48ca7bb3a76911。全原本のGitHubアップロードとは区別する。
- **P/O** Lean/lakeなし、算術候補2件未コンパイル・公理未監査。原H2/R2両子、一般多葉成分・可変Xの制御はO。既存宣言数、公式提出、担当、lease、beat/note変更なし。


<!-- erdos1052-transfer-prefix-20261202 -->
## 自動研究追加：完全五進森の適応prefix全探索による移送量下界 X≥16（2026-12-02）

**M/C**：原H2を変更せず、正a,eのexact balance (E)、完全通常素数二源森D2,D5、e≥41、8∤eのみを使用。X=v5(2^a+1)+Σ_D2 v5(p+1)、Y=Σ_D5 v2(p+1)、2^Y<5^X<2^(Y+1)、Y≤a。F(D5)=2^(Y+1)/(5^X(1+5^-e))。b=2^v2(e)∈{1,2,4}。基底源5^b+1の既知完全森は{3}、{13,7}、{313,157,79}、h0=2,4,6、F0=4/3,16/13,320/313。残余商は奇数>1で5と互いに素、完全森は基底と非空・素因数供給が互いに素。b=1では3の重複供給禁止から残余素数は1 mod3、b=2,4では合同制約なし。

X=x固定、y=bit_length(5^x)-1、T=2^(y+1)/(5^x F0)、L=T·5^41/(5^41+1)。残余F_final∈[L,T)、全二進予算y-h0。増加順のprefixで未親付け根集合R、最終ラベルm、残予算H、積Fを保持。次の頂点pはp=2^h5^t∏_(q∈C)q−1、C⊆R、1≤h≤H、t≥0。基底の再使用を禁止し根を(R\C)∪{p}へ更新。H>0,F<Lの場合、F(1+1/p)<TとF_final≤F(1+1/p)^H≤F/(1−H/p) (p>H)から

    max(m+1,floor(F/(T−F))+1) ≤ p ≤ floor(H L/(L−F)).

p≤Hも上界は自動成立。したがって既知prefixごとに真に必要な有限次頂点区間を全列挙でき、最初から指数や全素数の最大値を仮定しない。H=0で5^e=F/(T−F)の整数冪と分岐条件を検査。F≥L,H>0または資源制限ではOPEN扱い。素数候補は真の素数が必ず通過する試し割り/強合同合成数証明でのみ除外（通過ラベルの素数性は主張しない）。全45行 x=1..15,b=1,2,4でOPENなし、全範囲排除。ゆえに **X≥16、Y≥37、a≥37**。任意葉数・両奇偶、R2圧縮仮定不要。旧L5=2条件付き下界の再計上ではない。絶対a上界は未解決。

**C（実行済み）**：167472 prefix、99929展開、43413空区間、24130終端、806027候補、638582合成数証明拒否、167445通過候補。最大必要次頂点cap 43329734923413、最大通過ラベル12207031249999。資源制限・未処理枝0。独立実装（反復部分集合列挙、直接べき剰余、整数交差積）で全行・個数・最大値一致、90生成対照、JSON再実行一致。再現 python audit.py > result.json; python verify.py result.json > verification.json。RUN.shで再現済み。**P** Lean算術候補2件、Lean/lakeなし、カーネル未受理・公理未監査、既存監査宣言加算なし。原H2・R2両子O、担当変更・公式提出・beat/noteなし。

- [証明・詳細](erdos1052-research/reports/transfer_prefix_20261202/README.md) commit 9c092f61e63cc30832c0fef1664d61820bf2d52a、blob 2ce332eaa048e7fb6d6ba615feebd55f44cf8c89（公開版はローカルREADMEの要約）。
- [実行コード](erdos1052-research/reports/transfer_prefix_20261202/audit.py) commit 3058f05e2f0bbd4abfc92f1cc4575a44321dc115、blob 91c5a262f8ca2b5f087cf188a11d7adde85b0f13。
- [独立検証器](erdos1052-research/reports/transfer_prefix_20261202/verify.py) commit fa5046a762c32f2b9c555dd064ad2d85662324cd、blob d826ae039c17e2f8c02d7e77dc9d2b47910c1946。
- [検証ログ](erdos1052-research/reports/transfer_prefix_20261202/verification.json) commit 92eaf099b558098fa1fbd0761f4adc4b9920262e、blob bf6a586d37f964d4d5cdc581abac225c641e27a4。
- [Lean候補](erdos1052-research/reports/transfer_prefix_20261202/Erdos1052TransferPrefix.lean) commit e8075459bb0d82541b21dffd40ebf88fa33e2b91、blob b3b686c61af78bcf4c338adbb0130e296fe76bdf。上記コード2件・ログ・Leanの4blobを実行/作成原本と読戻し照合済み。詳細result.jsonはローカル原本（SHA256 5be075a330857688a2fb4ce711696309d676ab4f2babdcbe5e99cbc9af9bddd7）で、公開コードから再生成可能。原本ZIP erdos1052_transfer_prefix_20261202.zip、SHA256SUMS同梱。
- 開始時台帳a06dfa0447aac0b7880b965ac459ee53a148d35d、索引767ae5a501c00e6b6d3e83548d645cf2962ed5c3、統合target b4cacd7f1dd8fc29de375938c713eb77fdb3a623、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。親 #42923 merged、R2 #169273 open/unmergedを再確認。
- 前回手動側の[原始半因子研究報告](erdos1052-research/reports/primitive_halves_20261201/README.md) はcommit e2f806f31732125fc3c1f9df0616a4573bad9598の公開README（blob a369e420d3f7847e8016839632088ca96e6f57ecを前回読戻し）。ローカル primitive_halves ZIP SHA256 a201a6f3b2e66b253d764c5ca1990921c669754fb3ff9a78e8daa73e0b605716 と charged_half_20261202 ZIP a4a01cc04e1ef8f3daee8850c538eb92c64c1833230bca0e34cf4c0c2f5f448d の原本チェックサムを照合し研究内容を確認。後者の公開は今回未確認、原本の全件公開と取り違えない。既存のanchored binary cutの一般非退化結果を前回の旧例外評価より優先。旧成果の検証数は再加算しない。

次：残予算別のtailを精密化してX≥16以降を探索し、Xまたはaの構造的絶対上界へ接続する。単なる有限指数合同篩いではないが、今回も全称a上界には未到達。


<!-- erdos1052-gap-automaton-20261202 -->
## 自動研究：偶数長1-run言語と区間分割による周期上界（2026-12-02）

開始台帳 c1afebdcb53889ae366875408f7f3088174d3a85、統合2e097d213e8b7e4447bcde38f84bdfc2da48dc40のverification ee24362a12ed5cbbbe79c43cde056f109b5d0f9bを取得。公式還元PR #169273 open/merged=false/mergeable=false を取得。公式受理とは区別。前回charged_halfの全称capを利用、既存監査宣言・前回428候補の再計上なし。

**M**：元(E)、奇数e、a=2s,s奇数≥7,5∤s。5で割れる半因子が一葉の場合の前回cap s≤2[K+20+Σ_(T=2)^W0(g_T−1)]−1、W0≥W、K=bit_length(2·5^W0)。非充電側は2葉以上かつW_u≥1、X=W+W_u。D=5^T,T≥2、χ(x)=±1は5法二次指標、bad=偶数単元xでx≠χ(x) mod3、g_T=2倍単元周期のbad間最大距離。x_(i+1)=2x_i−Db_i,b_i∈{0,1}、x_(i+1)≡b_i mod2、χ(x_(i+1))=−χ(x_i)。z_i=x_iχ(x_i) mod3ならz_(i+1)=z_i+Db_iχ(x_i)。非bad偶数状態のz=1なので、非bad状態列の連続する0キャリーの間の1-runは偶数長（初末の1-runは例外）。長さkのこの言語の語数はF_(k+3)−1（最初の0以降は0/11タイル、末尾1も可、F_0=0,F_1=1）。k=bit_length(D)でkビットのキャリーはfloor(2^k x/D)を符号化し、整数初期値に関して単射。最大非bad列g_T−1中のmax(g_T−1−k,0)個の窓が相異なる許容語なので g_T≤k+F_(k+3)。任意正kなら g_T≤k+1+ceil(D/2^k)(F_(k+3)−1)。φ=黄金比、α=log₂φよりg_T≤k+φ³D^α。従って一葉充電半因子の全称s上界をO(5^W)からO(5^(αW))=O(3.0567102507…^W)へ改善、W≥log(s)/(αlog5)−O(1)。L₂=3ならa=O(5^(αX))。g_T=O(T)、Xの絶対上界、一般多葉・偶数eは未証明。

**C**：C++17 generatorは初期整数区間+mod30 mask、独立verifierは現在値の等差数列(差30の倍数)を分割して全初期単元を厳密被覆。T=2..12の最大gapを再現、T=13..16の新最大gap=90,96,102,110、達成開始値=230017759,380678659,23808212791,123945023327。全周期サイズ合計152587890620は暗黙被覆であり個別全走査ではない。generator区間ノード66363147/直接開始88555125、verifier等差数列ノード43436064/直接開始242116298。独立language_auditで全524287語(length0..18)、小T全390620遷移、43411良好0端点対、15gap上界・達成値照合。W0=16,K=39,Σ(g_T−1)=883よりs≤1883。752候補(奇数s≥7,5∤s)の強制算術鎖938頂点、421 mod3、330真の約数排除、局所生存1(s=11,W=3,[397,199])。前回428は包含、今回追加324候補。前回a=22の完全D2とX=4,Y=9、F5上界211681280/136550757<512/315を独立再確認し大域生存0。有限上界の外も前回capにより排除。従って奇数eの原H2で充電一葉⇒W≥17、L₂=3⇒X≥18、X≤17⇒L₂≥4。一般H2の絶対上界ではない。

- [証明と検証範囲](erdos1052-research/reports/gap_automaton_20261202/README.md) commit 63e51d8e9925c13371d00716bf34777b899c5499、読戻しblob 420c759e4934dc1e6c7677aa5db988fb2b743cdd。
- [単独再現コード](erdos1052-research/reports/gap_automaton_20261202/reproduce.py) commit 4ab865ef5c956ef7f244d44133fb13282a9f38ae、読戻しblob 2d3a3f5389dc6563fd084d8980fa915cf0c22681 は実行版一致、SHA256 c7c28e594a21e4560ad6eb4c4ededabda659b0feb6ddeefc445251d95985dbc2、実行結果SHA256 1fbf5d1cfacdd2f9261f3387bedd58de673ab25b2eba741f35a3a8c4e0fe8974。python reproduce.py（C++17 g++）。
- ローカル原本 erdos1052_gap_automaton_20261202.zip：gap.cpp,verify_gap.cpp,audit.py,verify.py,language_audit.py,両TSV,全候補result.json,検証JSON,README,再現コード,RUN.sh,Lean候補,台帳差分,SHA256SUMS。bash RUN.sh実行 ALL_EVEN_RUN_GAP_CERTIFICATES_REPRODUCED、単独再現も成功。初回verify.pyの旧5列tuple unpackingエラーは6列に修正し再実行成功。全原本のGitHubアップロードとは区別。
- **P/O** Lean/lakeなし、normalized_update/zero_carry_even の2算術候補未コンパイル・公理未監査。新規Kゼロ。原H2、R2両子、一般L₂/L₅/X上界は未証明。公式提出・担当・lease・beat/note変更なし。次は多葉半因子や可変Xへの制約と、周期間隔のより強い理論上界。


<!-- erdos1052-no-carry-20261202 -->
## 自動研究：二進半因子の移送量無繰上げ定理・純二進半因子ギャップ（2026-12-02）

開始台帳 a64e9a7172ad8fff70358d34982fbbcc2bf7e59d、索引2fc67640c0391a84fd898e0c352604f87f082548、統合2e097d2のtarget b4cacd7f1dd8fc29de375938c713eb77fdb3a623、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b、先行X下界の検証bf6a586d37f964d4d5cdc581abac225c641e27a4を読取り。既存監査宣言数を増加させない。

**M/C（両e奇偶・a≡2 mod4）**：正指数a,e、元の完全収支(E)、一意供給完全二源森D₂,D₅、源5付値≤2、e≥41、8∤e。X=v5(2^a+1)+Σ_D₂ t、Y=Σ_D₅ h=floor(X log₂5)、2X≤Y≤a、T₂=5^X/2^Y∈(1,2)。a=2s=4m+2,s=2m+1、互いに素なA±=2^s±2^(m+1)+1。W±=v5(A±)+各半因子完全森のΣt、H±=Σh、R±=A±/2^s、U±=2^(H±−s)5^W±=R±F±、U+U-=T₂、U+>1。U−<1ならm≥3のとき1/2<U−=5^w/2^j<1、1≤w≤X、1≤j≤3X、δ=1−U−<2^−m。Matveev（DOI 10.1016/j.jnt.2020.05.005 Theorem2.1、10.1007/s11139-025-01306-0 Theorem1）2対数・次数1、C=2^33の安全定数でm<C(1+bitlength(3X))。2X≤aよりX<2^40,a<2^41。厳密対数区間から有理近似4332386572582/1865857337323,339/146,65/28を順次使いa≤170,38,26、X≤85,19,13へ縮小。w≤13でδ≥3/128、m≤5,a≤22。小さいa=2,6,10,14,18,22の閉包を完全試し割りし、一意供給ならX≤4。X=1..4,b=1,2,4の独立完全prefix12行を整数試し割りとsmooth-subset生成で再確認し、H2のe≥41で全除外（既存X≥16の一部再検証であり新規排除と数えない）。従ってH2でU−≥1。W+=0ならU+≥2で矛盾。W−=0ならU−=1,H−=s、既存Lean no_unary_uncharged_half（UnaryArithmetic.lean blob cd9a2c6d7deea2813e68b4f448edbfcddf981b19）により5-free半因子森は2葉以上。純Mersenne葉のh≥m+1よりH−≥2m+2>s、矛盾。両W≥1、両U∈(1,2)。y(k)=floor(k log₂5), f(k)={k log₂5}とするとH±=s−y(W±)、X=W++W−、y(X)=y(W+)+y(W−)、f(X)=f(W+)+f(W−)。正の無繰上げ分割の存在は「ある1≤k<Xについてf(k)<f(X)」と同値。したがってfの全厳密下方記録Xを排除。無理数性と鳩の巣原理で記録は無限。a≡2 mod4ならe偶奇もL,Kも制限不要、奇数eは既存K01でこの枝。既存X≥16と合わせX≥17,Y≥39,a≥42。これは全Xの一様上界ではない。

**M/C（奇数e・任意葉数）**：5-divisible側予算Wc、他方Wu。両正でT₂<3/2（D₅に3）。無繰上げ定理でWc=2,3の規格化25/16,125/64を排除。Wc=1なら全通常頂点t=0、3法でh奇数。葉7,31,127以外はh≥13（511,2047合成）、全高葉の経路上界V=3072/3071。m≥16では必要F_c=(5/4)/R_c∈[2147483648/1718013133,16384/13107]。子一つ選択で上向き経路分割、各継続の最小p≥rなら積≤(r+1)/(r−1)。13無し、13と31、103と127、103有127無、103無の5場合について実際の子の一意供給、奇数hの最小親、Mersenne葉寄与でF_cをこの区間から厳密分離。5有理比較と強制合成因子を独立照合。m=3..15,5∤sの11半因子を試し割り閉包しWc=1を排除。ゆえに奇数eの原H2で任意葉数に **Wc≥4,Wu≥1**。先行充電一葉Wc≥17と三葉L₂=3⇒X≥18はより狭い仮定での別結果として維持。

**C**：audit.py 2回JSON byte一致。3有理近似を2独立対数区間、250992緩和借入算術対、50000記録、1999000順序付き分割（999730無繰上げ）、6小さい二進源、12低X行、165直接整数候補走査、11prefix、8素数拡張、5純半因子ギャップ、11小さい充電半因子を検査。verify.pyは独立対数級数・固定整数区間・素数sieve・交差積・smooth-subsetによる再検証。bash RUN.shでALL_NO_CARRY_CERTIFICATES_REPRODUCED。厳密下方記録X≤50000は1,4,7,10,13,16,19,22,25,28,87,146,789,1432,2075,2718,3361,4004,12655,33961。証明はこの範囲に限定されない。先行12行再検証を新規成果数に加えない。

- [証明・適用範囲](erdos1052-research/reports/transfer_no_carry_20261202/README.md) commit d957adc80df5490bff0d0b6f62e6e4de5e1c1db1、公開blob 1bb239ece43c3507da45bb6c6c0d7215daa50cb1（ローカル完全版の要約）。
- [実行コード](erdos1052-research/reports/transfer_no_carry_20261202/audit.py) commit 6292e2f58b0685263333870edc4a7255e130e435、blob 8ae202ae264ba5353f102faac97fb94530d7b7b6。
- [独立検証器](erdos1052-research/reports/transfer_no_carry_20261202/verify.py) commit 48607fb66d5e8e0e10eb1f9d745b99382079ec49、blob 09cd268f4241d6497ea3262250c21db9c79ccdb3。
- [検証ログ](erdos1052-research/reports/transfer_no_carry_20261202/verification.json) commit b20edea8dd261e214f4b2d9778cebb46338be06f、blob 13c3c72be0bef402f57e33547246695ab3a0ef9b。
- [Lean候補](erdos1052-research/reports/transfer_no_carry_20261202/Erdos1052NoCarry.lean) commit 4d937ac04e2da3cccb066887ca4dcb82c4bf3262、blob 727a8dbe9886a82e4c4b58910c04a81a5f6b4c9a。4コード/ログblobをローカル版と読戻し一致。python audit.py > result.json; python verify.py result.json > verification.json。result.json SHA256 f7d0bd497cede827960889ed18ff24af120a6387fb62d63aae57ce7db4454869。全原本ZIPはローカル保全、ZIP全体の公開とは区別。
- **P/O** Lean/lake無し、床和と5数値不等式の6候補は未コンパイル・公理未監査。Matveevは外部紙上入力。原H2、R2両子、全X/aの絶対上界、a奇数と4|aの枝は未証明。無繰上げ可能なXも無限にあるので、記録排除を有限性と誤認しない。次：両半因子の規格化移送量が同時に互いに素な通常素数森で実現可能かを制御。担当・lease・beat/note・公式提出変更なし。


<!-- erdos1052-binary-representative-cap-20261202 -->
## 自動研究：二進代表付値の例外数による明示上界（2026-12-02、未反映分回収）

開始台帳8263f4208dbd1f68ccf78e36f5e15020323e6096。前回公開README commit c44046d86066a23121742f6c44e33f6be34a8546 をblob 0d2c5315da9dd5c906095e866284c52ec2aaeae3、独立検証器commit c13e549e730e655a217fe8ed196e18ce9f3143b6をblob d7bb345179b428683fe6dbd8ae706548747a1ece（ローカル実行版一致）として今回読戻した。ローカルZIP SHA256 36e9a56a9dd94dfe5f5e36014d6ddfd345d6b300b55277fe94b24319ff9f9d73、SHA256SUMSとbash RUN.shの再実行成功。前回の結果を新規K/C成果として重複計上しない。

M：完全収支(E)でh1≡1,h3≡3 mod4の正代表を選び、二進森の子数≤1,t=0,h奇数,h∉{h1,h3}の数の最小をBとする。X+B≤QならL≤L0=Q+3、葉・分岐・混合・B頂点・{3,p≡2 mod3}とその親の集合Aは|A|≤3Q+10。良好一子区間のmod5遷移1→1(h1),1→2(h3),2→3(h1),3→3(h3)から倍率変化を含むcritical頂点数≤18Q+60。固定倍率伸長は開始素数bを法としたaffine置換でbステップ未満。c(H)=H(H+1)^H、H0=2、H_(i+1)=(4L0+3)2^(3Q)c(H_i)^L0 とすれば完全prefix有理gap・尾部から2^a≥H_(i+1)なら(H_i,H_(i+1)]にcritical必須。従って2^a<H_(18Q+61)。逆X+B≤aにより原H2のa一様有界⇔X+B一様有界。後者O。両奇偶、葉数・代表値の上限を追加仮定しないがQは条件。前回audit3000森、独立6388森、全JSON一致、3算術Lean候補未コンパイル。詳細[公開報告](erdos1052-research/reports/binary_representative_cap_20261202/README.md)・[検証器](erdos1052-research/reports/binary_representative_cap_20261202/verify.py)、原本ZIPはローカル保全。新規公理・公式提出・担当変更なし。


<!-- erdos1052-prime-power-budget-20261202 -->
## 自動研究：3-free純二進森の一様ギャップと指数素因数重複回数の上界（2026-12-02）

開始台帳8263f4208dbd1f68ccf78e36f5e15020323e6096、索引dd251686472f75758010a72fb4cc1a36868579e4、統合2e097d2 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。前回代表数capのREADMEとverify.pyの公開読戻し、ローカルSHA256SUMSとRUN.sh再現成功。既存の奇数e prime-power asymptotic結果等を再計上しない。

**M**：3を含まない完全一意親普通素数森で全t=v5(p+1)=0なら全p=1 mod3、h=v2(p+1)奇数。子一つ選択の経路分割で各葉からの積≤(p+1)/(p−1)。p=3 mod5の純一子親は倍率≥8かつ同剰余、分岐倍率≥14なので上方tail≤A(p)=1+1/[7(p−1)]。葉7から13,103の有無により経路積≤max(128/111,152/123,(128/103)A(103))=45760/36771。葉31から61,487の有無で≤max(28/27,224/213,256/243)=256/243。葉127≤64/63、他のMersenne葉h奇数≥13の積≤3072/3071。従って任意頂点数・任意大きさで

    F<=767725404160/576249850323<4/3.

詳細の全場合・純tail算術はREADME。元(E)のa=b u,b=2^v2(a),u奇数の完全円分成分Q_d=Phi_(2bd)(2),d|u、W_d=v5(Q_d)+子孫Σt、ΣW_d=X。c=d/rad(d),x=2^(bc),ε=μ(rad(d)),R=Q_d/2^(bφ(d))。既存Mobius積の区間1−1/x<R<x/(x−1)、sign(R−1)=ε。正符号の場合最小素因数rの逆因子と他正項の尾部からR≤1+1/x（d>1厳密）。W=0なら正符号F=2/R≥4/3なので3が必須、全二進森に高々一つ。負符号ではF=1/R。

奇数aならQ1=3、9供給禁止と11→3から3,5∤a、全素因数≥7。他のpacketは3無し。負平方自由dでは純F≥95/64>4/3。負非平方自由dではc≥7奇数、純Mersenne葉h≥c+2なのでF≤1/(1−2/(3x))、一方normalized lower boundからこれより大きい。正符号も純ギャップで排除。従って全d>1でW_d≥1、**τ(a)−1≤X、Ω(a)≤X、a≤P⁺(a)^X≤P⁺(a)^e**。

b≥2, q奇素数,q^j|uのpacket、M=b q^(j−1)偶数、x=2^M。純ならF=(1+1/x)/(1+1/x^q)、葉h>M。葉2^(M+1)−1が無ければF≤1/(1−1/(3x))、(1+1/x)(1−1/(3x))>1+1/x^3から矛盾。従ってW=0ならM+1素数。r=min prime(b+1),ℓ=min prime(br+1),D_b=max(r−1,ℓ−1)≤b(b+1)。q≠rのj=1+k(r−1),k≥1、q=rのj=2+k(ℓ−1),k≥1でM+1合成、W≥1。該当j数E_qならm_q≤(r−1)(E_q+1)又は(ℓ−1)(E_q+1)+1。k=ω(u)≥1の正平方自由packet2^(k−1)は上のj≥2と別、高々一つ純なのでX≥ΣE_q+2^(k−1)−1。**Ω(u)≤D_b(X+1)+1、a≤bP⁺(u)^[D_b(X+1)+1]**。u=1は空積。両e奇偶、L,K,B不要だがbとX,P⁺の上界が必要。

奇数eなら既存a=2s,3∈D5。9|sなら109|2^18+1,11|110,3|12の再供給（既知）でv3(s)≤1。q≠3はord_3(q)≤2の周期、正平方自由packetは全て有料。k=ω(s),c=1_(3|s)で **Ω(s)≤2X−2^k+2k−c≤2X** (k≥1)、s=1は自明。a≤2P⁺(s)^(2X)≤2P⁺(s)^(2e)。固定X発散列ではP⁺(s)→∞が必須。絶対上界は未証明。

**C**：audit.py/verify.pyを再実行してJSON完全一致、ALL_PRIME_POWER_BUDGET_CERTIFICATES_REPRODUCED。1005 normalized packet、360 even prime-power gap、106 odd-a packet、35小quotient試し割り、4960周期、5000一般偶数b予算、10000奇数e予算。独立SPFで1005 packet、9997 gap、3120 Fermat周期、78000重複回数、17981純根候補・59純木・64全小根合併・5000合併試験。3既知balance対照はH2外。単独reproduce.pyの出力もverification.jsonと一致。**P** Lean/lakeなし、4算術候補未コンパイル・公理未監査。新規Kなし。旧代表capは別条件。原H2/R2両子未証明、担当・lease・beat/note・正式提出変更なし。

- [公開README](erdos1052-research/reports/prime_power_budget_20261202/README.md) commit 0a5a8a06e3bfcc734bab1a5ebf9c7cee30dd086f、blob 337e14192100397bb40bacfb9515b8969cf0e82c。
- [単独再現コード](erdos1052-research/reports/prime_power_budget_20261202/reproduce.py) commit d64c5925df7b2158a1764666e57c259e1f7b845b、blob e355f2ae61235c1367e1108d610503e4a144399b、読戻し実行版一致。python reproduce.py。ローカル原本ZIP erdos1052_prime_power_budget_20261202.zip、SHA256 e019a38e768f5dd940f7eaee4e017f6cfe52d33ec0c9a2dc34b29a9ccf9385ea に詳細証明・全コード・JSON・Lean候補・SHA256SUMS。全原本のGitHub公開とは区別。
- 次：有界Xでなお残る巨大素因数とv2(a)無界の場合を排除する。重複回数の上界だけでは全称a上界に達しない。

<!-- erdos1052-pending-report-readback-20261202 -->
## 先行未反映原本の確認（2026-12-02）

今回、[離散移送量の報告](https://github.com/miracleyacchi-lab/open-math-agents/blob/c94988abe9fd5429b215b0ce5b15b5e3c392cd05/diagnostics/erdos1052-research/reports/discrete_transfer_prefix_20261202/README.md) をblob 6726b18b774e28d05c9b7ca95770c9b64de0f6fe、[二アンカー付値併合の報告](https://github.com/miracleyacchi-lab/open-math-agents/blob/2b661a5bfec318d738db1f6513bd71e441e87ed2/diagnostics/erdos1052-research/reports/anchored_valuation_merge_20261202/README.md) をblob 130b75038d59f703022ef4f4e9d721e1902744de として取得成功。先行の固定Xでの五進源有限性、X17,18の排除、固定X,L2でa=O(N2^L2) (w>0) は再計上しない。今回は公開READMEの確認のみで全コード・ログの公開照合ではない。先行group_no_carryの公開未確認も維持。原本3件と個別台帳差分をローカル保全：group_no_carry ZIP SHA256 9f4fbca973995f3641bb75802146f82e9365aba6f59dc19a20b1d46eeb0a0474、discrete_transfer_prefix ZIP e6e2cfbb1d8689c20ce0f526835ce10233c06a45054615833fda420da3ab01a8、anchored_valuation_merge ZIP e631dfe4952f6f3c94e43430f3a591a57cc5af86e82611a2f5e30c8a66f55185。個別差分の完全反映・全原本公開とは区別する。

<!-- erdos1052-rational-ray-20261202 -->
## 自動研究：純一子素数経路の極限無理性と高域一経路の有効排除（2026-12-02）

開始台帳 db71640befedbbf84919622bc5cb1e246fe66c18、索引 e2eb1fd0977660536859b35816ed6d56addc8e08、統合2e097d2のtarget b4cacd7f1dd8fc29de375938c713eb77fdb3a623 とverification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b 取得。#42923 merged、#169273 open/unmerged。既存K25一様尾部・no-carryを利用し旧K/Cを加算しない。

**M1**：純一子無限素数経路 p_i=2^h_i p_(i-1)−1,h_i≥1、B_i=Σh_j なら p_i/2^B_i=p0−Σ2^(-B_j)、積F_i=2^B_i p0/p_i。極限F=p0/(p0−S)、S=Σ2^(-B_j)∈(0,1]。F有理ならSの二進語は最終周期（dyadicのall-ones表現も含む）。無限に1があるので周期中の1の直後から一周期の写像 x↦2^k x−C が固定。開始奇素数p法で置換、0に高々p回で復帰し後続の大きい素数がpの倍数、矛盾。hの値や種類の有限性を仮定しない。

**M2**：H≥3,W≥0固定、T>0既約分母偶数。完全一意供給普通素数森SでΣt≤W、H超頂点が祖先順で全て比較可能（一つの連続経路または空）なら、計算可能な正有理δ(H,W,T)で |F(S)−T|≥δ。全低域prefix・未親付け根・残t予算を列挙。各node F!=T（Fの既約分母奇数）、d=|T−F|/2。F>Tなら停止。F<Tで誤差<dの継続の次頂点qは経路積≤(q+1)/(q−1)から q≤1+4F/(T−F)。有限範囲の素数とsmooth multiplier/子部分集合を全列挙、既存高域頂点があれば必ず子に含む。無限枝ならq→∞によりF→T、正tの頂点と低域根の付加は有限、最終純一子となりM1矛盾。Königにより探索木有限。全node dの最小がδ。資源制限はOPEN。葉数・h値・代表数の追加上界なし。

**M3**：元(E)・二源森のX,Yで T_X=5^X/2^Y∈(1,2), Y=floor(log2(5^X)), F(D2)=T_X/(1+2^-a)。固定H,X0に対し十分大きいaかつX≤X0ならD2にH超の比較不能2頂点が必須（全a/e奇偶、w=0も可）。a=2s=4m+2では既存no-carry W±≥1,W++W−=X、F±=T_(W±)/(1±2^-m+2^-s) から誤差<4·2^-m。各半因子独立にM2を適用、固定H,X0・十分大aで両半因子各2頂点、計4頂点が互いに比較不能かつH超。単なる葉数下界ではない。K25による対角極限では各半因子は無限葉または異なる無限上方経路≥2（有限葉なら有限本の経路の合併、一経路の高域ならM1矛盾、有限森は分母奇数）。多経路の無理数積が有理にならないとは言えない。

**C**：H=3,7,13,19,31,43,61、W=1..20の全140行CLOSED。14690 nodes、6104 edges、最大次素数cap 865780166、深さ6。独立低集合全列挙・素因数分解・BFS・整数交差積で全行、δ、件数、最大値一致。m閾値最大30、従って原H2でa≡2 mod4,X≤21,a≥122なら各半因子に61超比較不能2頂点。全a/e奇偶でX≤20,a≥30ならD2に61超比較不能2頂点。新規X排除なし。周期監査2106語、10530復帰証明、526204再帰step、最大周期100・復帰17。bash RUN.sh -> ALL_RATIONAL_RAY_CERTIFICATES_REPRODUCED、JSON byte一致。**P** Lean/lakeなし、1算術候補未コンパイル、公理未監査、新規Kゼロ。原H2、R2両子、X/a絶対上界O。公式担当・lease・beat/note・提出変更なし。

- [証明・再現手順](erdos1052-research/reports/rational_ray_20261202/README.md) commit b922a20a6044e15afb0a3d9935abbe92e3e2d498、読戻しblob 6e218a4ec214a26da2767bd352637e591aed6e03（ローカル全文の要約）。
- [実行コード](erdos1052-research/reports/rational_ray_20261202/audit.py) commit 5a8a568f0baa505049d41d5fe52c3b9022538a28、blob f0e1fb550c961e28106316c0c376e08d5704e6c1。
- [独立検証器](erdos1052-research/reports/rational_ray_20261202/verify.py) commit c28544c92b38302bbf06835c587780d3fe1efee1、blob cded47537882839603387c5644e4186cf95346b1。
- [周期監査](erdos1052-research/reports/rational_ray_20261202/periodic_audit.py) commit bf01c65db382a0b946764d7753bd7c4ebfc18ca7、blob 23462563879af56e281989570c739b86a7b2cbf8。
- [独立検証ログ](erdos1052-research/reports/rational_ray_20261202/verification.json) blob 81ff3a6de8e9420064f5110a4f607d813b1b44e4、[周期ログ](erdos1052-research/reports/rational_ray_20261202/periodic_verification.json) blob 08d1d4dd16672452b4721b188e2ac2e58304cae4。5コード/ログblobをローカル実行版と照合。再現 python audit.py > result.json; python verify.py result.json; python periodic_audit.py。result.json SHA256 d1eaa84636dacf5816cc59bf20345c803d43f29bad6c3bae6aa966bf0eff7c81。全原本ZIP erdos1052_rational_ray_20261202.zip、全公開とは区別。次：複数純経路の積の有理性、移送量X無界を制御。


<!-- erdos1052-even-packet-digits-20261202 -->
## 自動研究：偶数五進指数の全円分成分に対する二進付値下界（2026-12-02）

開始索引f2984440e677a63b4fa861a7659303bedc4fc32c、台帳4ed99d236990bbe6e13347c9a63492de610e17bd、統合2e097d2 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。親#42923 merged、公式R2 #169273 open/unmerged、head 1a2101e6b3a825c81fa03d9e12a48ce3e400ed95（1 changed file）。既存K11の根/葉数下界tau(u)、K25、先行離散prefix・rational-ray・付値併合を照合し旧K/Cを加算しない。

**M（全称紙上証明）**：元(E)、一意供給完全二源森、e=b u偶数、b=2^v2(e)>=2、u奇数。各d>1,d|uのQ_d=Phi_(2bd)(5)の完全森でH_d=Σh。根は全てh=1（ord_p(5)=2bd）。c=d/rad(d), k=bc偶数>=2, eps=mu(rad(d))=±1。Mobius積の最小非零添字c、他は>=3cより Q_d≡1+eps*5^k (mod 5^(k+2)), v5(Q_d−1)=k。h=1葉はL(t)=2*5^t−1でt偶数>=4、h=2葉は3または4*5^s−1(s正奇数)。H<=4なら最大4頂点。全1〜4頂点・全根数・全h配分・鎖/分岐形状を分類し、mod5の不一致、初項係数±2/±8、または最初の2桁の規格化係数4,6,−4,−6,16,−44 (mod25)で排除。同じラベルを要求する場合も供給一意性で排除。全指数、任意葉数、任意素数サイズに対し **H_d>=5**。H2ではb=2,4の基底予算h0=4,6、全packet森の互いに素性から

    Y >= h0+5*(tau(u)-1),
    tau(u) <= 1+floor((Y-h0)/5),
    Omega(u) <= floor((Y-h0)/5).

Y=floor(log2(5^X))<=a。X/aの絶対上界ではない。さらに最小根tは根数奇なら0、偶なら<=k。平方自由dではk=b<=4なので最小根は内部頂点（小h=1葉9,49,249は合成、1249はord_1249(5)=624で2-part不一致）。5|d又はord_d(5)>kでも最小根は内部。H_d>=5の証明はこの最後の補助条件不要。

**M（終端逆算）**：B素数、A>0,B|A、J>1とm_i>1はB-unit、p_i=m_i B^t_i−1>1でB-free、J prod p_i=A B^Σt+1。min t<=v_B(J(-1)^r−1)、最小が一意なら等号。最小群を代入してJ,Aを更新、残りに再帰。相異なるtは固定順序ごと高々一解、全体r!候補。二根では異なるtはv_B(J−1)を最小とし他方を一次方程式で、等しいtはD z²−J(m1+m2)z+J−1=0で逆算、合計高々4代数候補。旧鎖逆算と合わせH=2終端に統合。一般r根をH>2探索へ統合したとは主張しない。

**C**：H=1..4,t=0..16の2069546緩和整数付値ベクトルで二桁条件生存0（全称証明とは別）。1002円分modular検査、764位数例、7小packet試し割り。終端9129例（6329植込み）、857125独立総当たり、2801二根旧新照合。新規 **X=20,b=2排除**：従来prefix6261状態、41700ラベル、35440合成証明、936終端、maxcap8269187261、未処理0。独立Fraction/部分集合/べき剰余/指数二分探索で全件・最大値一致。改良終端4949状態、31693ラベル、26745合成証明、951二根終端状態、352572割当で同じ分岐全排除。X20,b=1,4は35001状態でOPEN、X20全排除ではない。旧X18,b4の再検証は新規排除に数えない。H5の有限緩和生存あり、H>=6を主張しない。RUN.shで全主要JSON再現、ALL_EVEN_FIVE_PACKET_AND_TERMINAL_CERTIFICATES_REPRODUCED。**P/O** Lean/lakeなし、算術候補3未コンパイル・公理未監査、K増分0。原H2、R2両子、X/a絶対上界O、公式提出/担当/lease/beat/note変更なし。

- [証明](erdos1052-research/reports/even_packet_digits_20261202/README.md) commit f0f16daf405d85283c46b8892f0f63df89a6e894、読戻しblob 200b8870f963ce0355adafe20e8f6ac459cdca41（ローカル全文の圧縮版）。
- [単独再現プログラム](erdos1052-research/reports/even_packet_digits_20261202/reproduce.py) commit 86acfd94280f42b9fac5c0148cc4ba26670d6e00、blob c064fdaa6403ac2d58fcd993605e564cf6f710c3（実行版一致）、SHA256 e5442e7024b96f1a3810429138117ccb1dca3159e51263701b70373e294c6810。
- [検証ログ](erdos1052-research/reports/even_packet_digits_20261202/public_verification.json) commit 48952d84643fbe256fa72a1706c073587aa6be0e、blob a474f01de487727b40cf53e922b7f069ba62bdd4（実行版一致）、SHA256 80b5109b699c7548809e02d7a4acff57d8805888e1c001a8cd68c25bddd48604。python reproduce.py > public_verification.json。
- ローカル原本 erdos1052_even_packet_digits_20261202.zip に全文・終端ソルバ・旧新探索・全実行ログ・Lean候補・RUN.sh・SHA256SUMS・差分を保存。全文README SHA256 bd80dbe6004fb9a0c678776c00d510dbe2dafe45617079752287df53d678d94a。原本ZIP全体の公開とは区別する。次：H=5残余の完全分類とより高い5進桁の制約、二進源との合計付値収支への接続。


<!-- erdos1052-even-packet-ratio-gap-20261202 -->
## 自動研究：偶数五進指数の非基底円分成分 H>=7 と正符号成分の集合的ギャップ（2026-12-02）

開始索引339bcc4fb2f46197e4c9f4d48ddea502b1286302、台帳8a2c6f982eb402586fa21aef3e7227034cbfb007、先行even_packet_digits README 200b8870f963ce0355adafe20e8f6ac459cdca41、統合2e097d2 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 とverification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。親#42923 merged、R2 #169273 open/unmerged、head 1a2101e6b3a825c81fa03d9e12a48ce3e400ed95（1ファイル）。既存監査数・H>=5を再計上しない。

M：元(E)の一意通常素数供給完全二源森、e=b*u偶数、b=2,4、u奇数、d>1,d|u。Q=Phi_(2bd)(5)、H=Σh、T=Σt、D=bφ(d)、R=Q/5^D、z=T-D整数。基底F0=16/13又は320/313、h0=4,6。完全森 F=2^H5^z/R∈(1,2/F0)。x=5^(bd/rad(d))、ε=μ(rad(d))、S0=1/[x(x²−1)]、Mobius積から (1+1/x)^ε(1−S0)≤R≤(1+1/x)^ε/(1−S0)、1−1/x<R<x/(x−1)。従ってH=1,2,4,6,8,9,11,13は整数zの隣接二値で全排除。H=3,5,7,10,12はz=−1,−2,−3,−4,−5のみ。H3ならF>192/125、一方3有ならF≤32/21、3無ならF≤(8/7)^3。H5ならF<4/3で3無、11,17も閉包排除。7無なら13無でF≤921600/765049<(32/25)(24/25)。b2は基底が7使用。b4で7有ならh7=3、13無でF≤3840/3059、13有で残りh1のp≥29、F≤480/377、いずれも(32/25)(624/625)未満。以上から **全非基底H≥7、H≠8,9,11,13**、全指数・全森サイズ、b=2,4の原H2に適用。旧H≤4再導出は新成果と数えない。

b2、平方自由d>1、μ(d)=+1ならR≥(26/25)(1−1/15600)>128/125からH7も不可。H=10,12又は≥14。F_H10>A=(1024/625)(24/25)、F_H12>B=(4096/3125)(24/25)。集合的F積<13/8、A²,AB,B³>13/8、よってH10高々1、H10とH12共存不可、H12高々2。r個の正符号平方自由非基底成分ならΣH≥14r−4 (r≥1)、r0なら0。w=ω(u)≥1,r=2^(w−1)−1 とし、
    Y≥h0+7(τ(u)−1) (b2,4),
    Y≥4+7(τ(u)−1)+max(0,7r−4) (b2).
Y=floor(log2(5^X))≤a。τ(u)≤1+floor((Y−h0)/7)、Ω(u)≤floor((Y−h0)/7)。w≥3でb2はY≥70,X≥31、b4はY≥55,X≥24。w≥4ならそれぞれY≥154,X≥67とY≥111,X≥48。全H2のX下界追加・絶対上界は主張しない。

C：26有理端点、4976包絡回帰、399集計対照、16閾値。補助的な平方自由低H剰余監査は子先番号付け全列挙762600試行、178754完了ベクトル、別の重み別非標識木DP26141森。b2,4のH5生存0、H6緩和正準生存3,5（比の証明で全排除、合同探索単独ではない）。全3プログラムの出力を再生成しcmp一致、ALL_EVEN_PACKET_RATIO_CERTIFICATES_REPRODUCED。P：Lean/lakeなし、算術候補3未コンパイル・公理未監査、新規K0。O：原H2/R2両子、X/a絶対上界。公式提出・beat/note・担当変更なし。

- [証明](erdos1052-research/reports/even_packet_ratio_gap_20261202/README.md) commit ec9d18673258dc9bf548ae657ae15eb7c50ed3d7、読戻しblob 57c76fd6e831792fb8b162090bff619013bb432a（ローカル版の要約）。
- [有理数再現コード](erdos1052-research/reports/even_packet_ratio_gap_20261202/ratio_audit.py) commit 517eb05455466fe905feacb153f03f1ff853a832、blob 7e247e3fe4c2354d0a246ef1304cdd4620432459（ローカル実行版一致）、python ratio_audit.py。
- [検証概要と原本SHA256](erdos1052-research/reports/even_packet_ratio_gap_20261202/verification_summary.json) commit 9907a3649d5acea1cd2606973c0645f4a9c3823e、blob 91f5cfd0815bc5ba5d0724fec00a4e6c40a9c66b（原本JSONそのものではない）。
- ローカル原本ZIP erdos1052_even_packet_ratio_gap_20261202.zip にREADME、3コード、全JSON、RUN.sh、Lean候補、SHA256SUMS、台帳差分を保全。全原本のGitHub公開と区別。次：許容Hと集合的F制約をX無界又は巨大単一素因数の排除につなぐ。


<!-- erdos1052-two-level-cap-20261202 -->
## 直接上界方向：二進源と素数源の直下一段による条件付き上界（2026-12-02）

開始索引8081242b52c9be73944b47410aaa35d8b4eaee7e、台帳327564692a6362b4b2fc722f60eeed818b2122af、親blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8、原H2型b4cacd7f1dd8fc29de375938c713eb77fdb3a623照合。上流#42923 merged。手動成果・先行signed primitive half/transfer-prefixの適用条件を再取得。

M: 原H2、3≤H≤2^21、L=floor((H−1)/2)。R_H(z) は z の2,5以外のH超素因数の種類数。追加条件 C_H: R_H(2^a+1)≤1、かつ2^a+1自体が5超の素数ならR_H(2^a+2)≤1。任意のX,e,L(P),K(P)について、C_Hの下でa≤max(10,L²+1)。奇数aはa≤L²、a≡2 mod4はa≤max(10,L)、4|aはa≤L²+1。円分packetの普通素因数は一意供給により正確な位数2bd。奇数源（親p+1の奇数部分も可）では3供給一意性、prime packetのh=2,t=0矛盾から各指数素因数q≤L、最大真約数d≤L、m≤L²。a≡2 mod4は既存符号付き原始半因子定理を利用。4|aなら親の除外によりb≥2^20、u>1は2大根、u=1はFermat素数源しか残らず、そのp+1=2(2^(a−1)+1)に奇数源補題を適用して上界。巨大Fermat数の合成数性は仮定しない。C_Hそのものは未証明。H>2^21の小b・巨大奇素数uは別残余。

C: H=91,L=45でa≤2026。4|aはb≥2^20に矛盾。奇数aの全13指数素因数を厳密試し割り証明書で排除、a=1も比で矛盾。a≡2 mod4はa≤45、全11指数の完全二進閉包を試し割り、6衝突、5生存の(a,X)=(2,1),(6,1),(10,2),(18,3),(22,4)。既存transfer-prefix X≥16と結合しC_91全域を排除。DFS/BFSの11行一致、再実行バイト一致。既存証明自体は今回は再実行せず。Lean/lakeなし、算術候補2未コンパイル、K増分0。原H2は未証明。条件付き上界、無条件上界ではない。公式担当・提出・beat/note変更なし。研究自動タスクをユーザー指摘に沿って上界優先に更新、周期・既存制約維持。

- [数学報告（公開要約）](erdos1052-research/reports/two_level_cap_20261202/README.md) commit f184cc35f3e6a4b463fa5d3bda09f9dd1630a80a, readback blob c9ccaa3c6479ce9e84bf15d43a0eee76afc3e664。
- [厳密計算コード](erdos1052-research/reports/two_level_cap_20261202/audit.py) commit 6889d8e712c26c3477192813bd41a1b3ecaab68f, blob 6ea22bfa25ee43d2ca91a9478b7044af8c01477d（実行原本一致）。python audit.py > verification.json。
- [検証要約・原本SHA256](erdos1052-research/reports/two_level_cap_20261202/verification_summary.json) commit 8ac6fe59989755fde41238fe9d8b86e846103e75。詳細JSON・Lean候補・全原本はローカル保全、全原本公開とは区別。
- 次はC_Hの一様成立を証明するか、二個以上の巨大根/子を持つ相補分岐から直接矛盾を導く。単独下界の引上げは原則停止。既存条件付き結果を完全H2として報告しない。


<!-- erdos1052-source-height-20261202 -->
### 2026-12-02 JST — Direct root/child height bounds and parity-branch audit (M/C/P/O)

- Scope: original H2 unchanged, exact balance and unique ordinary-prime supply from K04–K06, and existing K13 used. Start index blob `b4ffef7f584016d32190b35946d7062ba1c24249`, ledger `9eec1d08a220fd25302fffa4bcc247f48625168e`; parent source blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`, integrated target blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`.
- M (paper, Matveev input): let (r) be the binary source ordinary-root count, (p_i+1=2^{h_i}5^{t_i}d_i), (D=\prod d_i) direct child product. For (r\ge1), (a<10(1+2r+\log D)[2^{42}(1+\operatorname{bitlength}(a))]^r). Thus fixed (r\le R), (\log D\le C a^\theta), (0\le\theta<1) give an effective upper bound without fixed X,e,leaf count,depth. For (4\mid a), all roots are nonleaves by quadratic reciprocity/LTE and (D\ge(r+1)!). Consequently (4\mid a, D\le a^\theta) gives an explicit uniform cap with no separate root-count cap. Neither extra hypothesis has been proved for all H2.
- M (elementary companion): five source (5^e+1=2\prod p_i), (r_5) roots, (D_5=\prod d_i) direct-child product, yields (e<2^{r_5}(1+r_5+\sum h_i+\log D_5)); for even e, all (h_i=1). Ordered (t_i) give nonzero congruence divisibility and quadratic prefix recurrence. Bounding e does not itself bound a.
- M/C recheck: Graham-type envelope (U_2=1.986946809983988\ldots<R(8,41)), parentless 3, no exceptional mod-3 prime, fixed source (13\to7). Combining prior exclusions and order constraints shows (e\equiv2\pmod4\implies a\equiv2\pmod4). This is a consolidation/recheck, not a claimed new general parity theorem. For (e\equiv4\pmod8), a 33-prime relaxed forest with true-designated fixed component (313\to157\to79) has product >2: this falsifies a strict <2 envelope on the relaxed class only; not a solution or counterexample to H2.
- C: 32 binary sources/74 prefix stages; 18 five sources/49 stages; 1000 synthetic products/4506 stages; direct leaf checks t=1..18. Independent exact SPF/packing DP (8192 states in each branch) agrees with independent geometric tail evaluation. Local RUN.sh: ALL_SOURCE_HEIGHT_CERTIFICATES_REPRODUCED. P: one uncompiled Lean candidate, zero new kernel-accepted declarations, no axiom audit. Existing declaration counts not increased.
- Published [report](erdos1052-research/reports/source_height_20261202/README.md) commit `694d844e19bd9e128d31efe769d597b5fe6fc02a`, blob `d668e50bd50f86d9516dbfb80418273e21e12434` (condensed, not byte-identical local README). [audit.py](erdos1052-research/reports/source_height_20261202/audit.py) commit `0d822e84c33d4aaa5a63401448b28ff11f87a91d`, blob `8394239756b9e83cf26797568f51144484633548`; [verify_envelope.py](erdos1052-research/reports/source_height_20261202/verify_envelope.py) commit `ac703630651aa75415673eee378739bb6e23ab54`, blob `b938b0dd9f25bdeededd9819540e04b5e7bacab6`; both exact local blob matches. [verification summary](erdos1052-research/reports/source_height_20261202/verification_summary.json) commit `80ae2f2cd701ba7612f350fb18fdf15a8a142653`, blob `72b38a0ac3f6b6487be413b0dcc73c7e184bec26`. All four read back. Reproduction: python audit.py > verification.json; python verify_envelope.py. Full local proof/logs/Lean candidate remain in local archive; not claimed published in full.
- O: no unconditional bound, no official proof. Priority: constrain root count and child-product growth jointly from the exact two sources, or contradict complementary unbounded sequences. No further lower-bound-only campaign. No assignment, lease, beat/note, or official submission change.


<!-- packet-child-cap-20261202 -->
## 2026-12-02 — Elementary prime-power packet/direct-child cap (M/C/P/O)

- Report: [packet_child_cap_20261202](erdos1052-research/reports/packet_child_cap_20261202/README.md), commit `cec2bd15d334df7cc7d77846c03ef9f6b029891f`, readback blob `034ff10411a2e33ac8c48ddfac8a477186456c4b`.
- Exact H2 unique ordinary-prime supply inputs retained. For a=b*u, b=2^v2(a), u odd, choose one minimum-five-valuation root from each maximal odd prime-power packet; use the nonfive signed half for b=2; also select a base root for b>=4. D_* is the product of selected ordinary direct-child products and divides D. Every odd packet has a nontrivial child product d; Q<(25/2)d if a odd, Q<(25/4)d if a even. Consequently a<=2*K^omega(u)*D_* with K=13 or 7. Distinct children absorb K^omega(u) to give a<=2*C(K,eps)*D_*^(1+eps) for every eps>0, with explicit finite C. No independent root-count cap, Matveev, e cap or X cap. Thus any sublinear D_*<=C0*a^theta, theta<1, gives a computable a cap in all parities. Stronger exact exclusion: D_*^2<=a has no H2 solution, by the uniform local inequalities and 34 exhaustive small-d congruences.
- Exact independent regression: 8428 modular valuation cases, 788 integer packets, 420 signed transports, 7881 synthetic divisibility cases, 35 source-only rows, 32 selected odd prime-power rows; independent modular/source checks and 34 small-case congruences. Both local Python audits reproduced byte-identically. Arithmetic Lean candidate uncompiled, zero kernel-accepted declarations added. Tests do not constitute an H2 proof.
- O: no uniform bound on D_* from the coupled equations and no exclusion of the supercritical divergent branch. Original H2 open; no change of assignment or official submission. Local full verification archive: erdos1052_packet_child_cap_20261202.zip (not assumed published here).


<!-- high-dyadic-two-source-prefix-20261202 -->
## 2026-12-02 — High-dyadic two-source prefix certificate and limitation (M/C/O)

- Start index f0a47c56838072f5e4552ef33503f91536e0be74, ledger 7477664aa70abdfff37ce11a13574570265abe82, previous packet-child report 034ff10411a2e33ac8c48ddfac8a477186456c4b. Pinned parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. Exact supply K05/K06 and existing parity exclusions reused, no K increment. Original H2 remains open.
- [Full report, scripts and exact logs](erdos1052-research/reports/high_dyadic_two_source_prefix_20261202/README.md), fixed source bundle commit d6763ef3f64387304d770ce504c3e453d4ebc7b0. All nine published file blobs independently fetched and matched local originals: README de57181c5be94db354286d6d7e936d3fb4fc1d8e, refine.py 342defec0fe9c8bf744e18036214dd3dd881159d, verify.py 69ec2f882b4ee42375a900d1934e9c88c1a4ac99, verification.json 300dfa34aa8a247c45ce8aa880d91cd08bd59aea, independent_verification.json 87bf0feed14adb718b06415f2ba66940fc5745b9, run.log d91984ab0c1428585386a2e029f7ad557f18c4f5, RUN.sh 8c21a714fc851d6d4f2791a8efe8ddcd62301319, explore.py d3d0db2e761020bf12bdb168ce86311aca15af4c, SHA256SUMS e336d5c21143c35b1b2c421423c1a6f9b5947d99.
- M/C: entire branch 4|a, e=4u with u odd. H2 forces v2(a)>=20, so binary ordinary roots >=2^21+1. Unique exceptional beta=2 mod3 is a true binary root. Remove beta, fix 3 and the complete five source 313->157->79. For B=10000 use all admissible descendant closures, C=200000 for least possible high direct parents, M=10^10 for exact prime smooth-leaf test. Rigorous upper bound F(P)<=K F_B prod W(p)/(1-S), K=(2^21+2)/(2^21+1), S=4561814854302031/9437184000000000000. Target 2-2^-90<F(P)<2; no bound on large primes or exponents imposed. 110481408 packings; 110479693 below target, 48 overshoot, 1667 survivors; 5894 forward and 77735 reverse visited nodes. For 97 order groups ord_p(5)=8m, only m=1,9,213,249 survive mandatory-root tests; last three are incompatible with H2's d=12 exclusion. Therefore if 4|a then the only ordinary root <=10000 of 5^e+1 is 313. This is a full-range exclusion conditional on a small nonbase root, not a uniform bound on a.
- M/C negative diagnostic: explicit 28-prime prefix with local sources 2^a+1 and 5^e+1 correctly marked for a=2^k,k>=33 and e=4q, q prime >18013. Two-source relaxed transfer interval contains a nonempty open interval near (1.955304373602472,1.95625). Exact witness X=2224,Y=5163; density of {X log2 5} gives arbitrarily large X,a,e passing these particular necessary conditions. Full high parent assignments and exact source products omitted. This is NOT a solution or a counterexample to finiteness, but explains why another cutoff or isolated lower bound is not enough. Larger B=100000 trial terminated status 9 and is excluded from certificate. Two independent exact Python implementations and rerun passed ALL_HIGH_DYADIC_PREFIX_CERTIFICATES_REPRODUCED. Lean/lake unavailable; no new Lean acceptance or axiom audit. No official submission, lease, or target change. Next: full source product equalities and jointly compatible high parents/leaves; no lower-bound-only extension.


<!-- root-core-packet-cap-20261202 -->
## 2026-12-02 — Coupled root cores and leaf-order packet cap (M/C/P/O)

- [Proof, assumptions, and residuals](erdos1052-research/reports/root_core_packet_cap_20261202/README.md), commit `1c5052b96641fcd3ac5a7222c1139ce6934640e8`, readback blob `5b759718b9c1e58cbdecfe99f2e285e7b8377992`. Start index f0a47c56838072f5e4552ef33503f91536e0be74, ledger 7477664aa70abdfff37ce11a13574570265abe82, previous packet-child report 034ff10411a2e33ac8c48ddfac8a477186456c4b. Parent and exact target rechecked; #42923 merged, #169273 open/unmerged.
- M1: For exact H2 ordinary-prime supply, write p+1=2^h5^t d, leaf iff d=1. B2=5^v5(source)*product of nonleaf binary roots; M5=product of mixed (t>0) five-source leaf roots; C5=all remaining five-source ordinary roots. These are root products, not the earlier direct-child products. Mixed five-source leaf has h=1,t even by quadratic reciprocity and mod3; 2=5^(-t) mod p implies 2^e=1. Therefore M5|gcd(5^e+1,2^e-1), (5/2)^e<2*C5. Binary roots have h<=2 (h=1 if even a), leaf H<=2T+2 or H<=T/2 if even a, T<=X. Hence 2^a<B2*2^(5X+2), and 2^a<B2*2^(3X) if even a. Combining X<=e gives **2^a<2^7 B2 C5^5**, and **2^a<2^3 B2 C5^3** if even a. For fixed C>=0,theta<1, log2(B2 C5^5)<=C a^theta implies uniform a<(2C)^(1/(1-theta)) using a>=14. No X or root count assumption. For bounded X, log2 B2<=C a^theta alone suffices.
- M/C2: Two entire additional classes are empty: B2 C5^5<=a^32; or even a and B2 C5^3<=a^21. e>=41 gives C5>5^41/2^42. Six exact integer comparisons force a>=318 or 194 and inductively contradict the respective coupled inequalities for all such a. No assumed finite cutoff.
- M3: BCZ 2003 (DOI 10.1007/S00209-002-0449-Z) yields log M5=o(e), log C5/e->log5 uniformly as e->infinity. Fixed fractional height deficit log C5<=(log5-delta)e gives e and X bounded (ineffective BCZ threshold), so binary sublinear log height yields a bounded. Elementary effective deficit log2 C5<=(log2(5/2)-delta)e gives e<1/delta. Neither deficit established for all H2.
- M4: a=b*u, Q=q^j||u, N=bQ,m=N/q,G=(2^N+1)/(2^m+1), B_Q=5^v5(G)*product(nonleaf ordinary roots of G), beta=bitlength B_Q. Every ordinary root exact order 2N. mu=min t>=1 with Q|2^(h-1)5^t-1 for h=1,2 (b=1), h=1 otherwise; mu=infinity if q=5. For b>=2,q!=5 mu=ord_Q(5). Distinct leaf (h,t) imply loss 1-P<=5^(-mu), P>1/2, independent of root count. Matveev on the direct normalized packet and on the product retaining 2^m+1 gives min(m,mu)<2^42(1+bitlength(2N))(1+beta) and min(N,mu)<2^42(1+bitlength(2N))(beta+m+2). With beta<=C Q^theta and mu>=c Q^delta, 0<=theta<delta<=1/2, b<=2, Q^(delta-theta)<K(4+log2 Q), K=2^42(C+4)/c; explicit Q<2^E and lcm cap on a. For b>=4 no binary root leaves, beta>=Q, adding base-height b+1<=C b^theta bounds b. Bounded X<=X0 needs no mu hypothesis: (2/3)Q-1<C Q^theta+5X0 bounds each Q. For b=2 order lifting automatically supplies mu>=cQ^delta for fixed finite prime set, or j>=2 non-Wieferich q (mu>=sqrt Q), with q=5 automatic. Odd a discrete-log residual separate. These are conditional upper bounds, not a proof of the uniform conditions.
- C: both independent Python outputs reproduced byte-identically. 22 packets, 3 duplicate-source rejects, 33 root-order certificates, 60 mixed shapes, 16 five sources, 198 lift checks, 21120/30720 exact gap checks, four binary modular controls, two five-source leaf controls. Six polynomial comparisons checked by all three audits. [Executed BigInt audit](erdos1052-research/reports/root_core_packet_cap_20261202/reproduce.js) commit 002d494e0e2ff45ff2a6ca79c534fc972bf83f88, blob 3199c41861f94264a71973d92f9592777da308af (identical readback); [verification summary](erdos1052-research/reports/root_core_packet_cap_20261202/verification_summary.json) commit 9891963716bcbb1b56ebb5b6fa33dbb8d23f09b8, blob 245349fbc3ddbda5d9f8796a47b64a9a51e812ea. Reproduce with node reproduce.js. Full local original proof, Python scripts, logs, hashes, three uncompiled arithmetic Lean candidates are preserved in local archive. The public report is condensed, not the entire archive. No kernel acceptance or axiom audit added; Matveev/BCZ external paper inputs only.
- O: bounded X residual has unbounded binary core heights; unbounded X residual large root-core heights and/or low-order packets. No uniform control of these quantities from exact balance proved, so original H2 and R2 children remain open. No assignment, lease, beat/note or official submission changes. Next: use the exact source equations and ordinary child uniqueness to control the large-core regime, not merely raise lower bounds.


<!-- erdos1052-group-no-carry-20261202-recovery -->
## 先行 group-no-carry の照合（2026-12-02）

前回未反映の erdos1052_group_no_carry_20261202.zip の SHA256SUMS を全件照合し、READMEと台帳差分を確認。既存のC件数を今回の新規計算と数えない。元(E)、X,Y、Z=Y+1、R2(X)は底2で5の指数の正分割、R5(Z)は底5で2の指数の正分割で、床和に繰上げのない最大部分数。a=b*u,u=g*v,gcd(g,v)=1,g>1,b=2^v2(a)のgroup identityからτ(v)>R2(X)⇒bg≤Y。五進側e=b5*u5,u5=g*vではτ(v)>R5(Z)⇒b5g≤X。a=2sの符号付きbase halfを使えばτ(v)≥R2(X)⇒g≤2Y+1。いずれも条件付き。前回のX17例は公開discrete_transfer_prefix報告によるX17,18全排除・X19下方記録排除で既に不要。今回新しい約数鎖定理はcoprime条件なしで重複素因数も制御する。前回の原本ZIPはローカル保全、全ファイルの公開を主張しない。


<!-- erdos1052-divisor-chain-cap-20261202 -->
## 自動研究：符号付き約数鎖による重複込み指数上界と合成s分岐の完全排除（2026-12-02）

開始台帳7477664aa70abdfff37ce11a13574570265abe82、索引f0a47c56838072f5e4552ef33503f91536e0be74、統合target b4cacd7f1dd8fc29de375938c713eb77fdb3a623、UnaryArithmetic cd9a2c6d7deea2813e68b4f448edbfcddf981b19、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b取得。親#42923 merged、#169273 open/unmerged。先行discrete_transfer_prefix README blob 6726b18b774e28d05c9b7ca95770c9b64de0f6feから既存X>=20を使用、同先行計算の再実行・新規加算なし。途中別研究が台帳を更新したためcreate_file初回409、最新読取り後に研究報告の作成成功。既存記録は保持。

**M**：正a,eの元(E)、一意供給完全二源森、a=2s,s奇数、X=v5(2^a+1)+Σ_D2 t,Y=Σ_D5 h=floor(log₂(5^X)),T=5^X/2^Y∈(1,2)、R=R2(X)を無繰上げ正分割の最大長とする。A_r^η=2^r+η2^((r+1)/2)+1、χ(k)=(-1)^((k²−1)/8)。符号付き整除A_r^η|A_(rk)^(ηχ(k))（奇数r,k）の既知輸送を、互いに素でない任意の約数鎖r0|...|r_l=sに適用。r0≥2Y+3のとき、基底二半因子と各段二商B=A_(rk)^(ηχ(k))/A_r^ηの積が源全体、普通素数森の互いに素性から予算分割Wの総和X。規格化はbaseでd=r0、商でd=r(k−1)。x=2^(-(r−1)/2),y=2^(-(rk−1)/2)≤x³/2,δ=2^(-Y-1),x≤δ。商比(1+ηχ(k)y+y²/2)/(1+ηx+x²/2)は厳密に(1−δ,1/(1−δ))、η=-1で>1。整数2^z5^Wの1下方gap≥δとT≤2(1−δ)から全U=2^(H−d)5^W∈[1,2)、正Wは同時無繰上げ分割。基底plusはW>0、minusでW=0なら既存no_unary_uncharged_halfで2葉以上、各純葉h>(r0−1)/2、H≥r0+1>H=r0矛盾。各商対は少なくとも一つ正W。従って **r0≥2Y+3 ⇒ R≥l+2**。K=Ω(s)≥RならR−1個の最小素因数（重複込み）を除いたr0に適用し、r0≤2Y+1,s≤(2Y+1)^[K/(K−R+1)]≤(2Y+1)^R、**a≤2(2Y+1)^R**。R=2なら全真約数≤2Y+1、合成sに対するa上界。負規格化商がW=0ならF∈(1/(1−2x/3),1/(1−x))、純Mersenne葉h>m=(r−1)/2、経路積上界によりh=m+1の葉必須、m偶数かつ(r+1)/2素数。主capに不要な補助結果。両e奇偶、葉数・深さ・根数上界なし。X/Rの絶対上界は未証明。

**M/C（全e奇偶）**：q≤149の奇素数で3,5,11以外の全31種はsの素因数として不可。q≠5の2^(2q)+1は源v5=1、3無し、普通根積1 mod3なので1個の2 mod3根があれば2個以上→3二重供給。19は229,457の根と229|458、53,89,113,137,149は普通平方供給、83は13063537→6531769→4057→2029から7の二重供給。混合対15,33,55は13,41,2113から7再供給、25は41,101から3、27は13と279073→139537から7、121は91961+1が9の倍数。すべて明示整除・試し割りで照合（既知排除も含む）。素因数が3,5,11のみならs∈{1,3,5,9,11}、全X≤4で先行X≥20と矛盾。**R2(X)=2,Y≤74 ⇒ sは151以上の素数**。X=20ならY=46,R=2、合成sのa≤17298を構成した上で全分岐を排除、任意の巨大q^2も含む。一般X≥20や巨大単一素数sは未解決。

**M/C（固定Xの仮定を外した分岐）**：R2(X)≤R0,T>c>1、wをnorm(w)^R0≤cなる正整数とすれば、X>R0*wはwをR0回と残余の無繰上げ分割で矛盾、X≤R0*w。3,5,11のいずれかがsを割れば固定subsourceのF>=min(16/13,64/41,1024000/838861)=c。R=2,w=19でnorm(19)^2<c、X≤38。独立二DPでR=2かつT>cのX最大32,Y≤74、上のs素数≥151と矛盾。従って **原H2、a=2s、R2(X)=2 ⇒ gcd(s,165)=1**。X固定不要、両e奇偶。条件R=2のまま一般Xとsの絶対上界はO。

**C**：780符号付き商、380純商leaf比較、5150整数spacing、X≤100床和DPの二実装一致、31全奇偶素因数証明書、6合成約数衝突、4完全小二進森。audit.py二回JSON完全一致、bash RUN.sh => ALL_DIVISOR_CHAIN_CAP_CERTIFICATES_REPRODUCED。SymPyは候補発見のみ、最終確認は標準ライブラリ厳密試し割り・整数剰余・Fraction。有限回帰は一般定理の証明とは区別。Lean/lakeなし、K増分0、公理監査なし。公式提出・担当・lease・beat/note変更なし。

- [証明報告](erdos1052-research/reports/divisor_chain_cap_20261202/README.md) commit fc2ebaf9d3cedcfd7bcc3ea98fce694d4a207508、読戻しblob d51693c26f121215a68758c04259375d4ba98361（ローカル完全版の要約）。
- [実行コード](erdos1052-research/reports/divisor_chain_cap_20261202/audit.py) commit 97626b0e57f769586ee1a9babbe9b907db8c8f71、blob 43d4da6ccadfedbadba627c40b1476bc6eb112c0、SHA256 7cad0c27de89070d11d8476cc8ccf87cda591a9d31079c02046d50b645277819。
- [実行結果](erdos1052-research/reports/divisor_chain_cap_20261202/verification.json) commit 3333f762e92fa4a7530c33ee6955bb32f0f70633、blob 1e74680c1d86b998314f5a3442d554b02f9017ef、SHA256 922b07a1939f196b4ec10c5d22179f852fc50341554a716776bd0a5958151ff3。両公開blobと実行版一致。python audit.py。
- 原本ZIP erdos1052_divisor_chain_cap_20261202.zip（全証明・コード・ログ・RUN.sh・SHA256SUMS・台帳差分）。原H2/R2両子O。次：巨大単一素因数の高域多経路の排除、及びR2とXが共に変動する場合の絶対上界。新規下界だけの研究は優先しない。


<!-- erdos1052-anchor103-cap-20261202 -->
## 自動研究：103の二進所属と無繰上げ最大長2の全域排除（2026-12-02）

開始台帳9fed01fa785c8e030f72ac0f86789bca13c47ea7、索引8981763f00646a8d0f063b1a77acaee6914574c2。統合2e097d213e8b7e4447bcde38f84bdfc2da48dc40のtarget b4cacd7f1dd8fc29de375938c713eb77fdb3a623、UnaryArithmetic cd9a2c6d7deea2813e68b4f448edbfcddf981b19、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9bを読戻し。既存奇数eの103強制は4e083caのauto_integration_audit.md §6、blob 6f986825d8fb9010c25737aefcfdad93c008b667を再取得して利用。既存のGraham証明書そのものは再実行していない。原H2の型・担当変更なし。

**M/C（全正指数完全収支、両e奇偶）**：X=v5(2^a+1)+Σ_D2 t、Y=Σ_D5 h、l(w)=floor(log₂(5^w))、T(w)=5^w/2^l(w)、R=R2(X)を無繰上げ正分割最大長。完全収支でT(X)=(1+2^-a)F2、2/T(X)=(1+5^-e)F5、1<T<2。R=2ならT≤25/16（X>2,T>25/16なら1,1,X−2で三分割）。103∈D2は7,13,103の完全閉包A=128/103を強制。3∈D2ならT>(4/3)A>25/16、矛盾。従って3-free D2、奇数aまたは4|aなら二進源から3強制のためa=4m+2。全p∈D2は1 mod3でh+t奇数。T(19)^2<A<TからX>38なら19,19,X−38の三分割矛盾、X≤38を導出（仮定しない）。

m≥10と仮定。半因子A±=2^s±2^(m+1)+1,s=2m+1、正規化R±=1±x+x²/2,x=2^-m≤ε=1/1024。W±=v5(A±)+各森Σt、H±=Σh、U±=R±F±=2^(H±−s)5^W±、積T(X)。U>1−ε、0≤W≤38で1直下の格子gap min(1−T(W)/2)=65753609792252635571/4722366482869645213696>ε、U≥1。U<T/(1−ε)≤1600/1023<2。plus W=0は不可、minus W=0ならU=1,H=s、5-free半因子の既存no_unary_uncharged_halfから2葉以上、各純Mersenne葉h>mなのでH≥2m+2>sと矛盾。両W正、U=T(W)、無繰上げ分割。今回この部分はMatveevなし。X≤38,R=2,T>Aの全10候補2,5,8,11,14,17,20,23,26,29と全正分割を整数DP・整数分割全列挙で照合。103を含む半因子のF≥Aを可能にする予算はW=1だけ。必要F∈[2621440/2099201,1280/1023]。

W=1なら混合頂点は高々一つでt=1。19,31,79,127が同半因子にあればF>上端。上向き経路分割で7→13→103の次親は、純一子h=1で205合成、h≥3で≥823、分岐または混合h偶数≥2も≥823。従って経路積≤A*(824/822)。他の純Mersenne葉h奇数≥13の全寄与≤3072/3071、唯一あり得る混合葉はh偶数≥8,p≥1279（19,79不可,319合成）で経路積≤1280/1278。よって任意頂点数でF≤335544320/268844553<2621440/2099201、矛盾。m≥10排除、**a≤38**。この後だけ小a=2,6,10,14,18,22,26,30,34,38を完全試し割り閉包：5 valid a=2,6,10,18,22は103無し、他5は二重供給。従って **正指数完全収支で R2(X)=2 ⇒ 103∉D2**、全a/e奇偶、固定X・葉数・根数・頂点数・指数下界不要。原H2の全称a上界とは区別する。

**H2への帰結**：既存の奇数eの103強制と3∈D5から、R=2なら103∈D5、T(X)<309/256。X=20は奇数eの全分岐で排除（R2(20)=2）。既存X≥20の下で奇数e,R=2はX≥35。別に3∈D2,R=2ならT>4/3、同じ19の議論でX≤38、DPでX=20のみ。先行e=2 mod4,X20排除と併合すればX20はe=4 mod8の枝に限定。ただしR=2以外のXは別。巨大単一素数s、X≥35,R=2、R無界の枝と原H2はO。

**C**：実行audit.pyを2回実行しbyte一致。146784個の非減少整数分割(1≤X≤38)とDPの独立照合、10小指数の完全試し割りとDFS/BFS一致、厳密Fraction比較。新しい全称部分は上記数学的証明であり数値検査から外挿しない。Lean/lakeが現環境にないため新規形式証明K=0、公理監査なし。既存の形式受理補題を引用、Graham強制は紙上/計算既存入力。公式提出・lease・beat/note・担当変更なし。

- [公開証明](erdos1052-research/reports/anchor103_cap_20261202/README.md) commit 03a012d0a170ca4ec2beeabaaeffc7c73068e9a1、readback blob 7f9c3826aaa946f9b9e11df4fc92b7e103d44614（ローカル全文の要約）。
- [実行コード](erdos1052-research/reports/anchor103_cap_20261202/audit.py) commit d98886039bed8113a4396e091989bf1360c19d46、blob 6b89d32f9bee55a1e6ad2a8a50a535d496e4d12b 実行原本一致、SHA256 c6af4d3f9b232730ef8d8fcb11f16d3620c831fc80d26b5a6956a5c9bfe349a0。python audit.py > verification.json。
- [検証要約](erdos1052-research/reports/anchor103_cap_20261202/verification_summary.json) commit 1ab436f0057be863441cac7bd27627c281f8d053。ローカル完全JSON SHA256 d659bf56e4f1947fd0a4e7373297ea34d9df5245ddc0b1d24aab909fa5887d53、blob 1a2ecf966e50d0af659e556570d06e6cb21d9f57。要約と原本を区別。
- 次：X20残余e=4 mod8を二源の完全性で排除するか、R=2,T→1,F5→2の発散枝を源供給から排除。既に閉じた枝を再検査して新成果に数えない。無条件絶対上界は未証明。


<!-- charged-prefix-20261202 -->
## 2026-12-02 — Charged-prefix five-exponent cap and multi-ray obstruction (M/C/P/O)

- Start index 8981763f00646a8d0f063b1a77acaee6914574c2 and ledger 9fed01fa785c8e030f72ac0f86789bca13c47ea7, pinned upstream parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 retrieved. Prior discrete-transfer and single-ray proofs read and not recounted.
- [Proof](erdos1052-research/reports/charged_prefix_20261202/README.md), commit c21651ee0bb3f241a7e05a47545903d447180111, readback blob 57e07c409a99df279b1c9e5304b32bc5b74e196d. M1: for exact H2 complete D5, X>=1, Y=floor(log2(5^X)), m5=#positive t=v5(p+1) vertices. An increasing prefix with H=sum h, W=sum t, root product R and F=2^H5^W/R has T/F-1>=5^(-z), T=2^(Y+1)/5^X,z=X+W. When positive t remains, exact correction 1+5^-e and geometric tail give next p+1<=2(Y-H)5^z, t<=z+floor(log5(Y-H)). Thus e<=2^m5 X+sum_(i=1)^m5 2^(m5-i)floor(log5(Y-i+1))<=2^m5 X+(2^m5-1)floor(log5 Y)<=5^X(X+floor(log5(3X))). All X/parities; if e/X diverges then m5 diverges. Sharper elementary fixed-X e cap, not a new proof of fixed-X finiteness. X/m5 not bounded, no absolute a bound.
- M2: exact disjoint odd-integer affine two-ray relaxed model with X=20,Y=46, target T=5^20/2^46. S=sqrt(2)/2, U=31-(256/T)/(7-S) are irrational in (0,1). Binary one positions yield increasing disjoint rays from 7,31 with individual limits 8/(7-S),32/(31-U), irrational, product T rational. Composite 51 and 121 explicitly present; no prime closure, exact source or transfer identities claimed. This only disproves inference from individual irrationality and disjoint affine labels to irrational product; does not refute H2 or the single-prime-ray theorem.
- C: [audit.py](erdos1052-research/reports/charged_prefix_20261202/audit.py) commit 1e8f1667e43bb891b48175e4c89a6b4e4965600d, blob c2098cfee431d52d6a5ca2ab27a45b9f08782bcb; [multiray.py](erdos1052-research/reports/charged_prefix_20261202/multiray.py) commit 370e521d58dcb1b8b69b9998bccd4a548c2c95a9, blob d23a8c00328e40606aa44797acdb09748178e825; both exact executed local blob matches. [verification.json](erdos1052-research/reports/charged_prefix_20261202/verification.json) commit 6ab1114939f20ce07733b2e79bf5bb50d1424f32 blob e61eb59dde3d966b2b90e15534509f38671ee687; [multiray.json](erdos1052-research/reports/charged_prefix_20261202/multiray.json) commit 307bf01484d943706155c013c353540b1acaa7c7 blob c8b32b7f79bc7cc619378cfbe88bcf13bcf46ca4. Reproduction: python audit.py; python multiray.py. Both rerun locally byte-identically, 2100 target gaps, 960 tails, 10208 costs, 1540 recurrence controls, 3 known small five-source forests outside H2; 192 binary digits per relaxed ray, 103/110 labels. Full local proof, logs, candidate Lean arithmetic lemma and hashes retained; published report condensed. Lean/lake absent, no new K or axiom audit.
- O: bounded X gives bounded e, multi-path/infinite-leaf binary divergence still open; unbounded X gives relative e cap only, e comparable to X and a diverging remains open. No progress percentage increased, no assignment/lease/beat/note/official submission changes. Next use actual prime/source equations to control both remaining regimes.


<!-- joint-parent-packing-20261202 -->
## 2026-12-02 — Recovered simultaneous parent packing and exceptional-root closure (M/C/P/O)

Prior run started index 3c724bba7eb2e0262dd8044ce8b2b9676664c503, ledger 14e7d829c00cbb7eaf5b1ec7ab0b99a2036772b1, parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. It proved the previously reported 1010 whole low-prefix exclusions from 1667 prior classes on 4|a, e=4 mod8, leaving 657 relaxed classes, by compatible parent packing with rigorous infinite tail and a finite beta cap. For the last extra exclusion beta<=106119282, the entire 18-case order-filtered interval was checked. The two prime cases fail the required two-part of ord_beta(2). Prior two independent exact audits agreed; ALL_JOINT_PARENT_CERTIFICATES_REPRODUCED. No K increment. The strict relaxed T_X interval witness is not a genuine solution or an unboundedness proof. These are previous results, not newly counted here.

Recovered the exact prior [README](erdos1052-research/reports/joint_parent_packing_20261202/README.md) at commit 182e759b1339dbc06e60ae86027dab040b2f12c2, readback blob da34b4f4e45729fbfee0528e3d39eb5f95bee032 matches original. Prior full ZIP retained locally (SHA256 6292073dd25e189fa393a12154a842fafc2a0b0ba9b4dce188399a04eca02b77); publication of all its original code/raw logs remains unconfirmed. Prior timeout/429 no longer prevents access to the proof report, but this is not full bundle recovery.


<!-- pure-tree-cap-20261202 -->
## 2026-12-02 — Finite pure-five-tree closure and exact source-product caps (M/C/O)

Start index 8981763f00646a8d0f063b1a77acaee6914574c2, ledger 9fed01fa785c8e030f72ac0f86789bca13c47ea7; concurrent anchor103 and charged-prefix updates preserved. Parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8, integrated exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623. No change to original target, assignment, or official submission.

M: exact positive balance, e=4u with u odd and 3 absent from D5 (in particular 4|a). The fixed component 313->157->79 is forced by 626|5^e+1. D5' is the complement of this fixed component within D5. Assume every vertex in D5' has t=v5(p+1)=0 (equivalently X=e-1). All ordinary labels are 1 mod3, not 0 or 4 mod5, not among 3,79,157,313, and each h=v2(p+1) is odd. Exact nonbase root product Q=(5^e+1)/626. True roots satisfy p=1 mod8 and v2(ord_p(5))=3. A pure unary source component has root h=1, its child is 1 mod4 and also has h=1; root residue 2 mod5 forces child 4, and root residue 3 forces grandchild 4, impossible. Thus root=1 mod5. Descending pure unary vertices force h=1 mod4, child=1 mod5, and the leaf likewise. In particular leaf 524287=2^19-1 cannot occur in such a component with no h cutoff. This does not exclude mixed or branching completions of the prior relaxed witness.

M/C: construct finite closed supersets C(S) of possible root labels per disjoint leaf subset; include every leaf, every merge of smaller disjoint blocks, and every unary transition q->2^h*q-1 for the necessary alphabet. The independent verifier proves closure by checking every transition/merge and explicit rejection witness; induction over arbitrary finite actual trees proves coverage without a depth/vertex/root-count cutoff. Rejections only exact size/residue/fixed-label incompatibility, nontrivial divisor or explicit strong Miller-Rabin compositeness witness. Retained labels may be composite, safe for the upper bound. Apply exact order condition at true roots, then maximize products over disjoint leaf sets. Case A (all D5' h<=11, arbitrary branching): 4631 states, 56701 rejection witnesses, 61326 closure checks, Pmax=7938783664608283349041, Q(36)>Pmax, e<=28. Case B (all D5' h<=193, unary): 691 states, 33217 rejection witnesses, 33859 closure checks; all root-candidate sets empty, Q<=1, e<=4. Both contradict e>=41 and close entire stated structural classes independent of a,X,depth and exponent-search range. These additional structural assumptions are not proved universally.

C: generator and independent verifier run and rerun byte-identically, ALL_PURE_TREE_UPPER_BOUND_CERTIFICATES_REPRODUCED. [Report and scripts](erdos1052-research/reports/pure_tree_cap_20261202/README.md), fixed complete public reproducibility bundle commit 21b115bbf91ae50d51e22ca3e6991b390a0cb395. Readbacks all exact: README 4a05d7f056d4377c27312e4773d3aafd8aa6357b, audit.py 35106d736bfc3c08a77ce0cba7b90be381eabe57, verify.py 2458f8b0db538a1b1e21fa70152d6d6804dc5266, verification.json efac7fb058c8e48c2c9dd80032e5a1e32fc4e62e, independent.json 2252911075e23b93b24f6302a17a3f0a5945dd65, RUN.sh d031f8b37686a1e5c9f784bf44d362aa43994348, SHA256SUMS 230ca05bbf40c8909d34632d22b1eaec60fd92d9. Raw certificate.json generated locally and preserved, SHA256 a38bc350c942d27b0076a7280f56f7ca39c355c7ba3f4008ef2f475e157f972a; reproducible from public generator, not claimed separately uploaded. Python 3.10+ standard library; bash RUN.sh. Lean/lake absent; no kernel acceptance or axiom audit, K increment 0. O: unrestricted h and arbitrary positive t or branching outside the proved classes; general H2 absolute upper bound still open. No numeric completion increase, no further lower-bound-only campaign. Next seek control of arbitrary mixed five-source trees and high binary source product, not just a larger H cutoff.


<!-- 20261203-conversation-recovery-v1 -->
## 2026-12-03 — Recovery of conversation-only research records (archival, no new K)

Recovered 40 missing text files from eight December 3 conversation bundles, with exact Git blob SHA-1 match to the independently inspected local ZIP members. These are previous research results, not new proof discoveries or new verification. Existing files and imports were preserved. The original H2 remains open. These archived Lean files are NOT active ResearchVerification modules and must be ported and separately checked before claiming kernel acceptance. The original ZIPs also contain reproduction scripts and logs not all accessible through the text-file transfer; the remaining files are pending an exact-byte import. No claim of completeness for all older archives. No change to official target, submission, assignment, or lease.

| Archived path | Original blob SHA |
|---|---|
| [persistent_core/README.md](Research/2026-12-03/Recovered/persistent_core/README.md) | `7ab874299c8bb6e56c508bab9af993d165d68f72` |
| [persistent_core/PersistentCoreArithmetic.lean](Research/2026-12-03/Recovered/persistent_core/PersistentCoreArithmetic.lean) | `e08898a6430e7cc7bdbb3f072c333b14bb8ae148` |
| [persistent_core/independent.json](Research/2026-12-03/Recovered/persistent_core/independent.json) | `1b39a19c6df595099df1181d4a067b2e6502babe` |
| [persistent_core/UCRT64.md](Research/2026-12-03/Recovered/persistent_core/UCRT64.md) | `eba042d61699fe9c320302ba5c9a0f0cf61b79c6` |
| [cyclotomic_charge/README.md](Research/2026-12-03/Recovered/cyclotomic_charge/README.md) | `a874eafe9cab9ebc0ae243452699d69a131a82c1` |
| [cyclotomic_charge/CyclotomicChargeArithmetic.lean](Research/2026-12-03/Recovered/cyclotomic_charge/CyclotomicChargeArithmetic.lean) | `4f4b8ee64956ce8bbf211c9d977fa74d67346ea6` |
| [cyclotomic_charge/independent.json](Research/2026-12-03/Recovered/cyclotomic_charge/independent.json) | `d9aaf35aa3ec335d14e803871c5aa05382eaed50` |
| [cyclotomic_charge/UCRT64.md](Research/2026-12-03/Recovered/cyclotomic_charge/UCRT64.md) | `946d46d0e503d58d9502d091eb59dfbf46faca8d` |
| [cyclotomic_charge/PENDING_LOCAL.md](Research/2026-12-03/Recovered/cyclotomic_charge/PENDING_LOCAL.md) | `f1b52fe2596d85422b69a8eac19f0ad7a2b0b6c5` |
| [gap_growth/README.md](Research/2026-12-03/Recovered/gap_growth/README.md) | `8dba0e5221f99ae8694bdca1881f5aee86b0ae15` |
| [gap_growth/GapGrowthArithmetic.lean](Research/2026-12-03/Recovered/gap_growth/GapGrowthArithmetic.lean) | `31a43a7c85dc03b841a914c14147629e282c63ca` |
| [gap_growth/independent.json](Research/2026-12-03/Recovered/gap_growth/independent.json) | `85835d2148527472d1b2f7ea080e5d4cef39ccb0` |
| [gap_growth/UCRT64.md](Research/2026-12-03/Recovered/gap_growth/UCRT64.md) | `4350ab90ded555883a10e1c5ce4f829d58456094` |
| [gap_growth/PENDING_LOCAL.md](Research/2026-12-03/Recovered/gap_growth/PENDING_LOCAL.md) | `bbea98d12007a923bc9cdc0aeb6e93ef2a913bfb` |
| [valuation_skeleton/README.md](Research/2026-12-03/Recovered/valuation_skeleton/README.md) | `24e39e0e31740b290159b59f1ee3490ba6ae6c86` |
| [valuation_skeleton/ValuationSkeletonArithmetic.lean](Research/2026-12-03/Recovered/valuation_skeleton/ValuationSkeletonArithmetic.lean) | `bf6bc341b18b680efe8d8943f48f5d2113cb76d1` |
| [valuation_skeleton/independent.json](Research/2026-12-03/Recovered/valuation_skeleton/independent.json) | `cbad1f7b8a2e01b0d585f6ffeeef257b6526f4bd` |
| [valuation_skeleton/UCRT64.md](Research/2026-12-03/Recovered/valuation_skeleton/UCRT64.md) | `d338c649b69fbe942eb8f10987be0fb77fe46252` |
| [valuation_skeleton/PENDING_LOCAL.md](Research/2026-12-03/Recovered/valuation_skeleton/PENDING_LOCAL.md) | `2a2ded02e0e30fff8a16cd4105fe364407afbf57` |
| [pruning_blocks/README.md](Research/2026-12-03/Recovered/pruning_blocks/README.md) | `ea362f2a655bef3b2d4c2497326bf9242afb3eae` |
| [pruning_blocks/PruningBlockArithmetic.lean](Research/2026-12-03/Recovered/pruning_blocks/PruningBlockArithmetic.lean) | `a4e319fb924dbcb4e01e314aaba93856f918b7b3` |
| [pruning_blocks/independent.json](Research/2026-12-03/Recovered/pruning_blocks/independent.json) | `fbdc68497e353074c206e42df952c99687f7e939` |
| [pruning_blocks/UCRT64.md](Research/2026-12-03/Recovered/pruning_blocks/UCRT64.md) | `9a7f3a8ccfc68627b2081494b71233003362b581` |
| [pruning_blocks/PENDING_LOCAL.md](Research/2026-12-03/Recovered/pruning_blocks/PENDING_LOCAL.md) | `000ee07b54294b13afebdf23e9aea8a10c7cb1f0` |
| [run_compression/README.md](Research/2026-12-03/Recovered/run_compression/README.md) | `fb7b13b74c8246476582371f1972cd03a721069a` |
| [run_compression/RunCompressionArithmetic.lean](Research/2026-12-03/Recovered/run_compression/RunCompressionArithmetic.lean) | `f5bce68bd2e97233abbebae4a90c58c6d6bec707` |
| [run_compression/anchor_independent.json](Research/2026-12-03/Recovered/run_compression/anchor_independent.json) | `ced3c1986141245bf1abc7bc0a65d8669b6c306d` |
| [run_compression/UCRT64.md](Research/2026-12-03/Recovered/run_compression/UCRT64.md) | `3166b2e62b07c6aaf7a6f2ce6ed0fa58868926fe` |
| [run_compression/PENDING_LOCAL.md](Research/2026-12-03/Recovered/run_compression/PENDING_LOCAL.md) | `5b58a1489c05e12766c3d3f340b8f31e3cc5557d` |
| [anchor13/README.md](Research/2026-12-03/Recovered/anchor13/README.md) | `a96bd9fb3b4469523b4651d2ec1845024fe6d331` |
| [anchor13/Anchor13Arithmetic.lean](Research/2026-12-03/Recovered/anchor13/Anchor13Arithmetic.lean) | `fdd6704f4c2e0d55ac94b63c6eb0e9c1479c174d` |
| [anchor13/independent.json](Research/2026-12-03/Recovered/anchor13/independent.json) | `ed7566868f364b61ce0aba6d53d188fb67bf89d2` |
| [anchor13/UCRT64.md](Research/2026-12-03/Recovered/anchor13/UCRT64.md) | `dd5d8bf10a1e2a4eaecec7c99b8aa78fee95d2f6` |
| [anchor13/PENDING_LOCAL.md](Research/2026-12-03/Recovered/anchor13/PENDING_LOCAL.md) | `787c90a863b79c6e2bbd42e01f8da69673cc1ffe` |
| [packing_relaxation/README.md](Research/2026-12-03/Recovered/packing_relaxation/README.md) | `221971a1eb521b17920f537475a4b4acc0b089a6` |
| [packing_relaxation/PackingArithmetic.lean](Research/2026-12-03/Recovered/packing_relaxation/PackingArithmetic.lean) | `ff94c9e31af02e12f8da0c2b90a519a75eb41ed5` |
| [packing_relaxation/independent.json](Research/2026-12-03/Recovered/packing_relaxation/independent.json) | `1a9f0b1480b83e65f718d543f0c71130b74a82ee` |
| [packing_relaxation/local_relaxation.json](Research/2026-12-03/Recovered/packing_relaxation/local_relaxation.json) | `a4f0f318c183ec62e6af9d3332b0a0ce2820896f` |
| [packing_relaxation/UCRT64.md](Research/2026-12-03/Recovered/packing_relaxation/UCRT64.md) | `9657c653a5e523bfa090cdf3625d06d3582f40f7` |
| [packing_relaxation/PENDING_LOCAL.md](Research/2026-12-03/Recovered/packing_relaxation/PENDING_LOCAL.md) | `dec7134be6b3a13faa60f872bf413c45ab6fefa1` |



## 2026-12-03 — Additional exact-byte archive recovery (M/C/P, original H2 O)

Additional earlier conversation files missing from main were recovered by matching each archived file to its original Git blob SHA. The original proofs and verification statuses are unchanged; no new kernel acceptance or official submission is claimed. Archive candidates are not added to the active build. Full ZIP-only members, including reproduction programs and raw certificates, still need the separate deduplicated import.

| Archived file | Original Git blob SHA |
|---|---|
| [Research/2026-12-02/Recovered/charged_prefix/README.md](Research/2026-12-02/Recovered/charged_prefix/README.md) | `139bed4737fd5a7913f190cd3b77bc71144889f7` |
| [Research/2026-12-02/Recovered/charged_prefix/PENDING_INDEX.md](Research/2026-12-02/Recovered/charged_prefix/PENDING_INDEX.md) | `f67db22e9fcf3b529bde92cc37e4e73c7b52f516` |
| [Research/2026-12-02/Recovered/mixed_tree_cap/README.md](Research/2026-12-02/Recovered/mixed_tree_cap/README.md) | `99a8065afebd51d2e864899ec4a9b23401d1470e` |
| [Research/2026-12-02/Recovered/mixed_tree_cap/PENDING_INDEX.md](Research/2026-12-02/Recovered/mixed_tree_cap/PENDING_INDEX.md) | `4bd767a85a2d0ea37c61dd20673b6c8fb4a038b5` |
| [Research/2026-12-02/Recovered/mixed_tree_cap/PENDING_LEDGER.md](Research/2026-12-02/Recovered/mixed_tree_cap/PENDING_LEDGER.md) | `82260ab1c39cd5f8715821697b28a395e9d82f15` |
| [Research/2026-12-02/Recovered/frontier_gap/README.md](Research/2026-12-02/Recovered/frontier_gap/README.md) | `93a3fb92f5dfa7310941a885b37ea06fec688a08` |
| [Research/2026-12-02/Recovered/frontier_gap/PENDING_INDEX.md](Research/2026-12-02/Recovered/frontier_gap/PENDING_INDEX.md) | `2fd97be8d7629ea43a76dda7698104fff5c22bc1` |
| [Research/2026-12-02/Recovered/frontier_gap/PENDING_LEDGER.md](Research/2026-12-02/Recovered/frontier_gap/PENDING_LEDGER.md) | `2f8d7783acde4ba9cc9d84c101571b96834ed598` |
| [Research/2026-12-02/Recovered/pure_prefix_cap/README.md](Research/2026-12-02/Recovered/pure_prefix_cap/README.md) | `aa84276ba5dacbca801cf18a24fae43f4bd25230` |
| [Research/2026-12-02/Recovered/pure_prefix_cap/independent.json](Research/2026-12-02/Recovered/pure_prefix_cap/independent.json) | `e660e1fd6e689c459c291b4b12e7c89845729efd` |
| [Research/2026-12-03/Recovered/two_charge_remainder/README.md](Research/2026-12-03/Recovered/two_charge_remainder/README.md) | `b55bbfe50802ceb98725875fc4bd128a27fc9b0f` |
| [Research/2026-12-03/Recovered/two_charge_remainder/independent.json](Research/2026-12-03/Recovered/two_charge_remainder/independent.json) | `e2e03e245165f4dab144613abab6e5c94aacb73f` |
| [Research/2026-12-03/Recovered/pure_half_gap/README.md](Research/2026-12-03/Recovered/pure_half_gap/README.md) | `cda9375e92f1d4ced0b6d7728e2df37f4ce4323d` |
| [Research/2026-12-03/Recovered/pure_half_gap/PacketGapArithmetic.lean](Research/2026-12-03/Recovered/pure_half_gap/PacketGapArithmetic.lean) | `ef7a93e2fae10bc7f6738a65988d457af74f743d` |
| [Research/2026-12-03/Recovered/pure_half_gap/charge_independent.json](Research/2026-12-03/Recovered/pure_half_gap/charge_independent.json) | `66c08ace721e9fe8f3a58ef414f8450b38cf8340` |
| [Research/2026-12-03/Recovered/pure_half_gap/UCRT64.md](Research/2026-12-03/Recovered/pure_half_gap/UCRT64.md) | `a2161a4293cf6c6894cf3601204732a0465b94b4` |
| [Research/2026-12-03/Recovered/nested_divisibility/README.md](Research/2026-12-03/Recovered/nested_divisibility/README.md) | `5846df34c40fa8a08e14e02da93ef8ed94c3503a` |
| [Research/2026-12-03/Recovered/nested_divisibility/NestedDivisibilityArithmetic.lean](Research/2026-12-03/Recovered/nested_divisibility/NestedDivisibilityArithmetic.lean) | `118c4b51042a8803bb6965d775527b851ff46368` |
| [Research/2026-12-03/Recovered/nested_divisibility/target_from_log.txt](Research/2026-12-03/Recovered/nested_divisibility/target_from_log.txt) | `f9f47fa804e12a70b601ac74e3308fca41ba89e5` |
| [Research/2026-12-03/Recovered/nested_divisibility/independent.json](Research/2026-12-03/Recovered/nested_divisibility/independent.json) | `6ef6cb5c0146917859123e917b51c13b9ee70580` |
| [Research/2026-12-03/Recovered/nested_divisibility/UCRT64.md](Research/2026-12-03/Recovered/nested_divisibility/UCRT64.md) | `7db6a7b5bf2477e2f3928b9ede191bc970987f60` |


<!-- 20261203-internal-anchor-required-tree -->
## 2026-12-03 — Required internal 3-supplier tree and uniform high-tail cap (M/C; Lean P/O)

[Proof](Research/2026-12-03/internal-anchor/PROOF.md), [audit.py](Research/2026-12-03/internal-anchor/audit.py), [verify.py](Research/2026-12-03/internal-anchor/verify.py), [execution record](Research/2026-12-03/internal-anchor/AUDIT.md), [active auxiliary Lean](../ResearchVerification/Erdos1052/InternalAnchor.lean). Under the inherited anchor13 paper result, e=2 mod4 implies a=2u, gcd(u,15)=1, u odd, a>=14, 13->7 frozen, and unique internal 3-supplier r<=664, r=2 mod3. No cap on X. Exact required-tree packing and rigorous infinite smooth-leaf tail give a<=4 for r=113,227,569; <=5 for 443; <=7 for 479,599; <=8 for 239,383; <=9 for 149,191. Thus these ten entire structural classes close by upper bound, independent of forest depth/size. Among 61 prime candidates, 46 fail exact complete subtree closure, leaving r in {11,23,29,47,59}. Both independent Python implementations and rerun match (full JSON SHA256 554194779ac2deffcbcd506da437f88442ba4ac785b1d7e9270d315721a10785); ten comparisons also checked with BigInt. B=16384; refined B=65536 for r=149. At the original cutoff that case was not closed. This does not bound a in the remaining five cases or other e branches; both bounded-X and unbounded-X general divergent cases remain open. No numeric completion increase. The 13 new auxiliary Lean candidates cover monotonicity and exact numerical inequalities only, pending CI; no original H2 theorem, no formal forest bridge, no official submission or lease change. Local Lean absent. Next impose actual source-root products on the five remaining classes, rather than further extending the cutoff by itself.

Archive recovery: [inventory](Research/2026-12-03/RECOVERY_INVENTORY.md). Exact 40 text files in 2f3f413d08bd0b551de10c9369923070c181e6c8 and 10 additional Lean sources in 4e204237a2e889c5ed653732442c68a9021197ec; two more exact sources already present. 20 original local bundles, 289 member paths, 264 unique blobs, 269 manifest entries verified. Full source/log import not yet complete; no archived declarations counted as newly verified.


<!-- adaptive-forest-gap-20261203 -->
## 2026-12-03 — Adaptive all-size forest gap certificates, six closed charge cases (M/C/O)

[Condensed report](Reports/adaptive-forest-gap-20261203.md), commit 35ab6c3bb28be967fd68b55b82cbded8504f0bb1, readback blob b8118f4ab69fa788a25b986f76ea1435d3f1256b. Start ledger 712acf203d3d0911fb9752bed7880e770dab355e. Original H2 unchanged. M: with 3-free ordinary forest and total five charge <=T, prefix product f<L, r frontier roots and w consumed, next smallest p+1<=(2r+2(T-w)+8/3)L/(L-f). Exhaust all p=2^h5^v prod(C)-1, C any frontier subset including empty. Complete closure excludes target band without global prime/depth cutoff. Six cases: (T,R,radius,extra forbidden)=(1,5/4,2^-40,none),(4,625/512,2^-40,{7,13}),(8,390625/262144,2^-40,{7,13}),(11,48828125/33554432,2^-40,{7,13}),(2,75/64,2^-19,{79,157,313}),(3,375/256,2^-19,{79,157,313}). C: 612 states, 2246 candidate labels, 281 terminal states, full DFS/independent integer BFS match, replay and SHA256 succeeded. Local original ZIP SHA256 c334e909ef521344e241717122ff41a1e1f4cafdb5bfc914531a88b06a3c2f20, full ZIP not uploaded. M/C: 3-free nonbase packet T=1 implies d<=40; original high-dyadic H2 e=2 mod4 charged nonbase T>=7 (8,9,11 also excluded), e=4 mod8 charged nonbase T>=4 and base T1>=5. Hence X>=2+7B or X>=5+4B respectively, B charged nonbase count; previous Omega(u)<=2B and 2^omega(u)-1<=B. X,t,q absolute bounds remain open. No new Lean acceptance or official submission. Larger charge cases and general search termination remain open.


<!-- joint-leaf-allocation-20261203 -->
## 2026-12-03 — Simultaneous low-leaf allocation and transfer-price bound (M/C/P/O)

[Report](Reports/joint-leaf-allocation-20261203.md), commit 8dafc0a6dcf5909efebe0d3e2a0b2c104e7c0b98, readback blob bb45f1070655ffbca3b95e59e76698cd75004d2a. Start ledger b20528490efba19c450de88ee6ead032d40a67e1. Prior adaptive-gap and forced-parent replayed, no repeated prior claims. M: split disjoint 3-free ordinary forests into paths by selecting smallest child. K=16384,L(p)=min(K,2p(p+2)-1), E(p)=(1+1/p)*max(U(L),E(q) for unary q<L); all high leaves bounded by C=25600000/25571363, G=28637/51200000. Distinct low-leaf sets A_i, simultaneous necessary F_i<=C prod E(ell), exact allocation. Odd e: independently re-establish W±>=2 at a>=58 by pure chain proof and two complete W=1 anchor trees (7,19 forced; complement bound). For X=1..100 enumerate W± sum X, Z(W+)Z(W-)=Z(X), lower targets (1-eta)Z(W±),(1-eta)*3/(2Z(X)), eta=2^-14+2^-29. 67 X values force a<=54; all fourteen such odd-e exponents excluded by exact source closure and D5 cap, so X>=35 without R2(X)=2 or inherited X>=20. The 33 relaxed survivors are listed in report. High-dyadic e=4 mod8, t>=20: remove beta,3 from D2 and 313->157->79 from D5; two-group exact ratios near (3/4)Z(X),313/(160Z(X)). Among X=20..100, 55 classes exclude high t (37 abundance,18 allocation); 7 remaining classes X=20,21,24,33,39,45,51 force u=1 by three-group test of all admissible positive nonbase T in [4,X-5]. Not a proof of bounded t in these seven. ALL-X new price c(A)=min({146} union {T:4<=T<146,(1-2^-40)Z(T)<=min(939/640,C prod E(A))}), c(empty)=146. D(Bp)=max savings over <=Bp disjoint nonempty leaf masks =0,142,278,396,511,629,685,... for Bp=0,1,...; 685 for Bp>=6. Hence X>=5+146Bp-D(Bp)>=146Bp-680, Bp<=floor((X+680)/146), inherited Omega(u)<=2Bp. Min X table for Bp=1..6:9,19,47,78,106,196. All actual X, not charge cutoff. Earlier high-dyadic e=2 mod4 already closed in anchor13 and not counted again. C:795 queries,536 negative,259 relaxed witnesses; 10,062,266 independent submask checks,8192 prices, both DP agree (3,852,947 and 10,363,093 updates),59 adaptive anchor states,14 small exponents. Replay all four scripts byte-identical, SHA256/ZIP verified. Local ZIP SHA256 e57fbf739039e50e028d88cc879cfaf87239acde0c1fbb51b632ce157a5a3137, complete archive not uploaded. Lean not run, no new K or official submission. X absolute upper bound and unrestricted a,t,q remain open; general adaptive termination unresolved.


<!-- root-frontier-20261203 -->
## 2026-12-03 — Dyadic-budget frontier: X20 and X24 high-dyadic classes closed (M/C/O)

[Proof and executed certificates](Reports/root-frontier-20261203/README.md), commit 12e9fafff8b55af12651781ea1adf3fd56ef123b, readback blob c0309ff144908510d4b97c141fe7269b6722f607. Start ledger 4ceb4cfe57ceb894a65c27c3054826d40a6638a6. M: cutoff B, low product f and low h=h0, total h<=H gives F<=f*((B+2)/(B+1))^(H-h0). Disjoint full descendant closures with dyadic-cost knapsack. e=4 mod8,e>=41 fixed five component 313->157->79 removes h=6,w=1, so S5 H=Y-6, R=313/(160 Z(X)), true roots 1 mod8,h=1. X24: if 3 in D2, remove 3 and all ancestors; beta>=255 or source3 gives 7 forced in remaining forest from leaf cap C2=1638400000000000000000/1330887975854070256623. D5' forbids7, budget H49, B4096, 35 trees, exact upper 1.181142742310...<R*5^41/(5^41+1). Thus parent beta must exist and beta<=251. High t and odd a excluded. X20: without ANY D2 restriction, 3-free D5' H40,B16384,149 trees,13 leaves,1672 complete low prefixes; exact adaptive next-prime cap p<R(r+1)/(R-f), optional stronger lower-target gap, enumerate all smooth multipliers and frontier subsets, last vertex must h=1, roots 1 mod8. Full 56556 high states,199488 candidates,0 terminals/hits, all1672 rows closed. Therefore X20,e=4 mod8,e>=41 forces 3 in D5, eliminating high t and odd a. Prior other parity exclusions imply original H2 X=20 or24 => v2(a)=1, regardless of odd part. Earlier power-of-two cases X=21,33,39,45,51 remain. Primary X20 joint binary search 79 low rows/1059 high states, coarse e<=1638400 before exclusion; independently weakened binary case176/5128; no e cutoff used. X24 independent packing 265 vs2681 states exact maxima agree. Core executed sources [X24](Reports/root-frontier-20261203/verify_x24.py) blob 357a4dd3947355c6a846860c4395897261811880 and [X20](Reports/root-frontier-20261203/verify_x20_no_binary.py) blob c7feab20616c462180186e01a0bf1304b7f19a44 both exact local blob readback. Full local ZIP SHA256 43a40afffb4dc398deecd12d40809fa995aa7912ce2d7421e7fac479e511f3c8; all main programs executed, manifest and ZIP checked, final combined RUN.sh not asserted. 3-in-D5 X20 exploratory search timed out. No new Lean kernel acceptance or official submission. Original absolute bound open.


<!-- terminal-frontier-x21-20261203 -->
## 2026-12-03 — X21 terminal-frontier closure and absolute 3-supplier cap (M/C/O)

[Report](Reports/terminal-frontier-20261203/README.md), commit aa2bd649e1c408f09665fe49173909f463b1d264, readback blob f63521e25b62b65e4b643f2505053da6d1271983. Inherited X20/X24 not recounted. Exact E, e=4 mod8, fixed five tree313->157->79, H=Y-6. Prefix root product D, remaining h=r, used w=T, E0=X+1+T, Delta=626*2^r*D-5^E0>0, 5∤Delta. Add p=2^h5^w C-1 consuming C: Delta'=5^w Delta-626*2^(r-h)D/C; completion Delta=1. At r=1, last root h=1, retained root product K=D/C, exact equation 5^w Delta=626K+1 determines w or excludes; no w-range search. Next label p<(r+1)*626*2^r*D/Delta, enumerate every bounded child subset and smooth coefficient; terminal order v2(ord_p(5))=3 and gcd(oddpart,105)=1 from parent e restrictions. Candidate primality filters reject composites only. X21 high t: primary B16384 781 rows,84386 states,346252 candidates all closed; independent full B8192,849 rows,375718 states,1597184 candidates all closed. Stronger without any D2 constraints: original H2 e restrictions, X21,e=4 mod8, 3,7 absent D5 impossible. B8192 53 trees,278150 low states,4425 rows; two disjoint completed high blocks,762742 states,3155147 candidates,123746 terminal checks,zero hits. Independent larger test aborted after4306 rows,not full independent verification of this stronger statement. Executed core [low_no7.py](Reports/terminal-frontier-20261203/low_no7.py) and [high_chunk.py](Reports/terminal-frontier-20261203/high_chunk.py) exact local blobs 611289336187cbf360aeb8a303ab76755a03d114 and70ea5e9eee043df9ddf3e454443d09b4f602a57b. If 3 in D2, then7 in D5; remove3 and its full ancestor path. Remaining forest 3,7,79,157,313-free has path/leaf envelope C2=1638400000000000000000/1330887975854070256623. Required ratio and a>=48 force 3 not a direct source and parent beta<64, hence beta∈{11,23,29,47,59} (unique supply eliminates9|beta+1 or7|beta+1). Odd a and high t excluded; all original H2 X21 imply v2(a)=1 by inherited parity results. Local full ZIP SHA256 22e8bc7b1958817514911d6fbc46dd5da537a15a77d7dce2798527d0df27d4cc. 1226 order tests,2000 synthetic recurrence controls, primary replay and manifest/ZIP verified; combined driver not rerun end-to-end. X33 and X51 low enumeration 9820/501665 rows not closed; X39,45 not newly tested. No new Lean acceptance or official submission. Original uniform a upper bound remains O.


<!-- terminal-polynomial-valuation-peeling-20261203 -->
## 2026-12-03 — Exact multi-vertex terminal completion by valuation peeling (M/C/O)

[Full proof](Reports/terminal-polynomial-20261203/README.md), commit a6e988a5d94cbc76c505d5fac0dded05fc8a1008, exact local/readback blob ce7906656286836baa1fd16622eab82fc0ef5824. [Executed solver](Reports/terminal-polynomial-20261203/terminal_polynomial.py), commit 1fcfcb27f08d88021436fb84e61b3274063ecf34, exact local/readback blob 7298ec5766ffd248054401b38d378a01aa4f3ab6. Start ledger 326ff107113e5a244bc0f40f9b19a94b27f54396; previous terminal-frontier archive manifest checked. Original H2 unchanged; X20/21/24 closures inherited. M: fixed old frontier product D, remaining h=r, E=X+1+T, Delta=626*2^r D-5^E. Exactly two new vertices h=r-1,1, old root groups A,B,K with D=ABK; U=5^u,V=5^v,L=626*K*2^(r-1)*A,M=1252*K*B. Separate roots: (Delta U-M)(Delta V-L)=LM-Delta(626K-1), min(u,v)<=v5(626K-1); one linear solve determines the other variable. Chain: V(Delta U-M)=626K+1, v<=v5(626K+1). General fixed terminal topology k<=r: R(U) is integer multiaffine by unique supply and disjoint trees; f=q0 R(U)-5^E prod U-1 with q0>1. Assign any subset, set unresolved U=0: constant c=q0 R0-1 cannot vanish. Smallest unresolved w<=v5(c), enumerate that index and exponent, recurse; last variable linear. All topology/h choices finite, exact all-size completion independent of arbitrary prime or w cutoff. If W is assigned total, |c|<=(q0*2^(r+k)*D+1)*5^W, hence total remaining w<=(2^k-1)floor(log5(q0*2^(r+k)*D+1))<=(2^r-1)floor(log5(q0*2^(2r)*D+1)); explicit e and new label bound, not claimed sharper than all previous fixed-X bounds. M: remove fixed base five tree e=bv, b=1,2,4; s nonbase roots, m=min root w. Since (5^b+1)prod roots=5^e+1 and e>=m, 5^m divides (5^b+1)(-1)^s-1. Odd s => m=0, even s => m<=b. In e=4 mod8 and 3-free D5, h=1,w even; small-charge root cannot be leaf (1,49 nonprime; 1249 has 2-part of order of5=16 instead of8). Therefore an internal nonbase root has w<=4 and p+1<=1250*child-product. e=2 mod4 similarly leaf candidates1,9,49 fail. C:720 generic topology regression tests,13838 grid evaluations,554 partial congruence/size controls,10000 specialized/general two-vertex comparisons,6 positive actual five-source suffixes,300 root constant checks. Reproduced low enumerator B16384 for X33,39,45,51 with total rows 9820,27487,14349,501665; exact two-vertex solver exhausts 131 rows r<=2 (119334 topologies,76813 mod8 rejections); six selected r=3 rows exhaust 237732 topologies/1111527 recursion states. Inherited exact high enumerator independently closes all r<=5 rows 403,411,3,28 respectively, 6619 high states/17780 candidates, no hits or aborts. The 131 and six selected rows overlap the 845 exclusions; no double counting. Thus actual high-dyadic solution with one of these four X must have r>=6 at B=16384. All four X classes still open, no absolute cap on X,t,a. Complete local ZIP SHA256 99091b73e53ec370464b99865f1aeb9db7d91d6e704c038f4352090aef6a3004; main programs executed, SHA256 and ZIP checked; combined replay driver not run end-to-end. Full low JSONs regenerable by original generator; archive contains selected low rows and full-row hashes rather than 68MB raw list. No new Lean verification, no official submission/assignment changes. Next: use small-charge true-root condition and exact child products to constrain unrestricted remaining h and binary source magnitude, not merely raise the r cutoff.


<!-- direct-child-product-cap-20261203 -->
## 2026-12-03 — Direct-child product upper bounds and all-size M5<=50000 exclusion (M/C/O)

[Proof](Reports/child-product-20261203/README.md), commit 0583a4c1d4ea5be8128a79c645714217127738e5, readback blob 5957bd9a7e5017280b0035dca81ad25c8acec178. Start ledger 5651a5afdb97c81ef4be3dfed67fab90910c95df, prior terminal-polynomial manifest verified; older global mixed leaf-root gcd and first-layer minimum-w results acknowledged. For even e=b*v,b=2,4, M5=product of all immediate ordinary child labels of nonbase five-source roots (not all descendants), M2 analogous for binary roots. M: q^j|v,N=bq^j,Q=(5^N+1)/(5^(N/q)+1), all roots exact order2N and h=1. Leaf root p=2*5^w-1 has even w and divides2^N-1, so internal root product I>(25/26)*5^(2N/3)/2^N>(7/5)^N. Every prime-power layer has internal root. Select min-w root per first q layer (w<=b, leaf1,49,1249 excluded) and arbitrary internal root per higher layer. k=Omega(v), selected child product M*|M5, >=3^k; first-layer J_q gives bq<=5^b J_q-1. Hence e<=b floor(5^b M5/b)^floor(log_3 M5). Refine e<=b floor((5^b floor(M*/P_(k-1))-1)/b)^k, P_l=prod_(i=1..l)(2i+1). Any d>1|v, gcd(5,d)=1, root count s, child product J, W=root w sum, delta=b phi(d)-W: exact normalization (9/20)*2^s J<5^delta<(10/9)*2^s J, 5^delta>J, delta unique given s,J. Exact root order 2bd implies d|5^delta-J by Euler; d<=5^delta-J, top d=v gives e<=b(5^delta-J). Joint binary root h<=2, nonleaf count bounded by log3 M2, mixed leaves<=X, pure leaf at most3 => 2^a+1<=4*20^e*M2^3, if even a <=10^e*M2^2. No universal child-product cap. M/C: even e original H2 M5<=50000 impossible, no restriction on a,X,3 membership,root w/depth/descendants. Complete forward and reverse first-layer min-w internal root enumeration: b2 minJ367 (8 rows), b4 minJ229 (22 rows); both minima squared>50000 so v=q^m. After one candidate root p0, another needed by e>=41, minimum w<=Z0=max(v5((5^b+1)p0±1)). All30 exact rows satisfy ord_q(5)>Z0, Z0<=b, floor(50000/J0)<minJ, 2*5^Z0*floor(50000/J0)-1<2bq^2+1. Next minimum root cannot be leaf, first layer or higher layer. Full structural exclusion M5>50000. C: primary counts b2 10293/15433/4218/105/8, b4 12389/15454/3999/82/22, reverse sieve through62500001 identical every row,300 normalization/80 prime-power/5 exact packet/80 abstract controls, all30 final inequalities passed. [audit.py](Reports/child-product-20261203/audit.py) blob8ff2135fac784350eeeb1337334f677ec3629bc7, [verify.py](Reports/child-product-20261203/verify.py) blob0a29fe00d0b54fe1b787232f0b1d3a9babc1a5ea, [close_small_product.py](Reports/child-product-20261203/close_small_product.py) bloba948cbfd6fe13a7a5bbef13498e1f3ce0a154c2a, all exact local/readback. ALL_CHILD_PRODUCT_CERTIFICATES_REPRODUCED, SHA256/ZIP integrity passed. Local archive SHA256 1036e65f54fda0e4e4d26495843d8834595b81b8d956bef6528b044403246627. Full archive not uploaded. No Lean acceptance/official submission or assignment changes. O: absolute M2/M5 bounds, odd e, unrestricted X,t,a; X33/39/45/51 still open. Next use divisor constraint (5^delta-J) inside exact root search, not only larger cutoffs.


<!-- root-pairing-linear-cap-20261203 -->
## 2026-12-03 — Paired minimum-charge cyclotomic roots; linear cap and e<M5 (M/C/O)

[Proof](Reports/root-pairing-20261203/README.md), commit af5299dc8994304dd53a61d4b28bb226e6317d0e, readback blob e9e133ea455939473334493c0aa1e0e0caf06299. Start ledger 5eb1f4dfdae692e061eb6fa1f2af305e1c09a8e5; previous child-product manifest eight checks, not full replay. Same E, even e=b*v,b=2,4,e>=41,gcd(v,105)=1, M5 product immediate ordinary children of all nonbase five-source roots. M: all C_d,d>1 have exact root order2bd,h=1,p=2*5^w*J-1,bd|5^w J-1. k=b*d/rad(d),eps=mu(rad(d)), C_d=1+eps*5^k mod5^(2k). Minimum w=m<=k and some minimum root is internal (sole minimum leaf coefficient -2 conflicts with0 or eps; multiple minimum leaves identical). Select largest J_d at minimum. Either A:J_d>=bd+1 (m0 or >=2 minima by order congruence/distinctness); or B: unique min w=k,5^k J_d=1 mod bd,-2J_d=eps mod5. For squarefree d, bd<=5^b J_d-1. C=5^b/b. For q^j*f with f squarefree coprime q, J>q/C (case B Fermat k=bq^(j-1) reduces to b mod q). Adjacent layers or distinct same-core packets q^j*f,q^j*g have max J>=bq^j+1 (A directly; B congruence mod bq^j via binomial lift and distinct coprime children). Disjoint pairing higher layers j>=2 gives product>=q^(m-1) for m>=3; m=2 use pair with another squarefree factor if omega(v)>=2, else pair1,2. Radical packet and disjoint higher groups yield **e<5^b M5** for all even-e branch, replacing quasi-polynomial cap. All squarefree subsets and paired repeated-prime layers give for r=omega(v)>=2, M5>v^[2^(r-1)]/C^[2^r-1], e<b*C^[2-2^(1-r)]*M5^[2^(1-r)]. Pure prime-power layers give prod J>b^floor(m/2)*q^[floor(m^2/4)+ceil(m/2)]/C^ceil(m/2), hence M5>q^floor(m^2/4), m<2sqrt(log_q(M5)+1). M/C stronger **e<M5**: r>=2 two unused singleton packets J>25 by 48 complete small-J pairs/independent reverse, absorb factor5^b. v=q^m,m>=2 and e>=M5 forces top unique min w=k, other min z>k. 5^z|C_v+p0, exact coeff gives 5^(z-k)<=2J0-1 since 5^k>k^2>=2e. Order gives 5^(z-k)J1=J0 mod e; another packet J>=3 implies J0 J1<=e/3, both residues <e, equality impossible by 5-unit. v=q: c=5^b,Q0=c+1,cJ0=1+bq*l,1<=l<c,p0=1+2bq*l, unique w=b, J0=3 mod5. Remaining min z>b,5^z|A=Q0*p0+1. K=A/5^z, lJ1<c, K<2Q0*c and K=(Q0+1)J1 mod q, RHS same bound. q>=2Q0*c forces equality and Q0+1|l impossible. Absolute q<1300/782500 in residual, finite exact forward and independent reverse enumeration, zero first roots b2,3 b4: J0,p0,q,l,Z,J1cap=(44353,55441249,577513,12,5,52),(62833,78541249,409069,24,5,26),(340753,425941249,554611,96,5,6). All84 second congruences 5^5 J1=1 mod bq fail. No prior M5>50000 or three large forbidden primes used. Thus e<M5 all stated even-e E, entire original even-e H2 branch. Prior binary bound yields a<2+(M5-1)log2(20)+3log2(M2), even a<(M5-1)log2(10)+2log2(M2). C: forward87/52167 congruent J,34/9239 prime labels; independent203/62656 prime q, identical3 survivors,84 second checks;320 coefficients,1008 lifts,924 power controls,2000 matching,48 small-J,5 exact small packet examples (not H2 solutions). [prime_residual.py](Reports/root-pairing-20261203/prime_residual.py) exact blob bd7f7c007083763318bc474559d14f723f11a12d, [verify_residual.py](Reports/root-pairing-20261203/verify_residual.py) de716e6c35805c113e10c2960e8256d9fbde24b9. ALL_ROOT_PAIRING_CERTIFICATES_REPRODUCED, SHA256 and ZIP integrity passed. Local ZIP SHA256 cdef395d3521e4be94be49c97251fc476aaaed197a48d99db5543a98edf248a4; full archive not uploaded. No Lean kernel/axiom audit, no official submission or assignment changes. O: universal M2/M5 bound, odd e, absolute X,a,e, residual X33/39/45/51 not newly closed. Next exploit e<M5 to seek contrary cap or bound on direct-child products, not merely raise finite cutoff.


<!-- odd-root-gap-20261203 -->
## 2026-12-03 — Odd-e root-gap bounds, prime-power large-child theorem and exact divisor filter (M/C/O)

[Full proof](Reports/odd-root-gap-20261203/README.md), commit 3311c749ba03c0c13bbf7acf8b290391c791e21d, exact local/readback blob 67f00098ced4b4b65fe3d908aea7f6403fd82a8c. [Standalone executed reproduction](Reports/odd-root-gap-20261203/reproduce.py), commit 3877d4498620a003614cff9875337b0766ef2747, exact local/readback blob 4c1e78505e69244e5999f5392cda23faba0936bb; [output](Reports/odd-root-gap-20261203/reproduce.json), commit 3f8fce0e49990cde93dda6c7f8e44d9a8da88c96, blob 6f1f8cdbf0f93d1146af672ae3d2448308a032bf. Start ledger 301959f27f1a42bd89afaf8e23181c44d5c25770. Prior root_pairing archive eight SHA entries checked, full earlier replay not recounted. Exact E,e odd>1,gcd(e,15)=1; original H2 further gcd(e,105)=1,e>=41. Base3 in D5, all other ordinary p=1 mod3; nonbase C_d=Phi_(2d)(5), d>1|e, exact ord_p(5)=2d. Root p+1=2^h5^wJ, d|2^(h-1)5^wJ-1, M_d=product direct child J, M5=prod M_d. Quadratic reciprocity: w>0 => h=1,w even; w=0 => h odd, high pure h>=3 implies p=2 or3 mod5. Core k=d/rad(d) odd, C_d=1+mu(rad d)*5^k mod5^(2k). If all roots mixed then min w<k and at least two equal minima, giving some J>=d+1 by order congruence. Pure h1 also gives J>=d+1. Thus GOOD (some J>=d+1), or BAD (all J<=d) with even number l>=2 of high pure roots, distinct odd h_i. Squarefree d always has pure root. For BAD sort h_1<...<h_l: d|(2^(h_j-h_i)J_j-J_i), nonzero and >-d, hence d+J_i<=2^(h_j-h_i)J_j. Gives (d+1)^(l-1)<=2^(h_l-h_1)*prod_(i>=2)J_i. Set g_d=min adjacent gap, E_d=sum(h_i-1), both zero GOOD; G=sum g_d,E_B=sum E_d,M_B=product M_d BAD,tau=tau(e). ALL odd e: e^tau<M5^2*2^(2G), e^tau*M_B<M5^2*2^E_B, top-only e<2^g_e*M5. If <=1 high pure per packet all GOOD, e<M5^(2/tau). E_B<=Y-tau-1. Removing true roots from D5 gives remaining forest root product M5 and w sum W_in; exact telescoping with nonbase root h sum H_R,count s_R gives e^(tau/2)<2^(Y-2-(H_R+s_R)/2)*5^W_in<5^(X+W_in)/2^(tau+1). All are conditional bounds on unbounded quantities, not an absolute H2 cap. M: prime-power d=q^j,t=v2(q-1), exact v2(C_d-1)=t+1. If mixed root product P_m=1 mod2^(t+2) (automatic all root w0; or mixed leaves and t<=2 or v2(ord_q5)>=t-1), either GOOD or BAD has min high h<=t+1; d=1 mod2^(h-1), order implies J>=(3d+1)/4. Thus d<4J/3 with no bound on root h,w/descendants. If condition or GOOD holds for all maximal prime powers, e<(4/3)^omega(e)*M5 and original H2 e^8<M5^9; if all layers, prod_(q^m||e)q^(m^2)<M5^2. For e=q^m,m>=2 top+first satisfying criterion imply e<M5. Unproved general mixed-product condition; BAD with min h>t+1 requires v2(P_m-1)=t+1. M: general odd-e packet s roots,total root h=H,w=W,J=M_d,delta=phi(d)-W. Mobius normalization rho in[19/24,24/19], s<d, P0=prod p/(p+1)>1/2. (19/48)2^H J<5^delta<(24/19)2^H J uniquely determines delta; d divides strictly positive 5^delta-2^(H-s)J by order and Euler, W recovered for each d candidate. C: 7759 prime/order,1081 mixed,6479 high,525 local residue eligible; independent sieve/order divisor enumeration.133 normalized cyclotomic and98 prime-power valuation,4 complete small factorizations d7,11,13,19 (none meets all local forest conditions; no actual H2 samples),126775 synthetic gap/1043 sequence comparisons,530 prime-power child/1184 mixed-leaf checks independently match. Primary-only deterministic 80000 synthetic tuples,4392 coefficient matches including36 BAD;319 divisor controls. Initial invalid synthetic even-J test corrected to odd-J hypothesis. No actual small BAD pair found. All three programs replayed byte-identically, ALL_ODD_ROOT_GAP_CERTIFICATES_REPRODUCED, SHA256/ZIP verified. Full local archive SHA256 5d99f5901c3ea945e1c3c0c69fe8dae1e24a1d5719be74aa67aff11f4f79d3b4. Full proof and standalone reproduction/output uploaded, full ZIP not uploaded. No new Lean/kernel/axiom audit or official submission, X33/39/45/51 not newly closed. O: absolute M2,M5,X,a,e and uniform pure-root gaps/mixed-product congruence, no complete H2. Next exploit necessary mixed-product congruence failures in BAD prime-power packets using two-source constraints.


<!-- two-place-padic-root-cap-20261203 -->
## 2026-12-03 — Effective two-place root cap for odd-e prime-power multiplicities (M/C/O)

[Proof](Reports/padic-root-cap-20261203/README.md), commit 5c824f1c6243a4f5057ebaacac4342ff3d75c607, readback blob 3d80694069c177a0953ae0af9cf8ed20ccf243ef. Start ledger 26c1e07465d0f1c21c35c8a202a273b8f793b8f9; prior odd_root_gap eight manifest checks. Yu rational specialization (Gherga--Siksek ANT2025 Theorem5.4, DOI 10.2140/ant.2025.19.667; Yu2007 DOI 10.1515/FORUM.2007.009) and real Matveev (DOI 10.1016/j.jnt.2020.05.005 Theorem2.1), mathematical external inputs. K>=1, l=bitlength,L=2+l(K),C=10^13 qL,D=10^14 L(1+T+l(q)),R=4C l(2CD). E, binary/five nonbase prime-power packet q^m, N=b*q^m,N0=N/q, outer dyadic valuation <=T; Q=(B0^N+1)/(B0^N0+1), ordinary roots exact order2N, Q=5^c prod p. Binary h<=2, mixed five h=1, pure five w=0, so (p-1)/2=A beta^z-1, beta=2,5,A<=2J_p, q^m divides it. Yu r<=2 safe factor1565515579392<10^13 implies m<=C ln(max(3,z)) when packet child product J<=K. At m>=3C all p+1>=2^exp(m/C). Root-only normalization Lambda=2^H5^(W+c)J/B0^(N-N0)-1=rho F_r-1 nonzero (five has factor2; binary equality would force impossible pure Mersenne leaves with order2N). s<N,F_r<2,H,W+c<4N; rho error <=2^-N0. Thus |Lambda|<=2(N+1)2^-exp(m/C). Matveev r<=3 constant496011600000<10^12 gives ln|Lambda|> -10^12 L(1+ln(4N)); combine exp(m/C)<Dm, impossible m>=R by exp(x)/x monotone. Hence v_q(e)<R(q,M5,v2(e)), odd e T=0, independent of root gaps and mixed-product congruence; bounded M5 and finite allowed q alphabet give explicit e<=prod q^(R(q,K,0)-1), fixed q multiplicities bounded independently of other prime factors. In bounded-M5 divergent odd e, largest q must diverge. Same method for binary base Fermat N=2^t,q=2,m=t,b=1,D0=N yields t<R(2,M2,0), and for odd q|a, v_q(a)<R(q,M2,R(2,M2,0)), valid but weaker than old elementary results. On final comparison: old packet-child-cap-20261202 already records stronger a cap from M2 alone; binary t elementary 2^b+1=2 mod5 forces w0 root, h1 and b+1<=M2, so no new best binary cap and no extra q cap needed for that prior theorem. Prior even-e e<M5 also stronger, not recounted. Main new advance only odd-e multiplicities independent of prior hypotheses. C: [audit.py](Reports/padic-root-cap-20261203/audit.py) exact blob d2d2ac182aee93f4931ff76fb83be16ca8d171d0, [verify.py](Reports/padic-root-cap-20261203/verify.py) exact blob 1534a10935d49e7f0743202ce672e7faa0937aa2; 33 accepted/5 rejected small packets,49 root controls,2242 small-z,2048 endpoint,5 parameter examples; independent 6793 binary and6403 five even orders,33940 prime-power divisibilities,33 packets,5 examples. ALL_TWO_PLACE_ROOT_CAP_CERTIFICATES_REPRODUCED, SHA256/ZIP verified, corrected local ZIP SHA256 37d21d7c0372706639c92da2cfe5df6088817c5d40df3d82b72ff8f58a2e093c; full archive not uploaded. No new Lean/kernel/axiom audit or official submission. O: absolute M5 and largest q, absolute M2,X,a,e, full H2. X33/39/45/51 not newly closed. Next seek a magnitude cap for large odd prime q or a genuine direct-child bound, not fixed-prime multiplicity alone.


<!-- leaf-order-peeling-20261203 -->
## 2026-12-03 — Odd-e leaf-order peeling: improved effective multiplicity bounds and sparse prime alphabet (M/C/O)

[Full proof](Reports/leaf-order-cap-20261203/README.md), commit 806e3c99aef1e6037c347d66d87cc80ff3c3acbb, exact local/readback blob 4ba28d2206af6b1011b6ec26cd4630f282242337. Start ledger 701c5f4f81fdd6d64606b1e0394229e7a2f76fc6, previous two-place report retrieved, six local manifest entries checked. Exact E, odd e>1,gcd(e,15)=1. M5 product of immediate ordinary child labels of nonbase five-source roots. For M5<=K, every such child is 1 mod6 and distinct, so nonleaf root count across all packets <=r=max{r:prod_(i=1)^r(6i+1)<=K}; c=r+1,L=3+bitlength(K). Prime-power packet d=q^m|e, Q=(5^d+1)/(5^(d/q)+1), all roots exact order2d by unique supply, s<d,H,W<4d, 2^H5^W J=Q F_r with F_r<2. For m1 normalize rho=6Q/5^d, D=d; for m>=2 rho=Q/5^(d-d/q), D=d/q. Crucial first-layer factor6 retained. V=rho F_r, increasing root prefix f_j, S_j=L+sum bitlength(p_i). Lambda_j=V/f_j-1 nonzero by positive 2-valuation for j<s, and rho-1 for j=s. Matveev rational 3-log bound ln|Lambda_j|>-10^12 S_j(1+ln(4d)), base gamma J/f_j (gamma6 or1), bases2,5. Exact tail |Lambda_j|<=3((s-j)/(p_next+1)+5^-D). Thus min(D,bitlength(p_next))<A S_j and at exhausted prefix D<A S_s, A=2^43(1+bitlength(d)); A+1<=U=2^44(1+bitlength(d)). As <=r nonleaf roots, with P_K(d)=L U^c, either D<P_K(d) or a true leaf occurs within first r+1 roots with bitlength<P_K(d). Pure leaf p=2^h-1 yields ord_d2|h-1; mixed leaf p=2*5^w-1 (h=1 by reciprocity) yields ord_d5|w. Therefore q^max(0,m-u_q)<P_K(q^m), u_q=max(v_q(2^(q-1)-1),v_q(5^(q-1)-1)), by exact LTE order lifting. Explicit m<u_q+S, g=bitlength(q)-1, B_q=L[2^44(1+bitlength(q))(u_q+1)]^c, S=max(16,ceil(4c^2/g^2),ceil(2 bitlength(B_q)/g)). Proof x=m-u_q>0 would give q^x<B_q x^c, contradicted at x>=S by log2 x<=sqrt x. No Yu, no root gap, mixed-product or leaf count cap; q43,K=50000 m<99 vs prior R=3343680000000000000. At m1 universal min(ord_q2,ord_q5)<P_K(q), including no-leaf case q<P_K(q); if 4|ord_q2 pure leaf impossible by h=3 mod4, so ord_q5<P_K(q). For fixed theta>0, both orders >=q^theta implies q<2^E, E=max(16,ceil(16c^2/theta^2),ceil(4 bitlength(L*2^(45c))/theta)); conditional not all primes. All possible q<=Q0 with M5<=K divide prod_(i<=P_K(Q0))(2^i-1)(5^i-1), hence count<2P_K(Q0)(P_K(Q0)+1)=O_K((log Q0)^(2c)); sparseness is NOT finite cardinality. In one solution at most r first layers have J>1, others satisfy local K=1 restriction. Matveev theorem checked publisher HTML DOI 10.1007/s11139-025-01306-0 Thm1 and 10.1016/j.jnt.2020.05.005 Thm2.1; external mathematical input. C: [audit.py](Reports/leaf-order-cap-20261203/audit.py) exact blob a963b52b27bcbe4d50e3a0846ac26aabff936344, [verify.py](Reports/leaf-order-cap-20261203/verify.py) exact blob c2e92e8892f1b90df0eac7113e42a8d6383ce286, both read back. 3600 order lifts,2400 strict endpoint controls,4096 constants,8 root-count controls,6 complete small packets/15 roots/21 prefixes (none actual H2 samples, all no leaves),119 small-order product divisibilities. Independent72 direct orbits,9 parameter examples,6 packets/21 prefixes,15 high-order endpoints,3 Mersenne parity controls. ALL_LEAF_ORDER_CAP_CERTIFICATES_REPRODUCED, SHA256 and ZIP verified. Reproduce python audit.py > audit.json; python verify.py > independent.json. Local full ZIP SHA256 6bdc091b92db626c674f5d46f58f149a82dbd7215146c11347e459e35e333d57; full archive not uploaded. No Lean/lake, kernel acceptance or official submission, prior even-e and binary caps not recounted, X33/39/45/51 not closed here. O: absolute M5,M2,X,a,e and arbitrary low-order prime alphabet. Next attack low-order q using exact source products and disjoint leaf-root constraints; do not infer finiteness from sparseness.


<!-- mixed-leaf-bound-20261203 -->
## 2026-12-03 — Mixed-root square-root bound, exact odd cyclotomic valuation and forced-internal packet budget (M/C/O)

[Full proof](Reports/mixed-leaf-bound-20261203/README.md), commit 974bb158808d98532559885b358222cf00340890, exact local/readback blob 5209a7d6d6f8599c851ce842560344f89f2fa76f. Start ledger 9d55578d85f8d912ed111cecf00b07007e9bafcc. Prior leaf-order ZIP manifest verified, RUN.sh replayed successfully; no previous counts recounted. Same exact E, odd e>1,gcd(e,15)=1 (H2), q|e implies q=1 mod3 since C_q=q mod3 and all nonbase ordinary primes=1 mod3. M5=product immediate ordinary children J of all nonbase true five roots, X transfer. M1: any p=2J*5^w-1>1,w>=1,p|5^d+1 gives w^2<d log_5(2J): d=kw+r, p|5^r+(2J)^k, so (2J)^k>5^w. In particular mixed leaves w^2<d log_5 2<d/2. M2: every odd d>1, exact v2(C_d-1)=1+v2(phi(d)), proof convergent 2-adic log F(x)=log((1+exp(4x))/2)=2x+even higher terms, degree-n coefficient valuation>=n-floor(log2 n), Mobius moments sum mu(d/f) f^j=(d/rad(d))^j prod(q^j-1). Linear term exact t+1, even terms >=t+2; C_d=1 mod4. M3: leaf-only C_d must contain both pure and mixed leaves. Pure h=3 mod4, d|2^(h-1)-1 implies h>=t+2, even pure count and pure product=1 mod2^(t+2); all pure contradicts exact valuation. All mixed w even distinct, v5(C_d-1)=min w even contradicts k=d/rad(d) odd. L_d=lcm(2,ord_d5), t=v2(phi(d)); necessary for leaf-only: v2(ord_d2)<=1, t>=2+max(1,v2(ord_d5)), 2 L_d^2<d (stronger 5^(L_d^2)<2^d). Failure of any condition forces internal true root, arbitrary d. M4: r_*(K) maximum number of distinct primes1 mod6 whose product<=K, tighter than previous r(K); all nonleaf roots <=r_* when M5<=K. For q^m||e, u=v_q(5^(q-1)-1), L=lcm(2,ord_q5), a_q=min{a>=1:q^a>2L^2}; potential leaf-only q^j requires a_q<=j<=2u-a_q by order lifting. If first two conditions fail at q, N_q(m)=0, else N_q(m)=max(0,min(m,2u-a_q)-a_q+1). Thus sum(m-N_q(m))<=r_*, in particular sum max(0,m-2u+1)<=r_* and m<=r_*+2u-1. If u=1, every j>=2 forces internal; q43 t1 all layers, K50000 r_*=3 gives v43(e)<=3 (previous <99). Exact census 8987 primes q=1 mod3,11<=q<=200000:5243 after first condition,172 second,0 third; all 8987 u=1. Hence sum of multiplicities for these q<=r_* even with other q present; if all q in range e<=200000^r_*. Not extrapolated to arbitrary prime q. M5/M6: W_leaf(d)<=alpha d/L_d, alpha=log_5 2, by distinct multiple exponents <=sqrt(alpha d). d/phi(d)<=L_d/2 (order even>=4, q_i>=2i+5, d/phi<=(omega(d)+3)/3, for omega>=4 use L_d>6omega/5). Thus W_leaf<e/4. W_internal<=sqrt(e A), A=r_*(r_* log_5 2+log_5 K), by Cauchy and disjoint J; W_below<=(K+1)/4 since all descendants below true roots <=K. **e-X<e/4+sqrt(e A)+(K+1)/4, e<2X+2A+(K+1)/2** via Young. Integer cap e<=2X+2r_*(r_*+bitlength K)+ceil((K+1)/2). Effective asymptotic: d/phi(d)<6 sqrt(bitlength d), W_leaf(d)<=12 phi(d)/sqrt(bitlength d); splitting d<=e^1/4 yields e-X<=24e/sqrt(log_2 e)+(1+sqrt A)sqrt e+(K+1)/4. Therefore bounded M5 and unbounded odd e imply X/e->1; not contradiction. Conditional linear-in-X cap replaces earlier general exponential-in-X cap when M5 bounded. C: local audit.py blob15491491f1322a43af3a186838e62ab9eca398c5, verify.py blob36ae75f1f290ea7f7982b89ff5e0527b0ddea037. Primary1000 exact cyclotomic d,323 prime-power,80 rational log coefficients,492000 mixed divisibility tests/1229 hits (allow composites for general arithmetic lemma),8987 census,630 interval,99999 ratio,53333 leaf-charge controls. Independent1000 small+1000 large modular cyclotomic,24 direct series coefficients,independent order-by-divisor census and modular pow agree on all492000 divisibility tests and1229 hits,499 phi/265 leaf-charge checks. Initial derivative code float empty-sum bug corrected before successful rerun. ALL_MIXED_LEAF_BOUND_CERTIFICATES_REPRODUCED, SHA256/ZIP verified. Full local archive erdos1052_mixed_leaf_bound_20261203.zip SHA256 2ddd82c97320b2942fc531e2d33f3493dfcc35af1df1e1470d70125289ba44d5; full archive and raw code not uploaded to repo in this step, exact proof README uploaded. No Lean/lake, kernel or axiom audit, official submission or assignment changes. O: absolute M5,M2,X,a,e and unrestricted low-order q, X33/39/45/51 not newly closed. Next exploit the necessary both-leaf-type condition and quadratic w bound to eliminate arbitrarily large q or control M5 itself; do not equate conditional bounds with H2 proof.


<!-- root-charge-budget-20261203 -->
## 2026-12-03 — Weighted root-charge bound, all-divisor budgets, and stronger odd-e transfer cap (M/C/O)

[Proof](Reports/root-charge-budget-20261203/README.md), commit 225a3c6c70834ca36b29a89501e4c9020c19ceaa, readback blob cb50063c8c4183b7a04728d1c23c9bbed0b581b2. Start ledger 7c6cc89f310e9c2bc3c2b425efc900d3fdd230c6; previous mixed-leaf report 5209a7d6d6f8599c851ce842560344f89f2fa76f retrieved and six manifest entries checked. Same exact E, e>1 odd,gcd(e,15)=1; M5=all immediate ordinary child products of nonbase five-source true roots, W_R=sum w of those roots, W=e-X, K>=M5,r=r_*(K). M: for d=q^j, t=v2(q-1), C_d=(5^d+1)/(5^(d/q)+1), v2(C_d-1)=t+1. Mixed root gives M_d5^W_d>=d+1 by h1 and order; all pure h odd, h1 gives J>=d+1, else even root count and at least one h<=t+1 yields J>3d/4. If pure M_d<=d then exactly one internal root (another factor>=7 impossible), others pure leaves h'>=t+2; valuation forces h=t+1,t even, unique J=d-(d-1)/2^t. Odd j implies J even, impossible. Even-j exception requires t>=6,t=2 mod4,d=1 mod5,v2(ord_q2)<=1, and (j-1)k=1 mod4 for q=1+2^t k via mod2^(t+3) coefficient. Thus R=M5*5^W_R>prod_(q^m||e) (3/4)^floor(m/2) q^[m(m+1)/2], **e<R**, prod q^(m*m)<R^2. e<=K*5^W0-1 for W_R<=W0, pure roots W_R=0 imply e<M5 (no previous mixed congruence condition). W_R<=(1-eps)log_5 e implies e<K^(1/eps), not a consequence of X/e->1. All-divisor allocation: every leaf-only packet has mixed leaf, distinct positive even w_d with 5^w_d>=d+1; <=r internal packets. n=max(0,tau(e)-1-r) gives W_R>=n(n+1), 5^W_R>=e^(tau/2-r), tau<=2r+2W_R/log_5 e. If some q^m||e has4|ord_q2 then all d multiple q forced internal, m*tau/(m+1)<=r, tau<=2r. Removing all true roots leaves B with root product M5, exact **2^H_B 5^W_B=M5 F(B)<3K/2**, logarithmic below-root charge vs prior(K+1)/4. W_int<=sqrt(e A), A=r(r log_5 2+log_5 K). Global mixed leaf w even and w!=2 mod6 (otherwise7|2*5^w-1), distinct, w^2<e/2. N=floor sqrt((e-1)/2), sum S(N)=3floor(N/6)(floor(N/6)+1)+3floor((N+2)/6)^2+floor((N+2)/6)<=N^2/6+2N/3<e/12+sqrt(e)/2. Hence e-X<e/12+(sqrt A+1/2)sqrt e+B_K, B_K=max{b:2*5^b<=3K}. l5=ceil log_5 K,A0=ceil(r(r+2l5)/2),U=ceil sqrt A0; **5e<6[X+B_K+3A0+3U+1]**. K50000 e<1.2X+123.6 vs old2X+25115. Inherit W_leaf<=24e/sqrt(log2 e)+sqrt e; K=M5,L=ln K, K>6^r*r! (r>=1), r<=L and r<2L/ln L for L>=16. A<=1.5L^2 and A<3L^2/ln L, W_B<L+1. Split L<e^1/4 or >=e^1/4: **ln M5=o(sqrt(e ln e)) implies X/e->1**, including polynomial growth, not just bounded M5. Effective converse for eps in(0,1], e>=max(16^4,(4/eps)^4,(6/eps)^2,2^ceil((144/eps)^2)), W>=eps e implies ln M5>=(eps/12)sqrt(e ln e). No contradiction or unconditional cap. C:2640 exact small-child congruences,1320 odd parity contradictions,1272 coefficient comparisons,zero necessary even-layer residue patterns q<=5000,j<=8 (finite only),5888 layer/2000 product controls,100001 global leaf sums,313 local trees/1439 relaxed forest controls (313 independent singles),35539 integer cap comparisons,1000 abstract divisor allocations. Independent modular geometric sum and congruence inverse, alternate sum, primality and closures agree on shared counts. Counter-reuse serialization bug fixed and successful rerun. ALL_ROOT_CHARGE_BUDGET_CERTIFICATES_REPRODUCED, SHA256/ZIP verified. Local ZIP SHA256 15d4709fb59caccc55c1a9c36e5b5fd4b312a664d9ffb85d56823c893fab3ad1; local full proof c8da26eecdec24eba51adb688608d4e65f955277, audit.py1639da02792b16a5dadb11bc65a520904929780e, verify.py b9253295d0f704cc6264f67b5d558b389b13a95d. Remote report condensed, full bundle not uploaded. No Lean/kernel/axiom audit, official submission or assignment changes. O: absolute M2,M5,X,a,e, low-order prime alphabet, X33/39/45/51 not newly closed. Next bound W_R at logarithmic scale or exploit actual binary source; cannot infer W_R=O(log e) from X/e->1.


<!-- two-source-logarithmic-cap-20261203 -->
## 2026-12-03 — Even-e logarithmic direct-child cap, complete M5<=10^8 exclusion, and coupled two-source budgets (M/C/O)

[Full proof](Reports/two-source-cap-20261203/README.md), commit 79dffafc3334d5e9b452341b34db0d30483e0f8f, exact local/readback blob 84408d4a39fe9df8745a3e71776c4611709fe123. Starting ledger 67f410a7e45e03bc0d3826eec0a54a836c33d62c; previous root-charge-budget six manifest entries checked. Same E, ordinary unique supply, alpha=log2(5), Y=floor(alpha X), X<=e; M2 direct children of all binary roots, M5 direct children of nonbase five roots. r(K)=max count distinct ordinary primes excluding2,5 with product<=K. New wheel for any prime mixed leaf p=2*5^w-1: w even>=4,p>=1249. 15 exact prime filters (7,6,2),(17,16,10),(23,22,20),(73,72,64),(79,39,10),(89,44,40),(113,112,12),(127,42,18),(281,140,26),(463,462,118),(617,616,204),(881,440,192),(911,455,345),(937,936,32),(991,495,317) mean w not z mod o, 5^o=1 and 2*5^z=1 mod prime. P0=720720, count c0=144123,sum s0=51935048712,2s0-P0c0=-2231136. Exact all-prefix inequalities plus periodic summation prove C(N)<=5N/24+2,S(N)<=5N^2/48+2N, also C<=N/5+8,S<=N^2/10+7N for ALL N. Thus n distinct such leaves of total charge W have n<=2+sqrt(5W/12). Five mixed roots square-root lemma gives leaf 16w^2<7e (5^7>2^16), N=floor sqrt((7e-1)/16), s_L<=2+sqrt(e)/7,W_L<e/21+(4/3)sqrt(e).

M1: e=b*v,b2/4,v odd, all true five roots h1, base (H0,W0)=(4,0) or (6,1). Remove base and other true roots, B forest with root product M5, H_B+alpha W_B<log2(2K) for M5<=K. Exact Y=H0+s_L+s_I+H_B, e=X+W0+W_L+W_I+W_B; s_I<=r, W_I<=sqrt(e A), A=r(r log5 2+log5 K). Combined e<W0+(H0+1+s_L+r+log2(2K))/alpha+W_L+W_I gives (20/21)e<(sqrt(A)+3/2)sqrt(e)+B, B=W0+(H0+4+r+bitlength(K))/2. l5=ceil log5 K,A0=ceil[r(r+2l5)/2],U=ceil sqrt A0. Explicit e<441(2U+3)^2/1600+21B/10. Sharper integer E(K,b) via 40n-42B<=0 or positive and squared<441(2U+3)^2*n. K50000 E88/92, K10^6 E155/158, K10^8 E214/217, K10^12 E396/400, K10^20 E752/756, K10^50 E3367/3371. No bounds on X,a,descendants. M2: set K=M5,L=lnK; ith ordinary prime>=3i gives K>=3^r*r!, r<=L, L>r ln r for r>=1, r<2L/lnL if L>=16. A<=1.5L^2,A<3L^2/lnL when L>=16, B<=7+2L. For e>=65536, inequality forces L>=e^1/4 (else normalized RHS<=sqrt(1.5)/16+1.5/256+7/65536+2/4096), then L<(1/4)sqrt(e ln e) gives RHS/e<7/8+3/512+7/65536+1/32<20/21. Therefore **ln M5 >= (1/4)sqrt(e ln e)** for all even e>=65536, and **e=O((ln M5)^2/ln ln M5)**. M5<=e^C forces e<=max(65535,floor(256C^4)), a genuine conditional cap not absolute all H2. M/C3: K10^8 cap214/217, 16w²<7e leaves possible w4,6 only (labels1249,31249, exact ord5=624,1736); neither can source e<=217. No-leaf T gives e<sqrt(e A0)+B0/2 with B0=2W0+H0+2+r+ell(K), caps146/149. Under e>=41,gcd(v,105)=1, all residual v prime (<121), 13 e for b2 and8 b4. Exact full remaining root product Q=(5^e+1)/(5^b+1), minimum remaining w<=max(v5(R-1),v5(R+1)), actual roots p>=2e+1,e|5^w J-1, J<=remaining budget; sort(w,p), divide R and budget. Composite candidate labels allowed, proof covers every actual branch. All21 closed,54 states,118 w-cases,97301314 J-cases,33 divisor transitions,0 terminals. Independent direct CRT p=1+2e*k,k=-e^-1 mod5^w, no individual w cap in recursion, exact prime test of all small possible leaf labels, independent scan of integer Young caps: same21 rows,54 states,33 transitions,97301269 candidates,0 terminals. Hence **even-e original H2 M5>10^8**, strengthening earlier50000; no prior M5>50000 used. K10^6 and10^7 also independently run primary (12/14 rows,22/32 states). M4: even a true binary roots h1, n2 mixed leaves<=2+sqrt(5X/12), below-root H_B2<log2(2M2), gives **a<alpha X+2+sqrt(5X/12)+r(M2)+log2(2M2)**. Odd a h<=2, at most pure leaf3; mixed leaf w distinct by parity h1 even w,h2 odd w, yields a<alpha X+2+2sqrt(2X)+2r(M2)+log2(2M2). Substitute E(K,b) when even e for simultaneous bounds on a,e. Odd e forces even a and 3-free D2, improves a<alpha X+3+sqrt(5X/12)+(3/2)log2 M2. With prior ln M5=o(sqrt(e ln e))=>X/e->1, any e->infinity sequence with that M5 growth and ln M2=o(e) must eventually odd e and **a/e->log2 5**. Positive deviation a>=(alpha+eps)e for sufficiently large explicit e forces log2 M2>eps e/3; negative deviation a<=(alpha-eps)e forces ln M5>=(eps/72)sqrt(e ln e) by earlier effective converse. No contradiction from ratio limit. Wheel additionally improves odd-e fixed-K transfer cap e-X<e/21+(sqrt(A)+4/3)sqrt e+log5(3K/2).

C: 15 exact filters,720721 prefix controls,144123 leaf count controls,22 parameter examples,3 known positive balances outside H2; complete primary+independent runs and byte-identical full replay, marker ALL_TWO_SOURCE_CAP_CERTIFICATES_REPRODUCED, exit0. SHA256/ZIP integrity passed. [Source bundle](Reports/two-source-cap-20261203/source_bundle.json) commit c408edae2cdceb97c729b8245cad0b71a65b0bdc blob d48d32a04e3f311067ded47960a215a2af950aea exact readback; contains all14 executed text files including original scripts/logs/RUN.sh/manifest with Git blob hashes. Unpack in report directory using Python json.load then for each row write row['content'] UTF-8 to row['name']; bash RUN.sh. [core.py](Reports/two-source-cap-20261203/core.py) d929f50f3546a01631e89fda4f558fd4f41ca8bc, [audit.py](Reports/two-source-cap-20261203/audit.py) 1934a7ddcf4b001de3411f639f4a63956eb099d1, [close_even.py](Reports/two-source-cap-20261203/close_even.py) f6f954353028f3844f6df2f2bcb79fd6b8012135, [independent.py](Reports/two-source-cap-20261203/independent.py) 1cf0b8dd6561798e28d09e29f11fb7559dacc31d exact local/readback. Local full ZIP erdos1052_two_source_cap_20261203.zip SHA256 f926631f3293beaa87b951bf4875e7201300988a2dc590c7fe8d993841b3216e. No Lean/lake, no kernel or axiom audit, no official submission/assignment change. Original H2 absolute a cap remains O, M2,M5 no unconditional caps, odd-e low-order prime alphabet unresolved. Do not treat conditional ratio limit as contradiction. Next seek an upper bound on actual even-e direct-child growth contrary to G1, or exploit the tightly coupled odd-e exponent ratio and exact sources.


<!-- binary-child-layers-20261203 -->
## 2026-12-03 — Signed binary prime-power layer witnesses; odd-e a<M2 and M2>10^6 (M/C/O)

[Proof](Reports/binary-child-layers-20261203/README.md) commit 42840ac617a2fff1c2710f25d55602616be844dd, readback blob 6f855b9900c3fdbc2d80c54bd5d71b32d1670368. [Executed standalone verifier](Reports/binary-child-layers-20261203/reproduce.py) commit 5961e7b671b49c822a21e94f2f2c1769f6a3b9d9, exact local/readback blob 466106e1ab8e13ad9d5d3a1e7abd65bc806190a6. Start ledger 73a912a4e55d5a2e067ee1984a371f43ec242a6d. E unchanged, ordinary unique supply, M2 product of immediate ordinary child products of all binary true roots. Odd e implies 3 true D5 leaf, all D2 labels1 mod3, a=2s,s odd,5∤s (41 resupplies3 if 5|s), source v5=1. For odd q!=5,d=q^j|s,x=d/q,Q=(4^d+1)/(4^x+1), every root p has ord2=4d,h1,2d|5^w J-1. u=v5(q-1), LTE v5(Q-1)=u. A_r^eta=2^r+eta*2^((r+1)/2)+1,chi(r)=(-1)^((r²-1)/8),N_r=A_r^(-chi(r)). Signed divisibility follows q mod8 with T²=-1,T+eta V+1=0, B=N_d/N_x>1 divides Q. N_r=1 or3 mod5 for r=1 or3 mod4. q=3mod4 gives B=2 or3mod5 so w0 root. q=1mod4 gives N_r=1+2t_r(t_r-1),t_r=(-4)^((r-1)/4), LTE exact v5(B-1)=u+1. If packet avoids3 then all w even. Positive minimum m<=u, unique minimum would force m=u; B either contains it and has v5(B-1)=m, or excludes it and has >=m+2, contradiction. If all positive and u0, B valuation1 impossible. Thus either w0 root or >=2 equal minima, distinct J in same class mod2d. **Every 3-free q^j layer has a witness J>=2q^j+1, even w<=v5(q-1)**. Multiply disjoint selected children to get M2>=prod_(q^m||s)prod_(j=1..m)(2q^j+1)>2^Omega(s)*prod q^(m(m+1)/2)>=a for s>1. Hence **a<M2** odd e H2, m(m+1)/2<log_q M2. Generalization a=2s,s odd>1 for either e parity: at most one selected layer contains3; q5 layer if present is only j1 by inherited v5 source cap2, root41 J21>10. For other exceptional layer, u0 and no w0 gives w1 via signed B, J>2d/5; u>0 min m<=u and d=1mod5^m imply J>=d-(d-1)/5^m>4d/5 via 5^m J-1=2d L. Therefore **a<5M2** on t=1 H2, and a<M2 if Omega(s)>=4 or some q²|s; not for odd a or4|a. M/C: K=10^6 gives selected d<=499999; enumerate compatible J, even w with 5^w|q-1, primitive order checks, disjoint selected trees and multiplicative budgets. Complete full remaining source R by exact minimum-w bound max(v5(R±1)), lexicographic roots, divisor and budget decrease. Primary 1,167,649 layer tests/13,103 compatible J/48 witnesses/45 prime families/47 options/78 completed seed combinations,80 completion states/940 trials/3 divisors/2 transitions. Independent reverse enumeration 4,107 compatible J,20,530 root labels,2,958 layer tests,48 retained layer rows identical, relaxed 99 s values including1,max161453; no seeds used for full source search,394 states/449267 trials/351 modular hits/295 transitions. All complete, no unresolved. Only a=2,6,22. First two X1,Y2,e1. a22 D2={397,199,2113,7,151,19},X4,Y9; D5 3 plus <=7 labels1 mod6 >=31 (13 would resupply7), F(D5)<=211681280/136550757<512/315 required for e>=3. Therefore **odd-e H2 M2>10^6**, no M5 restriction. Algebra checks 2958 signed transports,5336 quotient valuations,46 exact quotients,3484 exceptional congruences. Initial independent tuple/list normalization fixed, not arithmetic mismatch. Main outputs replayed byte-identical, standalone verifier also executed. Full local ZIP SHA256 2b53f32fba26dc0368955fedce6bf51174fb0414cb92b7b9fe7105e75c348306, full local README blob 1bcddb9e5af40710a8be4743d3fa6587b81fcf3c; remote proof condensed, verifier exact. No Lean kernel/axiom audit, no official submission, no absolute cap on M2/M5 or a,e. H2 remains OPEN. Next seek actual child-product bounds or contradiction in unbounded-product regime.

<!-- dual-signed-layers-20261203 -->
## 2026-12-03 — Dual signed binary-layer bound for odd e (M/C/O)

[Proof](Reports/dual-signed-layers-20261203/README.md) commit 383ef134c145daf976bb4cfc13b9d7457232e34e; [audit.py](Reports/dual-signed-layers-20261203/audit.py) commit a38b866939916813341c071c71c3ad9dce9a4d5a. Start ledger 6be910f6f3bbb3893b2637390e5415577a05d40b. Same H2 exact balance, odd e, a=2s>2, M2 product of the ordinary immediate child products of the binary roots.

M: Every q|s is 1 or 3 mod 8 from the 5-free signed half modulo 3. For d=q^j put u=v5(q-1) and call q favorable if q=1 mod 8 and q not 4 mod 5, or q=3 mod 8 and q=1 or 4 mod 5. Each favorable layer has two distinct roots with product of child products > d^(7/4), by the two quotient valuations u,u+1 when q=1 mod 4 and u>0, or by residue tests when u=0 or q=3 mod 4. Distinct layers and children are disjoint. Nonfavorable layers retain the single child product >=2d+1. With s_g,s_b the respective full parts of s, M2 > 2^Omega(s_b)*prod_bad q^[m(m+1)/2]*prod_good q^[7m(m+1)/8], in particular **a < 2 M2^(4/7) s_b^(3/7)**. If s_b=1, this is a sublinear bound in M2 with no cutoff on a or M2. Prior a<M2 may be stronger outside this case.

C: python audit.py -> PASS [200, 205, 48]; includes exact trial certificate excluding q=41 and comparison 241*8^4>25^4. SHA256 ecb4696d772f0c01767c0c0c1f71d2ce85356f6611c3eba350361335bb008117. No Lean/lake or kernel audit. No official submission or assignment change. O: absolute M2,a bound and original H2; no claim that all q are favorable.


<!-- composite-binary-packet-20261203 -->
## 2026-12-03 — Composite binary packet valuations, all-divisor child bounds and double signed witnesses (M/C/O)

[Full proof](Reports/composite-binary-20261203/README.md), commit 129c40166b577a870721cb37f0e8b844b087f7f9, exact local/readback blob c87810849fbc88c23000a97dd92595b3b14ee5bf. Start ledger 6be910f6f3bbb3893b2637390e5415577a05d40b; preceding binary-child-layers proof and already-saved ledger entry confirmed, ten-entry manifest and ZIP verified, prior M2>10^6 odd-e exclusion not recounted. E unchanged; odd e implies a=2s,s odd,5∤s, D2 3-free. M2 direct child product of all true binary roots. Q_d=Phi_(4d)(2) for d>1|s; ordinary roots distinct exact order4d, h1,w even,J=1 mod6. L_d=lcm(2d,3) divides 5^w J−1, zero w or repeated minimal w gives witness J>=L_d+1. M1 NEW: any odd d coprime5 with omega(d)>=2, **v5(Q_d−1)=1+v5(phi(d))**. lambda=log(-4), v5(lambda)=1; normalized factors (4^f+1)/5=(-lambda/5)f F(f), F(z)=(exp(lambda z)−1)/(lambda z). Product f^mu=1 for composite support. log F coefficients lambda/2,lambda²/24; degree>=3 valuations>=3 and tend infinity (factorial digit-sum bounds). S_n=sum mu(d/f) f^n=(d/rad(d))^n prod(q^n−1), S_1=phi and phi|S_n,n>=1. Thus unique leading term valuation u+1, u=v5(phi(d)). If u even, minimal positive even w cannot be unique, choose large J. M2: if every q|d is1 mod4, N_f=2^f−chi(f)2^((f+1)/2)+1=1+2t_f(t_f−1), t_f=exp(lambda(f−1)/4). Signed Möbius factor B_d=prod N_f^mu divides Q_d by signed transport and unique ordinary supply. Degree expansion log N_f=lambda(f−1)/2+lambda²(f−1)²/16, higher coeff v>=3. Hence log(Q_d/B_d)=lambda²(6phi−S_2)/48 mod5^(u+3). For Z_d=(d/rad(d))*prod(q+1) !=1 mod5, **v5(Q_d/B_d−1)=u+2**. If u odd and min positive w unique then w=u+1, selected sign either has valuation w or>=w+2, contradiction. Thus composite-support witness J>=L_d+1 for u even or this signed condition; w<=u+1. M3: G(s) includes all prime powers and all above selected composite divisors. **M2>=prod_(d in G)(1+lcm(2d,3))**. In H2 odd e, s1,3 imply e1, 9|s resupplies3 via109->11->3; some q!=3,5, so strengthened prime powers give **a<M2/3**. If all v5(q−1) even, every d>1 selected, M2>2^(tau(s)−1)*s^(tau(s)/2), a<2*(M2/2^(tau(s)−1))^(2/tau(s)). For r=omega(s), at least2^(r−1)−1 good squarefree divisors, r<=1+floor(log2(R_*(M2)+1)), R_* max count distinct1mod6 primes with product<=M2. For r>=2 and >=2 odd v5(q−1), or all q=1 mod4 (toggle a different prime, multiplies Z by q+1 !=1 mod5), M2>prod q^[2^(r−2)*m_q(m_q+1)/2], **a<2*M2^(1/2^(r−2))**; unique odd prime q0 without all-1mod4 condition retains only its T_q0 exponent. Either-e t1 extension when5∤s: omit at most one packet containing3, safe divide product bound by6s+1. If5|s once under H2, layer5 contributes J41=21 and consumes3, multiply21 by bound for G(s/5). M4: for q=11,13,17,19 mod20, d=q^j, both signed factors of prime-power layer force zero-w root by mod5 and signed valuation1, hence two disjoint J>=6d+1. For q=1 mod20,u=v5(q−1)>=1, signed valuations u,u+1; odd side forces J>=6d+1, even side root w even<=u+1. With w>0 write 5^w J−1=6dL. If w<=u then 5^w|6L+1; if w=u+1 even, u odd, 5^u|6L+1 and quotient=5mod6 so again 6L+1>=5^w. Thus J>=d−(d−1)/5^w>24d/25. Two signs supply disjoint products >5d². If all q|s in{1,11,13,17,19}mod20, **M2>5^Omega(s)*prod q^[m_q(m_q+1)]>=5^Omega(s)*s²**, hence a<2*sqrt(M2/5^Omega(s))<=2*sqrt(M2/5). More generally multiply all-divisor product by extra6d+1 in two-zero cases or floor(24d/25)+1 in q1mod20 layers. No claim for remaining primes or unbounded M2. C: [audit.py](Reports/composite-binary-20261203/audit.py) exact blob16d8fa6abe0becc36ef95dafa494c7864d6fd1e8 (initial missing blank line restored), [verify.py](Reports/composite-binary-20261203/verify.py) exact blob7e9ec6b8e07e48fb66ffba0125300a90d450a6b7, [double_layers.py](Reports/composite-binary-20261203/double_layers.py) exact blob42a72852a561af739cafc7f3a5e88ba2728aa80c. Independent exact recursive/ rational products and modular pow/binomial finite differences agree on4613 valuation checks (613 exact small,4000 larger),2772 even u,2221 signed coefficients,808 rescued odd u,215 zero coefficients;1200 allocation controls,160 rational series coefficients. Double-layer tests4590,3678 two-zero,912 positive-u,948 minimal J congruences,796 optional order checks. ALL_COMPOSITE_BINARY_CERTIFICATES_REPRODUCED, all output comparisons and8-entry SHA256 manifest, ZIP test passed. Local full ZIP erdos1052_composite_binary_20261203.zip SHA256 97e11ae426cafacf30e3c95c48980169c2080ea4fdcba800c46efd19b59d3a63 (10 members). Full proof and all3 core executed scripts uploaded; full ZIP/logs not uploaded. No new Lean/kernel/axiom audit, no official submission, no new finite M2 cutoff closed. O: absolute M2,M5,X,a,e, composite packets not covered by stated conditions, high-growth regime. Original H2 remains open. Next use the strengthened all-divisor costs to control actual direct-child products or contradict jointly unbounded source sequences.


<!-- squarefree-signed-20261204 -->
## 2026-12-04 — All squarefree signed packets, paired repeated layers, exact 5-adic isometry and odd-e M2>10^8 (M/C/O)

[Proof](Reports/squarefree-signed-20261204/README.md) commit 723e311b9ebcae0c5bbc07c7b9364e2787404468, readback blob 7d0e81998eb2d861edd3992290012457a60d8e5c. Start ledger ca27af19aea662e5024d7b3d594c6e87faeb6018; preceding composite-binary c87810849fbc88c23000a97dd92595b3b14ee5bf, binary-child-layers 6f855b9900c3fdbc2d80c54bd5d71b32d1670368 and parallel dual-signed-layers 935c8246260467ee098874b853e9f11ec688e9fd retrieved; previous tests and M2<=10^6 exclusion not recounted. Same E, odd e H2, a=2s,s odd,5∤s,v3(s)<=1,q|s has q=1 or3 mod8. M2 direct children of binary true roots, h1,w even,J1mod6, ord2=4d. N_f=2^f-chi(f)2^((f+1)/2)+1,C_f=2^f+chi(f)2^((f+1)/2)+1. Signed Möbius B_d,D_d disjoint. M1 NEW: for EVERY squarefree d>1|s, (B_d,D_d)=(1,5) mod8 if3∤d, (5,1) if3|d, from f1,3 contributions; other f>=5 signs1mod8. Factor5mod8 has some p5mod8 hence J3mod4 and child prime ell7mod12. All2^r-1 distinct squarefree d require distinct such primes. P_n product first n primes7mod12, r=omega(s),delta=1_(3|s). M2>=P_(2^r-1)>=7^(2^r-1)*(2^r-1)!, r<=floor(log2(n(K)+1)), n(K)=max n with P_n<=K. K10^6,10^8,10^12,10^20,10^50,10^100 gives r<=2,2,3,3,4,5. First q!=3 layer has two distinct internal roots: inherited favorable double witness or nonfavorable B_q strong zero-w plus new D_q internal. J>=6q+1 and J'>=7. Composite squarefree packets disjoint from prime-power layers give **M2>=P_(2^r-r-1)*7^delta*prod_(q^m||s,q!=3)[7(6q+1)prod_(j=2..m)(6q^j+1)]>42^(r-delta)*s*P_(2^r-r-1)**, so **a<2M2/(42^(r-delta)P_(2^r-r-1))<=M2/21**. M/C2: nonfavorable q in3,9,27 mod40; T(q,j)=C_(q^j)/C_(q^(j-1)), U(f)=C_f/5 mod125 periodic1000 by Euler mod625. T not +/-1 mod125 forces w<=2, J>=(6d+1)/25, pair with strong B_d gives >d². 75 unit residues q and full x=q^(2k-2) orbit mod1000: U(qx)/U(x),U(q²x)/U(qx) never BOTH +/-1; independent exact 2605 states,105 odd/105 even exceptions. Thus one double layer in each pair j2k-1,2k for ALL q!=3,5, yielding prod_(j=1..m)M_(2,q^j)>q^[m(m+1)/2+floor(m/2)^2]>=q^(2m) if m>=2. Powerful s => a<2sqrt(M2), arbitrary allowed q. M3 NEW: exact v5(C_f/5-C_g/5)=v5(f-g) for odd positive distinct f=g mod8: difference factors (y_f-y_g)(y_f+y_g+2chi)/2, second unit by charged congruence, first LTE v5=1+v5(f-g). For fixed mod8 map permutes classes mod5^h. q=3 mod40,q>3 gives v5(C_q/5-1)=v5(q-3) using C3=5; min positive w even<=this, q=3mod5^w and 5^wJ=6qL+1 =>5^w|(18L+1)>0 =>J>=q/3-(q/3-1)/5^w>8q/25. With strong B gives >48q²/25. Other q9,27mod40, exact modulo625 period5000 check leaves only67,3649 mod5000 with first signed T=+/-1; all other q first layers >q². Let B=product of primes in these two residues appearing exactly once. **M2>P_(2^r-r-1)*(7/9)^delta*42^omega(B)*s²/B**, hence B1 implies a<2sqrt(9M2/7), or2sqrt(M2) if3∤s. No inference of finite primes from unique 5-adic lifts. M/C4: K10^8 gives q<=K/42, q1,3mod8 and q²<K or q67,3649mod5000; 775 primes. Strong root J>=6q+1,J<=K/7,even w<=v5(q-1),6q|(5^wJ-1). Primary 1277573 progression candidates,229857 primality-filter,257 order-divisibility,13 full closure rows; exact seed completion 15 states,337 candidates,2 retained divisors,one complete first layer q11 with roots397,2113,J199,1057,M=210343. Independent CRT p=1+12qk,k=-(6q)^-1 mod5^w, exact signed-factor divisibility first:1277573/260/257/13 identical rows,12 q. Both signed factors completed without seeds using remaining product budget, min remaining w<=max(v5(R±1)), R strictly decreases;18 states,38374 candidates,6 divisor hits,5 retained transitions, identical q11. Composite candidates passing safe filters may remain, no false rejection of actual primes. No abort or unresolved branches. Then v3(s)<=1 and 11²|s implies M2>=210343*727²>K by two-zero layers, so s1,3,11,33 only. s33 roots13,2113 duplicate7; s1,3 give X1,Y2,e1; s11 a22 X4,Y9,D5 needs F>=512/315 for e>=3 but exact seven-prime bound211681280/136550757<512/315. Hence **odd-e H2 M2>10^8** without any M5,e,X or forest depth bound. Even-e M5>10^8 unchanged. C: [audit.py](Reports/squarefree-signed-20261204/audit.py) exact blob f40896d9d80a80df6b6c8ed8933e644788d29eb3, [verify.py](Reports/squarefree-signed-20261204/verify.py) 7cb5a1381661c9ec9146d22f5e1e234a69ac10d8, [first_layer.py](Reports/squarefree-signed-20261204/first_layer.py) 23dcb931069169b4e016acd810a85a247ae9cd15, [reproduce_cap.py](Reports/squarefree-signed-20261204/reproduce_cap.py) 341af405b284123dd986435354e90246dbae9eb0, all exact local/readback. Standalone reproduction JSON exact independent output blob ee85a1174dc1584bc988bf80b870e69b929eea98. 677 exact squarefree products,847 independent supports,1000 multiplicity,49997 elementary,2800 isometry,700 special,3120 permutation,124 exact special,68 least-child controls. ALL_SQUAREFREE_SIGNED_CERTIFICATES_REPRODUCED, full replay exit0,12-entry manifest/14-member ZIP verified. Local ZIP erdos1052_squarefree_signed_20261204.zip SHA256 ac2f7600127c8283541a8504da29b055f79e5c5e485fda6a229533dd5dee7c94, full local README blob259bbe31225ed86e799e6e62b6fb059f1d71ed5d; public proof condensed, core scripts exact, full archive not uploaded. No Lean/lake or new kernel/axiom audit, no official submission or assignment change. O: universal M2,M5,X,a,e, two residual first-layer residue classes and unrestricted unbounded-product sequences. Original H2 remains OPEN.


<!-- mixed-sign-pairs-20261204 -->
## 2026-12-04 — Mixed-sign packet valuations, quadratic cap for every composite binary exponent, and sparse prime residual (M/C/O)

[Proof](Reports/mixed-sign-pairs-20261204/README.md) commit 7301ef653bfffb0b0ce75bd5ce46a5281654a9ce, readback blob fa20d646f0aec6161eb4b47493c3b319181c4166; [executed standalone verifier](Reports/mixed-sign-pairs-20261204/reproduce.py) commit42057a6e5fc3fe3c25f1042556a3b3638c7ce654, exact local/readback blob93e552ec1571c5a4afd75dd5b4667d8e6e1d7fe3. Start ledger ac59975a31cd3717d1a173ba1a055577a0ffda4e; prior squarefree-signed proof7d0e81998eb2d861edd3992290012457a60d8e5c retrieved and12-entry manifest checked. Previous M2>10^8 odd-e exclusion not recounted. Same E, odd e H2,a=2s,s odd,5∤s,v3(s)<=1,s not1,3; M2 direct child product, root w even,J1mod6,L_d=lcm(2d,3). M1: d=q^j*g,q=3mod4 prime,g>1 all primes1mod4,gcd(d,5)=1,u=v5(phi(g)). **v5(B_d−1)=v5(D_d−1)=u+1**. For f3mod4, t_f=-2 exp(lambda(f-3)/4), N=1+4E+8E²; log(N/13) linear5lambda/13, all positive-degree coeff v>=2 (exp factorial and log convolution bounds). f1mod4 log N linear lambda/2, others v>=2. Signed moments over g divisible phi(g), constants cancel. j odd logB=-lambda q^(j-1)phi(g)/2, logD=+lambda q^j phi(g)/2 modulo5^(u+2); j even reverse signs and powers. Unique positive min w gives Q val m>=u+1 and m<=u+1, then other sign val>=m+2 contradiction. Thus strong J>=L_d+1; if u even each sign individually gives one. M2: exceptional singleton q=67,3649mod5000, any other prime r|s, d=qr has strong J>=L_d+1>2qr. Even v5(r-1) inherited; odd u gives r1mod5: opposite mod4 via M1; both1 gives q4mod5, Z0mod5 and odd signed val; both3 gives q2mod5, N_q,N_r=13mod25, N_qr=1−5(qr−1)/2, hence B=19mod25,D=4mod25, both force w0. M3: B=product exceptional singleton q,b=omega(B),delta=1_(3|s),r=omega(s),R=rad(s)/B, T=b(r-b)+b(b-1)/2. Prior PRIME-POWER ONLY M2>(7/9)^delta*42^b*s²/B. Every distinct pair containing B-prime gives disjoint child factor>2d, product d=B^(r-1)R^b. Therefore for b>=1,r>=2 **M2>(7/9)^delta*42^b*2^T*s²*B^(r-2)*R^b>s²**. b0delta0 prior, b0delta1 use extra squarefree pair3q child>=7; r1 composite prior paired-layer. Hence **all composite s in odd-e H2 satisfy a<2sqrt(M2)**, likewise nonexceptional prime s; only prime s=q in two residual classes remains. No new absolute cap. M4: exceptional prime D_q=C_q/5=-1mod5, v=v5(D_q+1), strong B root J>=6q+1 and D internal, some D root w<=v. M2>=max(7(6q+1),(6q+1)^2/5^v). If fixed C>0,0<eta<=1 and M2<=C q^(2-eta), for integer Q with Q^eta>=C, possible primes in[Q,2Q) must be exceptional. All D roots have 5^w>36 q^eta/C, so h=ceil(log5(36 Q^eta/C)) gives D_q=-1mod5^h. Prior exact isometry at fixed mod8 leaves <=two residue classes mod8*5^h; **candidate count <=2+(C/144)Q^(1-eta)**. In particular M2=O(q) implies O_C(log T) candidates up to T, NOT finite set. C:5700 primary mixed packets (4266 odd signed val),7140 mod25 pairs incl900 two-zero,419 representative partners(337/41/16/25),2000 allocations,150 digit tests,54 count checks; independent4000 mixed(2624 odd),7140/900 pairs,2046 allocations, both exact lifts depth15. Primary modular and binomial finite differences; initial full Q test precision missing v5(q-1) corrected, all replay passed. 3649 synthetic representative not assumed prime. ALL_MIXED_SIGN_PAIR_CERTIFICATES_REPRODUCED, byte-identical output,6-entry manifest and ZIP integrity verified. Local full ZIP SHA256 f1916cfe4f4d51e0cfba536e77544ac5ecaad5069f251919e42ae25624cba810, local full README blob e423adc70d392e899795d62759f386def7ddade6. Remote condensed proof and exact standalone script uploaded, full archive not uploaded. No Lean/kernel/axiom audit, official submission or assignment changes. No new cutoff excluded; absolute M2,M5,X,a,e and exceptional prime branch remain open.


<!-- quadratic-norm-20261204 -->
## 2026-12-04 — Quadratic norm obstruction, power gaps for exceptional prime exponents, linear-budget exclusion (M/C/O)

[Proof](Reports/quadratic-norm-20261204/README.md) commit ef6a8b3297a586dbd020b9a5de222f7de7c1c6fc, readback blob 81f136c11942a5690e812fe6e85ce0ceec449248. Start ledger 1743b730255397487723ee9c04f896c53fb89f3c; previous mixed-sign-pairs fa20d646f0aec6161eb4b47493c3b319181c4166 and six-entry manifest/ZIP verified, earlier programs not recounted. Same E, odd-e H2, a=2s,M2 direct-child product. Inherit M2>10^8, M2>s² except s=q prime in67,3649 mod5000. Exceptional branch M2<q² forces no zero w or repeated w in D_q=C_q/5 since strong B_q J_B>=6q+1; exact unique minimum w=v5(D_q+1), even>=4. J<=M2/(6q+1), 5^w J=6qL+1. M1: y=2^((q+1)/2), chi=±1, alpha root x²+2chi*x+12. D_q+1=(y²+2chi*y+12)/10, y solves polynomial mod5^(w+1). y^(24L)=2^(2*5^w J+12L−2)=-2^(12L−2) mod5^(w+1) by LTE and J odd. Norm N=Norm(alpha^(24L)+2^(12L−2)) integer divisible5^(w+1) by polynomial evaluation and conjugate; complex |alpha|=sqrt12, 0<N<4*12^(24L)<5^(38L+1). Thus **w<38L**, M2>36q²w/(38*5^w), bounded J,L give explicit q cap. For M2<=Cq^(2−eta),q^eta>C, 0<eta<=1, 5^w>(18/(19C))q^eta*w and >36q^eta/C. Eta1 isometry at fixed mod8 gives q2−q1>(144/(19C))*q1*log5(36q1/C), O_C(log T/log log T) candidates <=T. M3 external Yu input (Gherga--Siksek preprint §5.1 Thm1, DOI10.2140/ant.2025.19.667, original DOI10.1515/FORUM.2007.009; HTML theorem checked, alternate PDF screenshot unavailable): Hensel root alpha in Q5, beta=alpha^24/2^12, v5((-4)beta^L−1)>=w+1; nonzero by complex |beta|=6^12. Degree2,e=f=1, heights48,2; Yu constant safely <96^6*8*3*2*5*48*2<10^18. Thus w<10^18 ln(3L) incl L1,2 by M1. A=2*10^18, L>5^(w/A)/3, **5^w>(12q^eta/C)^[A/(A−1)]**. Eta1, q1>(1+C)^(2A)+C+4 gives same-class q2−q1>q1^[1+1/(2(A−1))]. Hence **O_C(log log T)** candidates q<=T under M2<=Cq, no finiteness claim. M/C4 C10000,T10^300,H428; s<=C eliminated by prior M2>10^8, s>C composite/nonexceptional by prior M2>s². Remaining q exact w even>=4 from two 5-adic lifts mod8*5^w, for w<H enumerate all q in(C,T], exclude next lifted residue, q<=(5^w*1666−1)/(6*(floor(w/38)+1)). Tail w>=H at most one q per class, exact valuations computed. Child residue J=5^(-w)mod6q must <=floor(Cq/(6q+1)). Primary3870+2 tails,771 higher skips,3101 exact even candidates, all fail. Independent direct modular powers and norm-free superset 36q<C*5^w, CRT inverse L=−(6q)^−1 mod5^w against exact upper budget:14697+2 tails,2937 higher skips,11762 candidates all fail. Tail w428 both; all common checkpoints/tails match. No prime assumptions, no unresolved. **Odd-e H2 and a<=2*10^300 imply M2>5000a** (conditional finite-range, not universal). C: [audit.py](Reports/quadratic-norm-20261204/audit.py) commit316828edab0ef6514e31242248f157ba7821ef70 exact blob202ac3ddc98d4fd9ce87eca9f820e6078b1b3053; [verify.py](Reports/quadratic-norm-20261204/verify.py) commit5b6f0512883524503ccf99d3d6e80c3ca8602358 exact blob1b72e93d16810fc52b414617e99ddbfed73813d2. 1000 norm controls,167 synthetic divisibility fixtures,1000 independent trace recurrence controls. Full replay byte-identical, ALL_QUADRATIC_NORM_CERTIFICATES_REPRODUCED, six-entry SHA256/ZIP passed. Local full ZIP SHA256 58950ec8251284f7c58f9a3123d91a0875356fd470a80650a668af5701b718c7, full README f898355feabcc8d5a1eb0a1998d55fe328ec6737; remote condensed report, exact codes, full archive not uploaded. No lean/lake, no new kernel/axiom audit, official submission or assignment change. O: universal M2,M5,X,a,e, exceptional prime branch beyond linear-budget certificate, original H2 open. No inference of finite cardinality from double-log sparsity.

<!-- paired-adic-growth-20261204 -->
## 2026-12-04 — Superquadratic growth on composite and nonexceptional prime indices, effective linear-budget exclusion, and unrestricted source propagation (M/C/K/O)

[Research report](Reports/paired-adic-growth-20261204/README.md) and all proofs, programs, Lean files and logs at commit 2bee177a8868d5cfc43068fce74a370ca8895550. Start main 12fb4247ac38e75b06ebfe6deda9a7b0ed5ae553, start ledger blob 1743b730255397487723ee9c04f896c53fb89f3c. Read the parallel quadratic-norm report ef6a8b3297a586dbd020b9a5de222f7de7c1c6fc before integrating. Shared quadratic field and congruences are counted once.

M1. In the exact odd-e H2 branch, a=2s and M2 is the product of the immediate ordinary children of the binary roots. For *every* eligible s, M2>max(10000s,s^(1+δ)), δ=1/(10^320+1). A zero-5-charge root 1+12kq of one signed factor, a 5-adic quadratic root of norm 3 from the opposite signed factor, and Gaudron's fixed-logarithm estimate bound the two simultaneous congruences. For the 10000s bound the digit test rules out every large index by periodicity. This eliminates the upper cutoff s≤10^300 in the preceding calculation for that slope.

M2. For each fixed C, among all composites s and among primes s=q outside 67,3649 mod 5000, only finitely many exponent values can have M2≤Cs². If ω(s)≥2 there is a fixed power gain M2>s^(2+δ), improved to M2>s^(2+1/12) except possibly for products of two distinct primes with at least one exceptional. Square indices use two exact signed layers, Baker–Brumer, and a contradiction between positive real values after proving that the 5-adic limiting index is an odd integer. On nonexceptional prime layers, independent subgroup generators at internal roots force high multiplicative order via the S-unit gcd theorem and a lattice estimate; the first leaf gives the incompatible upper estimate. Exceptional primes with M2≤Cq² have relative upper natural density zero among primes. Along any divergent exceptional sequence of this kind the distinguished multiplier satisfies k→∞, k/q→0, and all other root charges tend to infinity uniformly. No universal exponent gain past 2 on prime squares is claimed.

M3. For arbitrary unitary perfect N, without squarefreeness of the odd part, fix a finite set S containing 2 and a bound r on ω(2^a+1). For sufficiently large a=v₂(N) there is p|2^a+1 with log([p^v_p(N)+1]outside S)≥c(r,S)a. The outside part counts multiplicities. Proof uses LTE for unbounded exponents and Xiao's almost-S-unit gcd theorem for bounded exponents. No effectiveness claimed.

C/K. Recomputed all five known unitary perfect numbers and their factorizations. New Python checks: coupled digits, 65 low indices/67 tuples and zero divisors for slope 10000, and 375 prime-square residues/three survivors checked by the limiting proof. Prior mixed-sign and squarefree cutoff programs replayed. Compiled PacketBounds.lean and DigitCertificate.lean with Lean 4.33.1 and replayed both via leanchecker. highCheck and lowCheck are axiom-free, while the arithmetic/period reduction declarations use at most standard propext, Classical.choice and Quot.sound. [Exact local log](Reports/paired-adic-growth-20261204/VERIFICATION.txt). The H2-to-arithmetic inputs and transcendence theorems are checked on paper. No full kernel proof or official submission.

O. Large M2/s² is compatible with unbounded a. The intermediate multipliers k→∞ with k=o(q), the second source, the even-e branch and unrestricted finiteness remain open. Next target: impose actual signed-factor divisibility for 1+12kq together with the disjoint ordinary primes forced by the binary and five-source supply equations.


<!-- near-quadratic-subspace-20261204 -->
## 2026-12-04 — Paired multipliers and near-quadratic growth in the entire odd-e branch (M/C/O)

[Full proof](Reports/near-quadratic-20261204/README.md) commit cef056f9da76f624113897b6e4fa2ed816adf309, exact local/readback blob fe89fc0b2c30558a12cfbf44b94a9a25a33555b0. Start ledger 271532644fcc17a0b6d561c4bc82e83d6b9d8824; preceding quadratic-norm 81f136c11942a5690e812fe6e85ce0ceec449248 and parallel paired-adic-growth 282752c3cd8fac5b6938ac64929ab2f041aabc1d, GAUDRON.md 471d3af7e727af8d804f0bbe4048540c25af888b read and integrated; previous M2>10000s and superlinear fixed-power results not recounted. Previous quadratic-norm ZIP SHA256 58950ec8251284f7c58f9a3123d91a0875356fd470a80650a668af5701b718c7 and six manifest entries verified, no previous replay counted. Same E, odd e H2,a=2s,M2 direct child product. Inherit M2>s² except s=q prime in67,3649mod5000. NEW local proof for any such q|s (regardless of other q factors): M=M_(2,q) product of J over Phi_(4q)(2). Assume M<q². N_q contains strong zero-charge root p0=1+12qk,J0=1+6qk. No other w0, since two zero-charge roots would contribute >36q². Select ACTUAL minimum positive charge m among ALL remaining roots, not only D_q; p1=1+12qL,5^m J=6qL+1,L>=1,5∤L. Disjoint J gives **kL/5^m<M/(36q²)**. All other roots -1mod5^m, D_q=-1mod5^m, eps*N_q=p0mod5^m. Let r=q mod8 in{1,3},chi=±1,z_q=2^((q-1)/2), z fixed simple Hensel root z²+chi*z+3=0,z=2^((r-1)/2)mod5. D_q+1=2(z_q²+chi*z_q+3)/5 gives z_q=z mod5^(m+1). Gamma=eps*(-5-4chi*z)-1,12qk=Gamma mod5^m. Eliminate q using 6qL=-1: **k=xi L mod5^m**, xi=-Gamma/2, one of four fixed quadratic irrational choices, minimal polynomial X²-4X+15 (eps+) or X²+2X+12 (eps-), discriminant -44. M: reuse parallel Gaudron fixed-log proof at full actual precision m: U16,V=z/t_r,u_i=5log_5 U,V, Lambda=(12kr-Gamma)u1+96k u2, val>=m+2; norms give rational independence, published Theorem2.1 (page5 image rechecked), height params20,20,a_G8,log b=2ln(100k), safe A10^320 yields **5^m<(2k)^A**. Thus L<5^m/(36k),k<q/6,H=max(k,L)<=(2q)^A. g=gcd(k,L),K=k/g,V0=L/g positive primitive,5∤gV0. Suppose M<=q^(2-eta),0<eta<1 fixed. Schlickewei p-adic Subspace Theorem as stated Evertse lecture Thm1.1 (page1 image checked), S=infty,5, forms X,Y and X-xiY,Y, delta=eta/(2A): KV0*|(K-xi V0)V0|_5<=KV0/5^m<M/(36g²q²)<=q^-eta/36<H^-delta. Finitely many proper rational subspaces => finitely many positive primitive pairs for each fixed xi. Irrationality bounds m on these finite pairs, but 5^m>36q^eta forces m→infty, contradiction. Hence **for every fixed eta>0, M_(2,q)>q^(2-eta) eventually for both exceptional classes, uniformly over other factors/forests**. Combining inherited results: **for all odd-e H2, eventually M2>s^(2-eta) for every eta>0; liminf ln M2/ln s>=2 along any unbounded sequence; a=O_eta(M2^(1/(2-eta))) for 0<eta<2**. Every fixed subquadratic power upper budget M2<=Cs^theta,theta<2 forces finite s; no actual such upper budget proved. Threshold ineffective, no new finite range or superquadratic claim on exceptional primes. Elementary consequence 5^m divides positive norms F+=k²-4kL+15L²,F-=k²+2kL+12L², hence M>36q²kL/F; convex F/(kL) at2/5,33 strictly<36 => M<q² forces k/L outside[2/5,33]; if M=o(q²), min(k/L,L/k)->0. Other root w'>=m, multiplier L' congruent L mod5^m distinct, L<5^m -> L'>=L+5^m, disjoint J0,J,J' gives 5^(w'-m)>36q²kJ/M. C: [audit.py](Reports/near-quadratic-20261204/audit.py) commit aa9bab85114e8dbb0b858dd3cd45141779fe3370 exact blob94cf88055613948cdf65d07daf1729cd73ca5481; [verify.py](Reports/near-quadratic-20261204/verify.py) commit c9b48a02c43db8b9d511fb7a0423d68099c3ae31 exact blob b1406c0f6120c7c39d8b4ef6e221e671a015c944; [audit.json](Reports/near-quadratic-20261204/audit.json) exact blob b4cdd88f451f314cb21c00d75184f91dbe1aeb8a. Both implementations independently verify 2352 synthetic congruence pairs, primitive reduction including common factors7,11, norm divisibilities,4704 budget inequalities,100 levels of both residue lifts,4 exact convex endpoint inequalities. Synthetic q may be composite; not actual H2 examples. [source_bundle.json](Reports/near-quadratic-20261204/source_bundle.json) commit15fb022cd6983a762ded3e2f5556327359051a3f blob afb04d512a0dc8e4f2f60bd75e665e1880e29536 exact readback, contains six executed sources/outputs/manifest/log; extract rows to names alongside README and verify.py. Full RUN.sh replay ALL_NEAR_QUADRATIC_CERTIFICATES_REPRODUCED, six-entry SHA256 manifest and ZIP integrity passed. Local full ZIP erdos1052_near_quadratic_20261204.zip SHA256 bf0357ffe8087e25724167d8e3b0add431eb8c3d80ee8529f6ae6d751083fd6d. No new Lean/lake, kernel/axiom audit or official submission/assignment changes; external transcendence results checked on paper, arithmetic tests do not prove them. O: actual M2 upper growth, exceptional M~q² or larger regime, even-e, unrestricted M5,X,a,e and original H2. Do not equate near-quadratic lower growth with an unconditional absolute upper bound. Next attack exact signed divisibility and charge gaps in quadratic/superquadratic regime, or bound actual direct-child products jointly.

<!-- global-budget-20261204 -->
## 2026-12-04 — Two weak inequalities characterize all single-hub balances, unrestricted anchor finiteness, and the composite 7/3 bound (M/C/K/O)

[Research report, 22 files](Reports/global-budget-20261204/README.md), proof and verifier snapshot e57f9585b18077a01b40e397897bd6a1d8f191aa. Start main 28bee6eefbac1836d727f1ff3c6d2cca57127156, starting ledger blob 271532644fcc17a0b6d561c4bc82e83d6b9d8824; late parallel near-quadratic report cef056f9da76f624113897b6e4fa2ed816adf309, proof blob fe89fc0b2c30558a12cfbf44b94a9a25a33555b0, consulted and credited. All 3,120 tracked files inventoried; [prior nineteen-file audit](Reports/global-budget-20261204/AUDIT.md) distinguishes individual arguments from historical imports.

M1. For all odd primes ℓ and a,e≥1, take the ordinary descendant closure of the two genuine factors 2^a+1 and ℓ^e+1, expanding each ordinary prime exactly once, even after a collision. Let B₂,Bℓ be the total valuations from the sources and the successors p+1. There exists a unitary perfect number with those exponents and all other odd valuations at most one iff B₂≥a+1 and Bℓ≥e, in which case the product over the canonical closure is that number. The proof controls the abundance gained per extra incoming occurrence and establishes sufficiency also for small parameters and e=1. For ℓ=5 and ordinary collision count E≥1, the weighted logarithmic shortfall exceeds log(250/247)+(E−1)log(12/5). The exact ordinary dyadic sum is a, not a−1. In the odd-e H2 branch b0=1; the raw numerical filters alone also allow (10,44) with b0=2. All growth regimes are covered by the exact criterion. No finiteness of the passing pairs is implied.

M2. Under odd-e H2 and a=2q², q prime, the square-root separation and finite-place Gaudron bound imply M₂/q⁴≥exp(c sqrt(log q/loglog q)) for all sufficiently large q. The prior qualitative Baker–Brumer limit is audited separately. For the two exceptional first-layer prime classes under M₂,q≤Cq² the possible primes ≤x are O_C(x^β), an absolute β<1, from a common minus-sign prime-chain sieve and the simultaneous digit congruences. For all composite s except squares of primes, liminf log M₂/log s≥7/3; for s=qr with an exceptional prime, at least 3. New [combination](Reports/global-budget-20261204/COMPOSITES.md) uses the parallel near-quadratic local estimate plus the disjoint packet for every pair of full prime powers. For fixed compatible binary D₂ and any trial odd prime t, direct gcd(5^t+1, product D₂)>1 blocks at most floor(log_7 M₂)+floor(log_2(2M₂)) t across all magnitudes. Binary leaves cannot meet an odd five-source by orders. The new [cross-source proof](Reports/global-budget-20261204/CROSS_SOURCE.md) gives passing trial exponents in polylogarithmic gaps without asserting five-source descendants remain disjoint.

M3. Even-e H2: liminf log M₅/sqrt(e log e)≥sqrt(3 log(5)/4), improved to sqrt(log 5) for e=2q,4q with q prime. Here M₅ is for nonbase five-source roots. The order grouping and disjoint pair products prove that child products J≤e^(3/4−ε) carry total five-charge o(e), for either parity. These are necessary lower bounds, not universal exponent caps.

M4. For unrestricted unitary perfect N, let m count odd blocks p^t for which t>1 or (p+1)/2 is not an odd prime. Bounded m implies effective finiteness despite unbounded exponents and arbitrary numbers of the other prime divisors. With m≤2 the exact list is 6,60,90,87360; Wall's number has seven anchors. The general branching identity yields m≤2D+2J−1, D the total odd exponent excess, J the number of odd blocks using at least two dyadic units. A counting/tail approach with varying repeated primes is in DENSITY.md. For integer multiplier k≥3 a separate theorem requires at least two distinct repeated odd primes; the technical k=3 chain calculation has rational certificate bounds, and does not cover k=2.

C/K. All five known numbers, nine allowable distinguished-prime representations, 1,148 full factorizations, and 684 recursive primality certificates checked. In a 240-pair experiment 65 pairs passed the numerical H2 filters; every one had B₅<e, including all 60 with M₂>10000s². A separate overlapping 640-row rectangle gave exactly three true FiveSupport balances. Independent near-collision at (22,43): initial five-source coprime to all binary labels, but 9547|5^43+1 and 7|9548. Three new Python verifiers pass. Nine new standalone Lean 4.33.1 declarations in BudgetCore and Equivalence plus previously stored PacketBounds and DigitCertificate compiled and all four modules replayed via leanchecker; [log](Reports/global-budget-20261204/LEAN_LOG.txt). The transcendence, full forest estimate, and original H2 are not kernel-formalized. No official submission or assignment change.

O. A counterexample sequence would need unbounded numbers of unrestricted anchors. For H2 it must still be shown that at every sufficiently large admissible exponent pair at least one of a+1−B₂,e−B₅ is positive. Direct five-source versus binary overlap leaves almost all trial prime exponents in linear windows; control of the descendants or of the actual exponent from joint budgets is needed. The two residue classes, large M₂, and the general finite cardinality remain open.


<!-- all-divisor-order-20261204 -->
## 2026-12-04 — All-divisor order budget, quadratic logarithmic multiplicity cost and explicit finite-alphabet caps (M/C/O)

[Full proof](Reports/all-divisor-order-20261204/README.md) commit a0bcc0500475744927b0db6ff00c4d902cfe71aa, exact local/readback blob 882fdc29c17184d4ca3d4f64d59474b3891135a6. Start ledger f48e74e08a932ed9ee5596f66c8fa8e3329cf127, source 415f59307cc1fdff4b94a752a5bb85cc0a4c4b44 and VERIFICATION.md checked; preceding near-quadratic and parallel paired-adic-growth read, earlier tests not replayed/recounted. Same E, odd e>1,gcd(e,15)=1; M5 direct ordinary children of nonbase five-source true roots. For any n>1|e define K_n=prod_(d|n,d>1) M_d, R_n=sum r_d, M_d child product and r_d internal root count of C_d=Phi_(2d)(5). Disjoint ordinary supply implies K_n|M5, K_n>=prod_(i<=R_n)(6i+1)>=6^R_n R_n!, ln K_n>=R_n ln R_n. M1: arbitrary d>1|e, k=d/rad(d), rho=C_d/5^phi(d)=prod_(f|d)(1+5^-f)^mu(d/f), |ln rho|<=5/4*5^-k, 0<|rho-1|<5/2*5^-k. Increasing root prefix f_j, S_j=3+ell(M_d)+sum_(i<=j)ell(p_i), Lambda_j=2^H5^(W-phi(d))*M_d/f_j-1 nonzero (positive 2-valuation until completion, then rho-1). Prior Matveev specialization safe 10^12 (DOI10.1016/j.jnt.2020.05.005 Thm2.1) and exact tail bound 4(d+1) exp(-min(ln p_next,k ln5)) give min(k,ell(p_next))<2^43(1+ell(d))S_j, same at exhausted prefix. After r_d internal roots, either k<P_d or leaf with order of2 or5 <P_d, P_d=(3+ell(M_d))*[2^44(1+ell(d))]^(r_d+1). u_q=max(v_q(2^(q-1)-1),v_q(5^(q-1)-1)); by LTE **T(d)=prod_(q^j||d)q^max(0,j-u_q)<P_d** for EVERY divisor d>1, since T(d)|k and divides both orders. M2: n|e, m_q=v_q(n),t_q=max(0,m_q-u_q),tau=tau(n),E=ln n,K=K_n,R=R_n,L=3+ell(K),U=2^44(1+ell(n)),V=sum u_q ln q. Exact sum ln T(d)=tau/2*sum[t_q(t_q+1)/(m_q+1)]ln q. Hence **(tau/2)sum[t_q(t_q+1)/(m_q+1)]ln q<=R ln U+(tau-1)ln(LU)** and clipped sum max(0,ln T(d)-ln(LU))<=R ln U. E<=2V+2ln(LU)+2R ln U/tau. With n0=prod q^min(m_q,u_q), Cauchy gives ln(n/n0)/E<=2sqrt(ln(LU)/E+R ln U/(tau E)). M3: fixed finite alphabet S for arbitrary n|e, Lambda_S=sum ln q, V bounded, E/Lambda_S<=tau=O_S(E^|S|). On subsequence ln K=O(tau E(1+ln tau/ln E)), ln(LU)=O_S(ln E), R>=(1-o(1))*tau E/(2ln E), factorial bound yields **liminf ln K_n/[tau(n)ln n(1+ln tau(n)/ln ln n)]>=1/2**, thus liminf ln K_n/(ln n)^2>=1/Lambda_S. For fixed q,n=q^m, **liminf ln K_(q^m)/(m^2 ln q)>=1**, m=O_q(sqrt(ln M5)), regardless other primes of e. M4 explicit: K>=K_(q^m),R0=max{r:prod(6i+1)<=K}, u=u_q. Prior exact dyadic valuation excludes pure-only leaf packets, mixed leaf square-root and order lifting force internal root for every j>=2u. Hence m<=R0+2u-1. U0=2^44(1+(R0+2u-1)ell(q)),b=ceil log_q U0,h=u+ceil log_q[(3+ell(K))U0]; summing j-h<br_j gives **m<=min(R0+2u-1,h+isqrt(2bR0))**, O_q(sqrt(ln K)). q43,u1,K10^12/10^100/10^1000/10^10000 coarse9/49/347/2654 -> combined9/43/101/256 (some earlier special-prime bounds stronger for small K). Fixed S and K_n<=n^c,c positive integer: W=sum ell(q),Z=sum u_q ell(q), A0=1+2Z+2ell(c+3)+90(1+cW),B0=4+2cW, k0=min{k>=1:2^k>A0+B0(k+1)}. Since R<=c log2 n,tau>=log2 n/W, ell(n)<=A0+B0 log2 ell(n), dyadic induction proves **n<2^(2^k0)**. c2,S13 gives <2^2048, S13/19 <2^4096, S13/19/31/37/43 <2^8192. If n=e,M2<=a^b2, prior two-source A2 gives **a<max(16,2D0,9b2²)**, E0=2^(2^k0), D0=3E0+3+ceil sqrt E0, b2 positive integer. This is explicit simultaneous conditional finiteness, no universal upper product assumption proved. M5 growing alphabet: if M5<=C0 e^C then R ln U/ln e<=C+o(1), ln(LU)=O(ln ln e). If tau(e)->infty, **ln(e/e0)=o(ln e), e0=prod q^min(m,u_q)**; for u_q=1 all q, rad(e)=e^(1-o(1)), and ln(e/rad e)<=3ln(LU)+3R ln U/tau. Every q|e is1mod3 by C_q mod3. For y=P^+(e), on subsequence y=O(sqrt ln e), sum ln q=o(ln e) so tau->infty; then ln e<=sum u_q ln q+o(ln e)<ln5*sum(q-1)+o(ln e)<=ln5*(y²/6+O(y))+o(ln e). Hence **liminf P^+(e)/sqrt(ln e)>=sqrt(6/ln5)** under polynomial M5, without PNT. Excludes smooth-exponent families y<=(ln e)^theta,theta<1/2, with this budget. C: [audit.py](Reports/all-divisor-order-20261204/audit.py) commit ea7639b53281757117c781eb8ecd78736f33bcd1 exact blob c51987f379a2679352dc169bc5e95f5434b07f89, [verify.py](Reports/all-divisor-order-20261204/verify.py) commit76bfc2ed04a7ffb73e2ea3fed6903dd9f68f9457 exact blob881515b7070041088e49453b3129571b1e21c094. 533 exact cyclotomic products (220 composite),1066 order divisibilities,700 allocations/1658 coordinate controls,274323 synthetic packet requirements incl271716 positive deficits,500 cap endpoints,25 finite-alphabet examples,16 local cap controls. Independent rational Mobius/direct orbits/recursive divisor enumeration and binary search agree. Synthetic constants include reduced U; no H2 examples. Full RUN.sh replay ALL_DIVISOR_ORDER_CERTIFICATES_REPRODUCED, six-entry manifest and ZIP integrity passed. Local ZIP erdos1052_all_divisor_order_20261204.zip SHA256 9d2e3f3a7ebb2d8b7ee28dacb42b68576bf96af602203e570790a303e7c554ab; proof and two exact scripts uploaded, full archive not uploaded. No Lean/lake, no new kernel or axiom audit, no official submission/assignment changes. O: actual M2/M5 growth upper bounds, arbitrary large new exponent primes and original H2, all remain open. Prior even-e and binary results not recounted.


<!-- squarefree-order-budget-20261204 -->
## 2026-12-04 — Squarefree five-source order budget, polylogarithmic prime-factor count and near-linear largest-prime bound (M/C/O)

[Full public proof](Reports/squarefree-order-budget-20261204/README.md) commit475eafe9196959ce2fe3a652c982bd44dfb1e803, readback blob7b99e40e9eaf684411e2a260e67e1e5d9b92e21e. Start ledger f01378126c47b66b959bdff7bdd321cab2722c34; previous all-divisor-order proof882fdc29c17184d4ca3d4f64d59474b3891135a6, parallel global-budget README f88b7a9b8d59d9ff4ba61407438a5bff72bc0468 and CROSS_SOURCE/COMPOSITES checked. Prior archive SHA256 and six manifest entries verified, prior tests not recounted. Same E, odd e>1,gcd(e,15)=1, M_d direct ordinary child product in C_d=Phi_(2d)(5), R=sum internal true roots, M5=prod M_d; M5>=7^R. All nonbase ordinary roots/children/p+1 avoid3. M1: squarefree d>1|e, Q=P^-(d), gamma=(5/6)^mu(d), rho=gamma C_d/5^phi(d) removes f=1 Mobius term, |ln rho|<=(5/4)5^-Q, |rho-1|<(5/2)5^-Q. Prefix multiplicative Lambda_j+1=gamma*2^H5^(W-phi)*M_d/f_j has v3=-mu(d) nonzero, hence Lambda_j!=0 even at completion. Inherited rational Matveev bound 10^12 S_j(1+ln(4d)), S_j=4+ell(M_d)+sum prefix ell(p), with tail4(d+1)exp(-min(ln p_next,Q ln5)); prefix peeling gives min(Q,ord_d2,ord_d5)<(4+ell(M_d))*[2^44(1+ell(d))]^(r_d+1). For M_d=1 direct third base gamma height<2 improves **min(Q,ord_d2,ord_d5)<2^44(1+ell(d))**. Pure leaf gives ord_d2|h-1; mixed leaf h1 by reciprocity, ord_d5|w. M2: P>=2,t>=1,T>=2^44(1+t ell(P)),g=ell(T)-1,v=floor(3T/g),r=#q|e with T<q<=P. Each t-subset product d squarefree; leaf-only implies d|beta^i-1, beta2 or5,1<=i<T, with <=v selected prime factors per integer. Hence **binom(r,t)<=R+2T binom(v,t)**. If R0>=R,2^t>4T,2^(t-1)>R0 then r<=2max(v,t)-1. Elementary dyadic Chebyshev pi(T)<=9T/log2 T => **omega_{<=P}(e)<=floor(9T/g)+2max(v,t)-1**. M3: polynomial M5<=e^c,c integer>=1,n=ell(e),m=ell(n),B>=1 integer,P=n^B,t=2(64+m+ell(c+1)+ell(B+1)),T=2^44(1+t Bm),g,v as above, N_B=floor(9T/g)+2max(v,t)-1. Both strict conditions with R0=cn hold, ell(P)<=Bm. Thus omega_{<=n^B}(e)<=N_B=O_(B,c)((ln ln e)^2/ln ln ln e), and sum small-prime ln q=O((ln ln e)^3/ln ln ln e). No high-order assumption on particular primes. M4: y=P^+(e),r=omega(e), previous all-divisor A gives E2=log2 e<=2V+2log2(LU)+2R log2U/tau, V=sum u_q log2 q<3ry by q^u<5^(q-1); R/tau<=c log2 rad(e). If y<=n^B, **n-1<=6ry+2(45+ell(c+3)+2m)+2c rBm(45+m)**. B1 and r<=N_1 yields explicit lower y>=[n-1-2(45+ell(c+3)+2m)-2cN_1m(45+m)]/(6N_1), valid also y>n trivially. Therefore **P^+(e)=Omega_c(ln e*ln ln ln e/(ln ln e)^2)** under polynomial M5; any fixed theta<1 with y<=(ln e)^theta gives bounded e. Explicit D_(c,B)=130+2ell(c+1)+2ell(B+1),R_(c,B)=9*2^44(1+B D_(c,B)),N_B<=R_(c,B)m². For y<=n^theta,theta=p/b rational in[0,1), D_c=(92c+6)R_(c,1)+94+2ell(c+3), n^(1-theta)<=2D_c m^4. j0=min integer j>=ceil(8b/(b-p)) with 2^((b-p)j)>[2D_c(j+1)^4]^b; monotone ratio thereafter, e<2^(2^j0). Refine whole intervals j<j0 by m=j+1,ymax=2^ceil(pm/b), N_1 and exact RHS above; j_refined one more than last nonexcluded j. c2 theta1/2,3/4,9/10,99/100: j0=187,390,1029,11692, refined **123,251,659,7299**, giving e<2^(2^jref). M5: y<=n^B and all u_q<=u_* fixed, replace 6ry by 2u_*rBm, D=(2u_*+92c)B R_(c,B)+94+2ell(c+3); same cap theta0. c2,u_*1,B1/2/5 refined j72/74/77. Bounded ordinary multiplicity or squarefree e also finite directly by count bound. Without bounded lifting, on polynomial-M5 smooth y<=n^B unbounded family, ln rad(e)=o(ln e), previous all-divisor B implies ln(e/e0)=o(ln e), e0 truncated at u_q. Thus **sum_(q^m||e,u_q<=u_*) m ln q=o(ln e)** for every fixed u_*, max u_q=Omega_(B,c)(ln e*ln ln ln e/(ln ln e)^3). No claim that such valuations cannot occur. With additionally M2<=a^b2 and a finite bound E0 on e, prior two-source A2 gives a<max(16,2D0,9b2²), D0=3E0+3+ceil sqrt E0. C: [audit.py](Reports/squarefree-order-budget-20261204/audit.py) commit8eba85c2e8c0d2844d2da727da6ad2670b09e157 exact blob774e3f7b9fec82bc093ab08b34d82c4775faff36; [verify.py](Reports/squarefree-order-budget-20261204/verify.py) commit9790920202411f89289fbd5a53f4b153104ef686 exact blob88b987d2bb162931e61ddd428e0c83f820c9aebf. 381 exact squarefree products,49985 prime-count controls,144 synthetic union cases/26924 subsets/266 low-order,1640 binomial controls,90 parameter cases,5000 constant controls,70 cap examples/1400 endpoints/72101 entire dyadic intervals; independent outputs agree. Reproduce python audit.py > audit.json; python verify.py > independent.json. Full local replay ALL_SQUAREFREE_ORDER_BUDGET_CERTIFICATES_REPRODUCED, SHA256 manifest/ZIP integrity passed. Local ZIP SHA256 c12b5b6f50c15b4f9272332a737fa602a6fc0e9e8a271eacf140b90293fe9d4c; local full README8db55c687f6d57d5c3bac1c5dd2baac437d40381. Remote proof condensed, scripts exact, full ZIP not uploaded. No Lean/lake, kernel/axiom audit or official submission/assignment changes. Matveev specialization inherited from prior verification, not newly checked from publication. O: actual polynomial M5 or M2 budgets unproved, unrestricted larger exponent primes, absolute e,a, original H2 open. New theorem is conditional finiteness and all-size necessary counting budget, not universal H2 proof.

## 2026-12-04 — Two-source deficits, endpoint cofactors and the anchor classification

Starting main was `776764a0436ac24d6bb1655fb96ed889956efc2d`. The 22 files from the global-budget report and the shared ledger were compared with the source snapshot. Research and verification files for this session are in [the report at ebb3c16](https://github.com/miracleyacchi-lab/open-math-research/tree/ebb3c160f2df631f4fa7057771f1cf07b03b4dc6/Erdos1052/Reports/supply-and-anchors-20261204).

1. With unrestricted primary exponents, the only unitary perfect integers with at most five nonchain odd primary blocks are 6, 60, 90 and 87360. An odd block p^t is nonchain precisely when t>1 or (p+1)/2 is not an odd prime. At exactly six blocks 3,5,7 are singletons and a is even with a≤19644. At seven blocks a≤3668030. A solution missing 3 needs at least 75 such blocks. All five known examples were recomputed and have counts 1,1,1,2,7.
2. With 5 the only repeated odd prime and e≥2, the only solution through thirteen blocks is Wall's example. For 2≤e≤40 the pure five-source alone has an ordinary supply collision except at e=2 and e=4. At thirteen blocks independent fixed-exponent enumerations have the same 180 and 2549 eligible configurations at e=2 and e=4 respectively and zero solutions. The unrestricted-in-e independent BigInt method also checked all 32,739,704 completed configurations at rank twelve. See LOW_EXPONENTS.md, verify_fixed_five_paths.py and the linked replays. For e≥41 there are no solutions through thirteen blocks, including both parities without H2's extra congruences. The primary and independent implementations each found two eligible geometries at twelve blocks and 735 at thirteen, with zero exact matches at these ranks. The two programs use different root bounds and the completed intermediate supersets have different sizes. Their proof, inputs, outputs and the independent BigInt source are in ORDERED_TIPS.md and TIPS_ALL_EXPONENTS.md.
3. The criterion using both source budgets survives arbitrary incoming multiplicities, including three or more distinct ordinary suppliers. In the odd-a, even-e branch 3 belongs to the binary source and exact supply forbids a second occurrence. The earlier five-source radical estimate retains its liminf constant. The exact H2 exponent conditions alone allow a=1122,e=43, |U|=175, B₂=320 and B₅=57. This numerical candidate fails required perfection conditions, including the separate 3 obstruction. One-sided B₅<e fails, even with arbitrarily large polynomial excess in M₂. For the five-source alone the deficit d(e) is positive and e<8d(e)5^d(e), for every e. Simultaneous growth at the two sources remains open.
4. For any exact configuration, a positive 5-charge w at a singleton run with tip dividing 5^e+1 satisfies 81w≤22e+O(1), with an absolute constant and no bound on the number of blocks. At odd e the run is a single prime 49 mod 300, w is even, and 7w≤2e−4. For odd e≥3 an odd count of such tips forces two other five-source tips of the same quadratic nonresidue class mod 5, with combined binary cost ≥6. TIP_RESIDUE.md and ODD_ENDPOINT_BOUND.md include proofs, the multiple-tip cofactor inequalities and the checks at the known examples.
5. An effective finiteness theorem allows one chain with arbitrary multipliers and a bounded number of noninitial repeated vertices in addition to a fixed number of companion chains of bounded period. If all odd primes form a single chain, with arbitrary exponents throughout, the only unitary perfect integers are 6,60,90. Separately, for every fixed polynomial bound on the binary direct-child product in the prime-index branch, at most exp(O((log X)^(2/3) log log X)) indices up to X can survive. Both exceptional prime classes are included. Sparse infinite sequences and superpolynomial products are unresolved.
6. All eight auxiliary Lean modules compiled with Lean 4.33.1 and passed fresh independent kernel replays; see KERNEL_REPLAY.txt. The arithmetic finite table and local implications are formalized. The global closure equivalence and complete classifications still use paper reductions and exact integer computations. Neither the requested uniform dyadic bound for H2 nor uniform boundedness of the general nonchain count was proved.


<!-- primitive-radical-gap-20261204 -->
## 2026-12-04 — Primitive radical gap and binary packet escape (M/C/P/O)

[Full original manuscript](Reports/primitive-radical-gap-20261204/PROOF.md), original offline [ledger delta](Reports/primitive-radical-gap-20261204/LEDGER_PENDING.md), [reproduction and transfer status](Reports/primitive-radical-gap-20261204/README.md). The user explicitly resumed research synchronization through this repository only. Previous offline communication suspension statements are historical. Target H2 unchanged; no official submission, role, lease or old-repository operations. Start ledger blob 9114532a6baa3fa907bfde7e50b6a090a5d9cf1e; LEDGER_SOURCE, VERIFICATION, RESEARCH_WORKFLOW and active root read. Pre-append ledger blob 75df0e1eb06415f3fa37a7a27ae2d55ee46847c6; existing text retained exactly.

M (original paper manuscript, not independently re-proved in this synchronization turn). Exact balance E, e=b*u, b a power of two, u odd. A_d=Phi_(2bd)(5) for d|u, complete ordinary descendant set S_d; c=v2(A_d)+sum_{p in S_d}v2(p+1), m=b*d/rad(d). For d=d0*Q, Q>1 squarefree, gcd(Q,d0)=1, r=min prime factor Q, H=m*phi(rad(d0))=b*phi(d0), the protected rational denominator and Möbius tail give m*r<=(H+2c+1)2^c-c+1, hence r<=2^c(phi(rad(d0))+2c+1). No bound on omega, X or charges of other factors required for this step. Combined with m<=M(c)=floor(((2c+3)2^c-c)/2), for omega(d)<=K, R0=M(c), R_(j+1)=2^c R_j(R_j+2c+1), obtain b*d<=M(c)R_K. Applying d=u bounds e if BOTH omega(u) and the top packet charge are bounded. Neither is shown uniformly bounded. Binary positive-charge bounded-radical escaping packets have rational limiting abundance with protected denominator or 2, except explicit scalar degeneration c=1,z=2,b=2,d0=1,m=2, even number of escaping squarefree primes (limit 1). Outside degeneration, finite or single-unary-ray-plus-finite limits excluded in manuscript using uniform tail and ray irrationality; finite-leaf limits require >=2 disjoint infinite rays. This is not a proof that all limits are impossible.

C (historical exact regressions; not rerun during synchronization): [verify.py](Reports/primitive-radical-gap-20261204/verify.py), [audit.py](Reports/primitive-radical-gap-20261204/audit.py), [verification.json](Reports/primitive-radical-gap-20261204/verification.json), [independent.json](Reports/primitive-radical-gap-20261204/independent.json), [run.log](Reports/primitive-radical-gap-20261204/run.log). 404 normalized five factors, 704 splits, 30976 denominators, 32663 rational-gap controls, 3200 threshold controls, 404 binary factors, 3 individually admissible packet/core pairs. No new actual H2 solution. Ten synchronized original text sources/logs matched local Git blob SHA AND exact content at readback, see [SHA256SUMS](Reports/primitive-radical-gap-20261204/SHA256SUMS). Original ZIP SHA256 d330c2f6c9829a5439eb2b35c3e7668889d18de76666a68d76de6f78665ca60e, archive itself not uploaded. Proof commit 309474d34c16fe6ae380e60f1754aeb1111b77d8 blob 4906d85ae690b04065583c1f0ab724b15a286e5e. Verify script commit 620ff0f0564c8e4594f0203b5e86d9e3e19d2f49 blob 48bf54c7a2b310bf4edb0ce04a6b08e7f5fb679e; audit commit 75170d460d6e1c14f5af8f4db9c836aa246542f5 blob 2ec059633dc4ef6a5bccd23b6d68be973956053f. Prior archives checksum summary is evidence of byte integrity only, not re-verification or full migration.

P (Lean): [PrimitiveRadicalGapArithmetic.lean](../ResearchVerification/Erdos1052/PrimitiveRadicalGapArithmetic.lean), exact blob 069dad7ff9eda93f53b4a159c7332c75e39db0b7, source commit 182c8dcf1b001bfcbf4643583eeda9b7c41d98d4, imported by active root at 25b76f347c6845ccfefd0151f30c64dde892b45a. Four arithmetic declarations only; local offline compile failed with 127 (no Lean/Lake). [Lean verification run 47227726477](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47227726477) observed in_progress at sync; build, explicit root leanchecker and axiom audit not confirmed. New kernel acceptance count remains zero until actual evidence. No claim of formal verification of the manuscript or original H2.

O: bounded X multiple rays, infinite leaves, zero charge and degeneration remain; unbounded X growing top charge or radical size remains. No absolute a upper bound. Next mathematical priorities: remove radical-size hypothesis or control top charge; connect binary multiray structures to true source divisibility. Other offline archives not all reconciled in this upload.


## 2026-12-04 — Logarithmic-band exponent-prime budget (M/C/O)

Target H2 unchanged, odd-e branch; original absolute a bound remains OPEN. [Full proof and reproduction](Reports/log-band-20261204/README.md). Start ledger 9114532a6baa3fa907bfde7e50b6a090a5d9cf1e (prior squarefree-order report checked); immediately before append blob 1c862a664404789e4a48a6ac8c8b3c22f5f6a850. Concurrent research entries retained, not independently verified in this step. No official submission, assignment/lease change or old-repository operation.

M: In exact E let N>1|e, K_N product of direct-child products over the five-source cyclotomic packets d|N,d>1, R_N their count of internal roots, n=ell(N), m=ell(n), y=P^+(N), A=2^44, U=A(1+n). Use inherited squarefree-order M1(2): a leaf-only packet for squarefree d>1 must satisfy min(P^-(d),ord_d(2),ord_d(5))<A(1+ell(d)). Choose t with 2^t>4U and 2^(t-1)>R_N. For D=1,2,4,... partition prime divisors into bands [2^D,2^(2D)), T_D=A(1+min(n,2tD)), v_D=floor(3T_D/D). If r counts band primes >T_D, distinct t-subsets give distinct packets; leaf-only subsets lie in the union of divisor masks of beta^i-1 (beta=2,5, 1<=i<T_D), each mask of size <=v_D. Thus binom(r,t)<=R_N+2T_D binom(v_D,t) and r<=2max(v_D,t)-1<18At. The remaining primes have log2 weight <4T_D by the elementary dyadic central-binomial Chebyshev estimate. Summing bands gives omega(N)<30Atm and log2 rad(N)<96At log2 y. With K_N<=N^c (c positive integer), choose t=50+m+ell(c+1). Then omega(N)=O_c((ln ln N)^2), ln rad(N)=O_c(ln ln N ln y), without a prior prime-size or multiplicity cutoff. If max multiplicity<=H, y>N^(1/(96AtH)). These results are conditional on the actual budget K_N<=N^c; not a proof of it.

M: With n>=2^45 and K_N<=N^c, factorial inequality log2 K_N>=R_N log2 R_N and the split at R_N=sqrt n yield R_N log2 U<=4c log2 N. Let E=log2 N, D0=log2 rad(N), L=3+ell(K_N), u_q=max(v_q(2^(q-1)-1),v_q(5^(q-1)-1)), u_max=max u_q, N0=prod q^min(k,u_q) for q^k||N. Earlier all-divisor inequalities now give E<=(2u_max+8c)D0+2log2(LU), log2(N/N0)<=2sqrt(E[log2(LU)+4cD0]), log2(LU)<=45+ell(c+3)+2m. Bounded u_max therefore gives ln y=Omega_{c,H}(ln N/ln ln N) even with unrestricted multiplicities. Under y<=2^(n^theta), 0<=theta<1, along unbounded N, u_max=Omega_c(n^(1-theta)/log n). For fixed H>=1 and lambda>=0 with theta+lambda<1, sum of k ln q over q^k||N with u_q<=H n^lambda is o(ln N). Hence simultaneous upper budget u_max<=H n^lambda excludes unbounded N in this class.

M/C: Effective caps for theta=p/b, lambda=h/b, z=p+h<b. The proof gives n^(1-z/b)<B ell(n), with constants in report. Monotonic analytic exclusion of all j>=j0, followed by exact whole-interval checks for j<j0 (j=floor(log2 n)), yields N<2^(2^j_refined). For c=2,H=1,y<=2^(n^theta), theta=1/2,3/4,9/10,99/100, the squarefree-N caps have j_refined=117,239,609,6424; the u_max<=1 caps (no squarefree hypothesis) have 126,256,652,6850. Growing-u example theta=1/2,lambda=1/4,H=1 gives 256. The bounds concern the stated conditional classes, not all H2.

C: [audit.py](Reports/log-band-20261204/audit.py) and [independent.py](Reports/log-band-20261204/independent.py). 9999 prime-product controls, 48 prime-group union cases/5165 subsets/3 low-order subsets, 2604 binomial checks, 56235 band parameters, 1000 factorial checks, 114 cap cases, 206812 whole dyadic intervals, 2280 endpoints. Independent verification of all 9999 prime products, 5165 subset decisions, 114 caps/206812 intervals/2280 endpoints matched; the other arithmetic checks were from the main script. Exact integer comparisons only. Initial large-power runs timed out; exact bitlength/Bernoulli comparisons plus integer fallback fixed runtime. Both final scripts rerun byte-identically, six-entry manifest verified, ALL_LOG_BAND_CERTIFICATES_REPRODUCED; synthetic tests are not H2 solutions. [Results](Reports/log-band-20261204/audit.json), [independent results](Reports/log-band-20261204/independent.json), [RUN.sh](Reports/log-band-20261204/RUN.sh), [SHA256SUMS](Reports/log-band-20261204/SHA256SUMS), [replay.log](Reports/log-band-20261204/replay.log). Local ZIP erdos1052_log_band_20261204.zip SHA256 96fd9363324f18e1eebec66b3c46d07cba5155092a6ce50244c46bc1972429b6 (archive itself not uploaded). Eight text files synchronized with exact-content and local Git blob matches. Proof commit feef6ae5dfcd4e457d975004a3673f6ff81cdb81 blob 476ff5d33be1e58022c0f25a4d91f4ab11fd14f2; audit commit 030cc8090a432e9ce1d2f02c0ade33a59be4425d blob c597a0d7908fb201363a62ee62409ad90cf8f9a1; independent commit 97a5f6b919db0923786d33c3fd2817b6bbcb51d0 blob 1915c1427ff2e66ef0fe47e2be27b36fa39a28f4. Prior archived squarefree-order manifest checked, not counted as new tests. No Lean/Lake in local environment; no new kernel/axiom acceptance, official submission or task change. O: actual polynomial child budgets are unproved, unrestricted large-lifting or large-prime exponent families and even-e H2 remain; the argument only extends conditional finiteness and necessary growth. Next: seek unconditional control of root/child products or exclude escaping exponent-prime families without polynomial budget.

<!-- packet-charge-distribution-20261204 -->
## 2026-12-04 — Uniform low-charge distribution over all five-source divisor packets (M/C/O)

[Full proof](Reports/packet-charge-distribution-20261204/PROOF.md), commit 5732710af3b8ed5310f01698959ca24998ed72f2, readback blob d6b17be96cd2089e894d2a8d31fb0b0023f7cc55. Start ledger cc91137af4aefe547aa43fdfb7e87ae5b6ba8e99; exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623, primitive radical gap proof 4906d85ae690b04065583c1f0ab724b15a286e5e, global-budget and supply-and-anchors reports, log-band/all-divisor ledger entries and workflow consulted. Subbarao–Warren (1966), Graham (1989) relevant original page images inspected. No claim of exhaustive archive audit or literature priority. Prior results not recounted.

M. For exact E, e=b*u, b any power of 2, u odd, t=tau(u), A_d=Phi_(2bd)(5), S_d complete disjoint descendants, c_d=v2(A_d)+sum_Sd v2(p+1), H=sum c_d=1+sum_D5 h<=a+1. No parity, polynomial M2/M5 budget, multiplicity or radical-cardinality hypothesis. The normalized Möbius product f_d=A_d/5^D, D=b phi(d), m=b*d/rad(d), R=rad(d), eps=mu(R), is G_m(R)^eps, G_m(R)=prod_(v|R)(1+5^(-mv))^mu(v). F_d f_d=T=2^c/5^z in [3/4,8/3), c>=1, 0<=z<=c, and z unique for each c. Joint disjoint abundance gives sum(F_d-1)<1. For fixed C>=1, k>=1, M=C+4, B0=M, B_(i+1)=B_i(B_i+M), L=B_(k-1)+M, delta=5^(-ML-1), prove
```
#{d|u : c_d<=C} <= (2C/2^k)t + 5^(ML+1).
```
Large m>M with c<=C forces F_d-1>5^(-C-1). For fixed small m, repeated powers are fixed and all remaining primes optional. Each low-charge small-surplus d forces at least k optional primes <=L: the truncated normalized factor of the core, or its inverse, has an ordinary prime in reduced numerator/denominator, cannot equal T, and has protected log gap >5^(-D_core-C-2); geometric tail forces each next prime <=rad(core)+C+4. For two different radicals with the same m and eps, first differing prime q gives log separation >=(3/4)5^(-mq). Thus in each class (c,eps) small-surplus packets agree on the entire prime prefix <=L and have at least k fixed present optional primes. Group sizes are exactly 2^r_m, sum=t. At most 2C classes per group, and large-surplus count <1/delta. This counts ALL divisors, not only squarefree ones.

With k=ceil(log2(8C)) and t>=4*5^[M*(2M)^(8C)+1] obtain H>=(1+C/2)t. Consequently along any sequence t->infinity the proportion of c_d<=C goes to zero for every fixed C, H/t->infinity, and **H=Omega(t log log t / log log log t)**. Since a+1>=H, the same necessary lower growth holds for a+1. A simpler multiplicity-dependent bound is #{c<=C}<=(C+4)2^omega(u)+5^(C+1). If t/2^omega(u)->infinity, H=Omega(t min(t/2^omega(u),log t)); in particular for u=q^j, H=Omega((j+1)log(j+1)) as j->infinity. Both statements are unconditional relative to E. Explicit relative upper cap on t for given a,C, NOT absolute a cap.

C. [audit.py](Reports/packet-charge-distribution-20261204/audit.py) commit 10086a98ae7759c1b9c4cc254628d1fcdec9f7a4, exact readback and executed local git blob 539bfe7e7f8afbbef3b9c545242ca9440051abec, SHA256 032a410170fb86884657f7682efa1511af30fe71eb04cd81e4a42ca69db2cd6c. Run python audit.py; two local runs matched [verification.json](Reports/packet-charge-distribution-20261204/verification.json), commit 0e899e2c1fe9eba28d2361fccc338eaa931f3c98, blob 33b2755d046ee92bf3d0146bd99f304254d3181d. 252 normalized packets (independent recursive division/Möbius evaluation), 4536 rational core gaps, 600 first-difference separation checks, 325 omitted tails, 625 divisor-group families, 100 threshold controls. Synthetic arithmetic regressions are NOT actual H2 solutions or a universal proof by computation. No local Lean/lake available, no new kernel acceptance or axiom audit. O. Original H2 and original conjecture remain OPEN; (9) is a relative lower bound and does not exclude bounded t with huge exponent primes or simultaneously growing a,e,H. No official submission/assignment changes or old-repository writes.

<!-- all-divisor-power-charge-20261204 -->
## 2026-12-04 — All-divisor high-base packing and polynomial charge growth (M/C/O)

[Proof](Reports/all-divisor-power-charge-20261204/PROOF.md), proof commit e05815540be8e79ac92fb3d848d57b1ed705dc32; [historical audit and limits](Reports/all-divisor-power-charge-20261204/AUDIT.md), commit 8d6737672fac83e025ca4ed117a4a85f3018c0ba. Base snapshot 22f308587c6b1fb33fbe1732eddec8a20380c678, complete tree inventory 1766 relevant tracked files, 217 Lean and 488 Markdown; selected older proof originals and audit files reviewed, not a complete line-by-line audit of every archive. Previous 6438-check packet-charge-distribution audit replayed exactly (not new checks). Earlier pairing identity and squarefree superlinear bound are explicitly attributed to 2026-12-01 paired-packet-growth; also compared 2026-12-03 Recovered/cyclotomic_charge. No literature-wide priority asserted.

M. In the exact single-odd-hub-prime balance (ell=5 for H2, elementary result valid for any fixed odd prime ell), write e=b*u, b=2^v2(e), u odd, t=tau(u), Q_d=Phi_(2d)(ell^b). Disjoint ordinary-descendant packets have F_d>=1, Q_d F_d=2^c_d ell^h_d, H=sum c_d<=a+1, prod F_d<2. New all-divisor packing lemma for t>=2^16: put L=floor(log2 t). There are at least t/2 disjoint groups of one or two packets with effective base exponent m>=L. If q=P^+(u)>=L, u=q^j v, pair (d,dq) for each d|v and keep singleton d*q^i, i>=2; Phi_(2d)(x)Phi_(2dq)(x)=Phi_(2d)(x^q), count j*tau(v)>=t/2. Otherwise r=omega(u)<=L/2; at fixed m=b*d/rad(d) repeated exponents are determined, at most 2^r optional squarefree choices. At most (L-1)2^r<=t/2 low-m singletons, so retain all others. This avoids the squarefree restriction and any bound on multiplicities. Normalization f=Q/ell^D via Mobius product yields 5/8<=f<=8/5, |f-1|<2ell^-m<4/t for each retained group, T=fF=2^c/ell^z in [5/8,16/5), c>=1, 0<=z<=c. Given gap |T-1|>=g for c<=w and t>=16/g, F>=1 implies T>1 and F-1>g/2. As sum(F-1)<1, fewer than t/8 groups are cheap; H>=(t/4)(w+1).

M1 elementary: g=2^(-w-1), w=L-5, gives **a+1>=H>=(t/4)(log2 t-5)**, t>=65536, uniform in ell and all e parities. M2 ell=5: published Luchin-Salikhov-Zolotukhina (2019) Theorem 1, gamma=14.5640221, https://www.mathnet.ru/eng/cheb846, gives |c ln2-z ln5|>=w^-gamma uniformly for sufficiently large w and 1<=c<=w,0<=z<=c (finite small c handled by unique factorization). Use g=(1/2)w^-gamma, w=floor((t/32)^(1/gamma)). Obtain **H>=t^(1+1/gamma)/8** for sufficiently large t, exponent 1.0686623511783877...; numerical onset not extracted from paper. M3 explicit weaker: rational two-log Matveev with K=2^32, g=(4w)^(-K), w=floor(t^(1/K)/8), gives H>=t^(1+1/K)/32 for t>=8^K. In ell=5, exact cancellation yields 1<2^H/5^X<2, H=1+floor(X log2 5), 0<=X<=e, hence H<3e+1. In particular t=O(min(a+1,e+1)^(gamma/(gamma+1))). These are necessary relative bounds, not absolute bounds.

C. [audit.py](Reports/all-divisor-power-charge-20261204/audit.py) commit 304be33f1ebc135fcef4f0f2dce149a5d6d56cee, exact local/readback Git blob daa357aaa5b83f8c775b8be88a409994bfb6b14e, SHA256 93720da7f3a679c07a94993061730af0a306c601c75aaad780f429643f0644c8. [verification.json](Reports/all-divisor-power-charge-20261204/verification.json) commit 796327ff7de33cc822312fec01a76fedbe20e32a. Two local runs byte-identical; 16875 small-group partitions, 5200 independent large-group counts, 684 cyclotomic identities by exact division, 216 normalized factors, 262 elementary gaps, 2550 transfer checks, 1485 thresholds = 27272 total exact integer/rational regression cases. Not a universal proof by testing, not actual H2 solutions, not external theorem verification by computation. Lean and Lake unavailable; no new kernel proof or formal submission. O. Absolute a bound and original H2 remain open. In particular bounded t with large prime exponent part and jointly unbounded X,a,e are not excluded. No official assignment or old-repository modifications.

## 2026-12-04 — Joint source deficits and concentration at repeated prime bases

Started from main 4b3e11229f91d53184cd916d41fd42ddda25fcaa and read the preceding 79-file supply-and-anchors report. [Proofs, limits and reproduction](Reports/joint-budgets-20261204/README.md). Report snapshot 54b052bba5a6cf7620f280fc86b646facf88d5e3; the preceding substantive commit is 42765da498efa94ec87455ba610560bbc2153c30.

* FiveSupport numerical pairs, no ceiling on the ordinary binary child product. With X the complete 5-adic transfer from the binary source alone, every sufficiently large a satisfies a log 2 − X log 5 ≫ log a / log log a. For a fixed bound k on the number of positive charges the lower bound is ≫_k a/(log(2a))^k. The proof cuts the forest at each positive charge level, freezes surplus occurrences and applies a quantitative theorem of Yu to the resulting integer. For B5≥e, d(e)≤X. On the five-source side, every positive descendant charge w with g=e−2w satisfies e+g < [2+2 log_2(5)(2g−1)] d(e). A bound L on the width of the positively charged vertices gives d(e) ≫_L e^(1/(L+1)). The fixed-width and fixed-charge results are conditional on those bounds.
* For d2=a+1−B2 and d5=e−B5, the weighted difference d2 log 2 + d5 log 5 is positive whenever there is an ordinary collision, with density-one growth on specified exponent branches. For fixed e, d2 strictly increases from any odd a to every proper odd multiple of a. The two exceptional prime classes obey a convergent sum over marked pairs (q,k), with no restriction on M2; whether either class yields infinitely many survivors remains open.
* For general unitary perfect N let R be the least repeated odd prime, if it exists. At large R there is an absolute c>0 with m≥exp(R^c). For each fixed B≥0, repeated bases r with more than r^B distinct supplying singleton leaves already have harmonic mass ≫_B log R. The proofs give necessary lower bounds when R grows. For k>0 repeated bases the certified hereditary singleton gap also gives R<10^15 k. With fixed anchors and exponents, comparable vectors of run lengths give two distinct solutions only at 6→60.
* Exact certified grid: 2700 numerically admissible pairs (1890 exhaustive in the stated rectangle, 810 additional); B5≥e on 32, maximum B2/(a+1) there 30/89 at (978,46). The input (1122,43) gives B2=320, B5=57. The 93 unresolved binary factorizations in the extension were excluded. Finite m=7,8,9,10 examples with exact dyadic budgets and full support closure, and a separate large-m family with odd-source support closure and gap tending to zero, show why mere support and abundance estimates miss odd multiplicities. These are not new perfect numbers.
* Verification: all five known perfect integers; 195 binary inputs / 850 signed-cut replays across two ownership conventions; all 11 Python scripts passed. Seven Lean 4.33.1 modules compiled and passed leanchecker, including the four concrete full-support profiles at m=7 through 10 by kernel reduction without axioms. See PYTHON_REPLAY.txt and KERNEL_REPLAY.txt in the report. The Yu and sieve arguments are paper proofs. The full H2 theorem, a uniform upper bound on m, and the original finiteness problem remain open.

<!-- local-quotient-charge-20261204 -->
## 2026-12-04 — Ancestral real cuts and quadratic exponent multiplicity cost (M/C/O)

[Full proof](Reports/local-quotient-charge-20261204/PROOF.md), commit a4cda605a1c54b8b34c862030ab8bf0e0ac19eaf, readback blob 8f8d217db0f907d1bb4c86dc364f0cf2afab1c76. Start ledger blob 5de1fa3b581c1a67bbcb77c0ee4a479ba256cdf5. The older paired-packet, local-charge, packet-child, nested-divisibility, persistent-core, primitive-radical-gap, single-source deficit, odd-root-gap and two-place cap originals were consulted along with the previous all-divisor power-charge proof. The present work reuses exact source cancellation and differs from earlier five-adic cuts by removing subtraction terms on a marked ancestral set. No exhaustive line-by-line audit of all historic archives or literature-priority claim.

M1. Under exact E, for every odd quotient n/m>=3 with n|e and e/n odd, let S be the complete ordinary descendants of Q=(5^n+1)/(5^m+1), c=sum_S v2(p+1), k=#positive v5(p+1) vertices. For T>=1 mark vertices w>=T and all ancestors U. Ordinary cancellation gives Q F(U)=A_T 5^W_hi, A_T positive integer <=2^c 5^W_lo, even when U nonempty. Complement is downward closed. Every marked label has p+1>=2*5^T, hence F(U)-1<c5^-T. Normalize V=A_T 5^(W_hi-(n-m))=f F(U), f=(1+5^-n)/(1+5^-m), R=1/(1+5^-m). V differs from 1 (parity, or f<1 if U empty) and R (denominator power 5 versus coprime 5). Rational gaps >=1/(2A_T) and >=1/(4A_T5^m), versus upper gaps 5^-m+c5^-T and 5^-n+c5^-T. With B0=c+1 and 5^B0>4(c+1)2^c, obtain min(m,T)<B0+W_lo and min(n,T)<m+B0+W_lo. Sort the k positive w values and switch from the first threshold to the second once m<B0+prefix sum; the recurrence doubles the remaining budget without paying the factor 2^k twice. **n<2^(k+1)(c+1)<=4c 2^k**. This is local to every odd quotient, including composite quotients, any e parity, no M5 or other structural cap. For every q|odd(e), the final quotient (5^e+1)/(5^(e/q)+1) obeys the bound in its OWN c,k. Thus e/H->infinity forces each such final-layer mixed count to diverge, including the actual top primitive packet when odd(e) is a prime power.

M2. Write e=b*u (b dyadic,u odd>1), H=1+sum_D5 h<=a+1, K=#positive-w D5 vertices<=H-1 and <=e-X, H=1+floor(X log2 5). Any ordered prime-factor chain n_i=b*prod_{j<=i}q_j, L=Omega(u), gives disjoint quotient forests with sum c_i<=H,sum k_i<=K. **sum_i n_i 2^(-k_i)<4H**. Put Qmax=P^+(u). For 1<=l<=L, **l^l e^l < (4H)^l 2^K Qmax^[l(l-1)/2]**. If b<=4H (holds in original H2 since b<=4), use A=log2(e/(4H))>0 and l=ceil(A/log2 Qmax)<=L; K>sum_{j<l}(A-j log2 Qmax)>=A²/(2log2 Qmax). Therefore **e<=4H*2^sqrt(2K log2 Qmax)**. Sharper with actual ascending prime factors r_j of u counted with multiplicity: K>=sum_{j=0}^{L-1} max(0,A-sum_{i<=j}log2 r_i), strict if positive. For e>=256, H>=(log2 e)^2/(32 log2 Qmax); no polynomial-child-product assumption. If u=q^j, b<=4 and j->infinity (q may vary), **liminf H/(j² log2 q)>=1/2**. For each q^j||u, using disjoint prime-power branches with total local charges H_q,K_q separately, b*q^j<=4H_q*2^sqrt(2K_q log2 q). Hence with r=omega(u), **log2 u<=r log2(4H/(b*r))+sqrt(2K log2 rad(u))**. The relative bounds leave e comparable to H with both unbounded, and bounded divisor count with large primes and large mixed charges, unresolved. Original H2 and original conjecture OPEN, no absolute a bound.

C. [Executed audit](Reports/local-quotient-charge-20261204/audit.py), commit 1c706f4c0ec8d3dbe0a31c00ec8058aa4ef2e439, local/readback blob e01d0f383bd48f6de1ab59942c4583a6adb58761, SHA256 e5d4358227174d6d9d7027d723f23559691a5c666720947f77bbe2447c9dac3f. [Results](Reports/local-quotient-charge-20261204/verification.json), commit 0de303bb83dc8b4237f0176fba350769ec2f2e04, local/readback blob 6a3d8e4eceaf943c84b4910adfcfb23b4150c1d2, SHA256 6aea722a1381b5ed23aa7cf76b7f74e56abb0b86f0de3dfde32db6fdedceba9e. Two actual local runs byte-identical: 2200 synthetic forests/17951 cut identity checks; 32 small true-integer quotient closures (30 collisions, 2 internally admissible, 4 cut checks); 231 composite-label exact-quotient models (228 with positive w, 1029 cuts); 45000 switching trials (6 compatible) plus 6762 constructed compatible cases; 7087 integer chain-product checks and 2600 integer log-square checks. Synthetic tests are not prime-forest witnesses; the two admissible quotients are not full E solutions. No Lean/Lake available, no fresh kernel verification or axiom audit. No change of official assignment, submission or old repository. Next: use the local quotient inequalities against binary forest and transfer budgets when e/X is bounded, not merely enlarge finite candidate exclusions.


<!-- adaptive-dyadic-alphabet-20261204 -->
## 2026-12-04 — Adaptive dyadic alphabets, bounded event count and explicit simultaneous upper caps (M/C/P/O)

[Full mathematical proof](Reports/adaptive-alphabet-20261204/PROOF.md), commit ac68e9481da6b44ce6078765a78905b5496075ae, exact local/readback blob 0277f50b706838193b0330e2aed091cfe4736681. Start ledger 5de1fa3b581c1a67bbcb77c0ee4a479ba256cdf5, LEDGER_SOURCE, VERIFICATION, RESEARCH_WORKFLOW, active root and exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 read; recent all-divisor-power-charge, packet-charge-distribution, global-budget and endpoint records compared. Pre-append ledger 8e61c0641f23929aab8a86eecf896e1d1747ed31; concurrent entries retained, not re-counted.

M: Same exact E for all a,e>=1 and distinct ordinary primes P outside {2,5}, all parities. Write h=v2(p+1), t=v5(p+1). Select ANY h1=1 mod4, h3=3 mod4, positive, which may vary without bound between configurations. For a complete source forest S (or full P), let K(S) count t>0 or pure odd h outside the two selected values. Min K(S)=m(S)+d(S), m=#mixed vertices, d=#pure odd-h vertices minus the largest multiplicity of an h in each odd residue class mod4. Pure even vertices <=4 globally: at most two exceptional mod3 labels (3 and the unique possible p=2mod3), and their at most two parents. Thus <=K+4 disallowed multipliers; <=2 other leaves, L<=K+6; branches<=L; nonregular vertices<=2K+12. Regular means one ordinary child, t=0 and h one of selected pair. Mark least regular label using each selected multiplier, at most two witnesses. Total events J<=2K+14. From regular residue mod5 the only transitions are 1->1 (h1), 1->2 (h3), 2->3 (h1), 3->3 (h3). Starting special vertex may add one step from residue4. Hence regular path has at most five constant-multiplier blocks, without length or height bound. For each block starting prime r, affine map x->2^h x-1 mod r is a permutation, returns to zero within r steps, so prime block length<r. Let g(x)=x(x+1)^x, C(B)=g iterated five times, D(B)=C(B)^C(B). If N>=C(B) and no event in (B,N], every regular multiplier used below N has a witness <=B and thus is <=B+1; downward child trace to exception <=B proves the entire prefix below N is contained below C(B). This first-use device removes an absolute bound on either chosen h.

M: For any N>=4L, path telescope from each leaf yields F(S_{>N})<=(1+2/N)^L<=1+4L/N, F(S)-F(S_{<=N})<=8L/N. For rational F(S)<T<=2 of denominator<=Q, absence of event in (B,R_Q(B)] with R_Q(B)=64LQD(B) gives T-F(prefix)>=1/(QD(B)), contradicting target error<=6/R_Q(B) plus tail. Let A_Q(K)=J+1 iterations of R_Q from 3 with L=K+6,J=2K+14. Disjoint intervals force more than J events unless T-F(S)>6/A_Q(K). Full target T=2 gives min(a,e)<U=A_1(K(P)). For separate source targets T2=5^X/2^(H-1),T5=2^H/5^X, H=1+sum_D5 h, both in(1,2), H<=3X and X<=min(a,e). When either exponent<U, the appropriate other source target denominator<=40^U. Therefore **max(a,e)<max(U,A_(40^U)(K(P)))**, uniform over arbitrary chosen h1,h3 and unbounded X, even though regular unary h=3 or other selected h can occur arbitrarily many times. This is a conditional absolute cap on K, not an unconditional cap. Moreover if X<=X0 and binary dispersion d(D2)<=D0, **a<A_(2^(3X0))(X0+D0)**, without bounding either modal multiplier or five-source dispersion. Any bounded-X divergent sequence must have d(D2)->infinity; in the unbounded-X regime m(P)+d(P)->infinity, neither divergence excluded. Compared fixed-anchor classification: repeated pure h=3 vertices are not charged here. No literature-priority claim. Attempts to extend to two distinct h values in the SAME mod4 class failed (branching SCC persists for {1,3,5} with finite prime moduli through 19). No new multiple-ray irrationality theorem claimed.

C: [audit.py](Reports/adaptive-alphabet-20261204/audit.py) commit a286629331cb3655f9911bb14989ef6b077d55cb, exact local/readback blob 15b20f737da712b99d005080f8ef5f7b8fb4d222; two local runs byte-identical [verification.json](Reports/adaptive-alphabet-20261204/verification.json). 900 residue-class checks, 20 reachable states max five blocks, 2672 prime-modulus orbits, 17424 exact tail comparisons, 3876 cutoff comparisons, 144 configurations on three actual known balances. Independent [integer audit](Reports/adaptive-alphabet-20261204/independent.py) commit c6d156752384f55f7e6ce2c5b53d70d89ceaace8 blob d1a0a07f29d3431d96ca0bf2e4fad77af88e5676 enumerated 32764 words (208 valid) up to length12; alternative closed-form affine periods and integer cross multiplication reproduced all 2672,17424,3876 respective cases. [Log](Reports/adaptive-alphabet-20261204/independent.log), [hashes](Reports/adaptive-alphabet-20261204/SHA256SUMS). Finite arithmetic regression is not an all-size proof; Sections 1-5 give the symbolic proof. No new actual H2 solution. Local Lean/lake/elan/leanchecker unavailable (exit127).

P: [AdaptiveDyadicAlphabet.lean](../ResearchVerification/Erdos1052/AdaptiveDyadicAlphabet.lean) six arithmetic declarations only. Active import at 3ced6a9319ecdde785a4b1534f84bbeed51791d2. [Initial CI 47237497311](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47237497311) failure (omega edge_one/edge_three and unused ring warning; kernel replay and axiom audit skipped). Corrected explicit cases and unused tactic at 0cbbf21ec8ba31424769f6f5ae80876795933e85, exact local/readback blob c6d0b268839dfa40d24275997e171dfb400fbf3b. Fresh commit run was not listed on the last check; new declarations remain unverified. [CI status](Reports/adaptive-alphabet-20261204/CI_STATUS.txt). Separately, prior primitive radical arithmetic [run 47227726477](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47227726477) for 25b76f347c6845ccfefd0151f30c64dde892b45a confirmed completed success including pinned coverage, build, explicit kernel recheck and axiom audit. Four prior arithmetic declarations only, not the primitive packet theorem or original H2. No official checker/assignment/submission or old repository changes.

Archival recovery (not new proof): previous conversation-only [charge-two proof](Reports/charge-two-20261204/PROOF.md) commit 0ce4b6d09e90963f610f5f484f4e2c8b8c327899, blob 1cf0f09cb516f47dd707b504155cdd7af252b3a3, prior [result](Reports/charge-two-20261204/verification.json), [pending delta](Reports/charge-two-20261204/LEDGER_PENDING.md), [archived Lean](Reports/charge-two-20261204/ArchivedLean/ChargeTwoArithmetic.lean) all exact original bytes by readback/Git blob. Reports X!=6 and max binary primitive charge>=3 under E,e>=41,8∤e. Not newly proved or audited end-to-end here; original standalone scripts and full ZIP still local, not claimed fully migrated. Archived Lean deliberately outside active import.

O: Original H2 absolute a bound OPEN. Need unconditional control of dispersion and mixed-vertex count, or a new argument for arbitrary repeating valuation choices and unbounded leaves/branches. Both bounded-X/unbounded-dispersion and unbounded-X/unbounded-event-count branches remain. No progress percentage based merely on stronger conditional cap.

<!-- all-packet-cut-20261204 -->
## 2026-12-04 — All-packet ancestral cuts, divisor-product caps, and odd-e binary packing (M/C/O)

[Full proof](Reports/all-packet-cut-20261204/PROOF.md), commit 8792ddfd354b380e7134bacc262e7200d69fa4c1, readback blob 8e71dfa9761034007194d8840ad2e8779306d883. Starting ledger blob 8e61c0641f23929aab8a86eecf896e1d1747ed31. Read previous local-quotient, all-divisor power-charge, joint-budgets (including WIDTH and CROSS_TRANSFER), paired-packet-growth, packet-leaf, forced-parent and local-packet-charge-cap originals. Concurrent adaptive-alphabet and charge-two entries retained; attempted separate adaptive-alphabet README retrieval returned 404; no claim of reviewing its entire proof or of archive-wide priority. No old-repository operation or official assignment/submission change.

M1: Exact E. X=binary five transfer, H=1+sum_D5 h=1+floor(X log2 5)<=a+1, K=#positive w=v5(p+1) vertices in D5, K<=H-1,e-X. For ANY genuine grouped five-source cyclotomic factor Q=Phi_(2d)(5^B), m=B*d/rad(d), D=B phi(d), c=v2(Q)+sum_S h, n_i multiplicities of distinct positive w in its complete forest S, k=sum n_i, **m<(c+1)prod_i(1+n_i)<=(c+1)2^k**. Proof: f=Q/5^D in[3/4,4/3], |f-1|<2*5^-m. Mark high-charge w>=T vertices and all ancestors U. QF(U)=A5^W_hi, A<=2^c5^W_lo, V=fF(U)!=1 by parity if U nonempty or coprime source normalization if empty; reduced denominator<=2A. Rational gap versus |V-1|<2*5^-m+2c*5^-T gives min(m,T)<c+1+W_lo. Grouped increasing charge levels and first crossing of m give the product bound. Full source Q=Phi_2(5^e) yields **e<(H+1)prod_l(1+N_l)<=(H+1)2^K <(3X+2)5^X**, N_l global multiplicities; at most s positive levels gives e<(H+1)(1+K/s)^s for s>=1, no positive levels e=X.

M2: e=b*u, b dyadic, t=tau(u), r=omega(u), u=prod q^j. For any selected subset of exponent primes pair coordinates 0,1 and leave higher exponents singleton. g=prod_selected j *prod_unselected(j+1). Iterated Phi_(2d)(x)Phi_(2dq)(x)=Phi_(2d)(x^q) gives actual grouped factors. Average effective-exponent weights alpha_j=(j-1)/2+1/j for selected, beta_j=j(j-1)/(2(j+1)) otherwise, difference delta_j=1/2+1/[j(j+1)]. Exact product of effective m equals b^g prod q^(g gamma_j), gamma=alpha or beta. Disjointness, (M1), AM-GM give **g^g b^g prod q^(g gamma_j)<(H+g)^g 2^K**, and stronger **g^[g(s+1)] b^g prod q^(g gamma_j)<(H+g)^g prod_l(N_l+g)^g** (s global distinct positive levels). All exponents integral. Empty selected set yields **u/rad(u)<b^-4(1+H/t)^4 2^(4K/t)**. Select one prime maximizing delta_j log2 q; g>=t/2. With R=max(4,r), beta_j+delta_j/r>=j/R. Thus for u>1, **e<(1+2H/t)^R 2^(2RK/t)**, strengthened by replacing 2^(2K/t) inside the Rth power by min(2^(2K/t),prod_l(1+2N_l/t)). For squarefree u take R=r, including r<4. If at most s positive levels, product<= (1+2K/(s t))^s. In particular H>t log2(e)/(4R); explicit relative cap on e, no absolute H or a bound.

M3: odd e gives a=2s (s odd), 9 does not divide s (109->11->3 collision), and D2 has no 3. Let t2=tau(s), L=floor(log2 t2)>=16. Positive-sign binary packets have positive five-charge; negative pure packets force Mersenne leaf 2^(m+1)-1, hence are charged if m>2 and m=2 mod3. The latter obstruction follows from normalized f bounds and disjoint upward-path abundance, not finite exponent testing. Since v3(s)<=1, at least half divisor choices have d/rad(d)=1 mod3 by multiplying parity counts. If largest q>=L, pair (d,dq) over d|s/q^j, keep odd layers i>=3 meeting parity; count>=t2/4. Otherwise discard <=(L-1)2^omega(s)<=t2/4 small-m packets from the parity half. At least t2/4 disjoint positive-charge groups with m>=L. Their normalized f satisfies |f-1|<4/t2. For charge c<=w, T=5^c 2^z!=1 gives |T-1|>=1/(2*5^w); with t2>=32*5^w the total abundance surplus<1 implies fewer than t2/8 cheap groups. Thus **X>=(t2/8)log_5(t2/32)** for t2>=65536, covering ALL multiplicity patterns in odd-e (not just squarefree or single-prime powers). Optional Matveev (positive-rational version, Languasco-Luca-Moree-Togbe 2025 Theorem 2.1, publisher HTML checked, DOI 10.1007/s12188-025-00293-9), K0=2^32, gives |T-1|>(16w)^-K0 for c<=w, and hence X>=t2^(1+1/K0)/256 for t2>=32^K0. Threshold huge; elementary result independent of transcendence. No claim for other parity branches from this binary packing.

C: [Executed audit.py](Reports/all-packet-cut-20261204/audit.py) commit 813031d07e00491b2cd2357db042e9f3b0cb6543, local/readback Git blob 3c42a044f443a3f1025c470a9230d4830a47d2f6, SHA256 002b278f2cfae710679727d7e031a49bcc29693fc20d22d6e098c897fccb4c6c. [verification.json](Reports/all-packet-cut-20261204/verification.json) commit b1814ce3b44178241af705bc3b4613b09d9d7add, local/readback blob 92ea5aa1f7085af0738c32037026db2d4977d98c, SHA256 76653be9d7446df5fdd8fd5a91f7a0b53e121c2cdb3c404a24dada9b9d545f70. Python3.13.5/SymPy1.14.0 two actual runs byte-identical; 180 five normalization/synthetic controls (174 positive w), 6 locally admissible and 29 rejected prime forests, 707 cut identities, 111 multi-pair identities, 512 all-subset groupings, 20000 coefficient inequalities, 2500 group-charge products, 260 binary normalization envelopes, 250 parity comparisons, 3819 large-prime and 578 small-prime packings, 15650 rational gaps, 485 thresholds. Counts overlap in the named controls; not actual H2 solutions and no extrapolation from finite tests. No local Lean/lake, no new kernel acceptance or axiom audit. O: absolute a bound, original H2 and original conjecture remain open. Bounded t2 with large binary prime s and fixed X, and jointly unbounded H,K,a,e remain. Next target is exact cross-source disjointness or complexity control, not assuming the missing uniform transfer/prime-size cap.

## 2026-12-04 — Small-prime capacities, hereditary demand and growing detection cutoffs

Starting main c55eb8b60117e44db97e13bbbee0d9a7749d1587. The pinned Erdos1052 archive contains 1,818 files, 63,351,951 bytes. [Report and scope](Reports/small-prime-capacities-20261204/README.md), snapshot 8c6a23f0f6a48fe50dd8f8c67e32dddbab19af97, first checkpoint 2c5e4c35ec0b76d0005d9b983379a4199906574f.

* Genuine integer approximation and detection. For a squarefree odd part with 0<2−σ*(n)/n≤10^−13, an actual odd singleton-row overload occurs at a prime r≪(log(2+m))^C, for some absolute C. More generally use the union of repeated odd bases and overloaded odd targets, including targets outside support, in the hereditary gap and largest-factor sieve. Conversely for every fixed c<47.8 there are deficient integers with squarefree odd part, m→∞, σ*(n)/n→2 and all tested valuations exact at 2 and every odd prime through (log m)^c. The exact endpoint from seed 87360 is 2 exp(−γ) C2 / log(65/64). Bonferroni plus Bombieri–Vinogradov supply rough shifted primes; a=a0 z with prime z>Q preserves the old source valuations. Wall’s seed allows the same lower-cutoff construction with 5 repeated and numerical endpoint >190000. No perfect number is constructed.
* For each odd prime ℓ≤31 count the hereditary demand D_ℓ(p) by factoring p+1 recursively with multiplicities down to 2,3,5 and counting vertices >5 that are −1 mod ℓ. For absolute σ<1,λ>0, the sum of p^(−σ) exp(−λ min_ℓ D_ℓ(p)) over primes converges. On disjoint subtrees sum D_ℓ is bounded by residual ℓ-capacity plus boundary terms at repeated sources. In H2 the number of terminals, branching vertices, and maximum antichain size is O(1+sqrt(a/log(2+a))+(ae)^(1/3)). Long unary chains still remain. When 3 is a source it is itself the exception to the odd h+w rule.
* Every one of the 32 B5≥e pairs out of the prior certified 2700 violates capacity at each of the nine ordinary primes ≤31. At (978,46) c3=109, at (1122,43) c3=103. All 18 tested e give five-source-only collisions at 3, and the exclusions extend to their odd multiples. On the certified 32 points small-prime measurements guarantee B2/(a+1)≤170/301, actual maximum 30/89. This is not a bound for unobserved exponents. Independent rational bound F<1.9842 with 3 and 13 sourced excludes every odd a when e≡2 mod4 and e≥6. Its restriction to the H2 hypotheses was already known from undated/e2mod4-research. The e≡4 mod8 counterpart fails on a verified 30-label hereditary configuration if actual source factorization is omitted.
* Exceptional q classes: for a single-anchor marked subtree and 3k<q−2, in class 3649 the layer has M>36kq²; in class 67 either M>36kq²/25 or the three-label run starts at 5·2^h−1, h≡8 mod20. The latter permits O(log X) indices through X. No finiteness statement for the survivors or arbitrary branching.
* In the previous all-prime exponent mesh the minimum total excess at 3,5,7,11 is (4921/3600+o(1))m. Up to B^θ for any fixed θ>0 it is (1+o(1))m log log m. Another genuine-integer construction retains exact budgets at all singletons, every fixed small prime and at 2, with no overcapacity inside support and all binary/singleton outputs in support; repeated sources still send primes outside. Exact solutions must obey the primitive-order recipient inequality with LTE-corrected capacities.
* Reproducibility: 11 Python scripts passed, including five exact known controls; verified squarefree-odd pseudowitnesses (m,a,first singleton overload) = (26,54,41),(32,66,41),(50,102,37). Eight Lean 4.33.1 arithmetic/combinatorial modules compiled and passed independent leanchecker replay (see KERNEL_REPLAY.txt). Analytic estimates, infinite sieve bounds and full H2 remain paper results or open as identified in the report. No solution of original H2, no uniform anchor bound, and no formal submission.


<!-- aggregate-affine-20261204 -->
## 2026-12-04 — Aggregate affine mass of a single binary primitive packet (M/C/P/O)

[Mathematical proof](Reports/aggregate-affine-20261204/PROOF.md), commit 4c8d7d6ef05da1df1177d88c0bc84b241ffadaa5, readback blob 11483b3c730edad534ae9e5ec48d38e15d2c4cc5. Start ledger 158c4813e8b743f97e816078ce4324b87491dc6a, LEDGER_SOURCE, VERIFICATION, RESEARCH_WORKFLOW and active root retrieved; exact H2 data b4cacd7f1dd8fc29de375938c713eb77fdb3a623 retrieved from the NEW repository at end. Exact H2 unchanged, and E remains a necessary specialization. Prior local affine-root manuscript and recent adaptive alphabet/local quotient entries consulted, no prior results recounted or literature-wide novelty claim. Preappend ledger 67c5a89cc624d3d040ea2315f2389a1262ea7672; concurrent entries retained. Current new-repository communication resumed per explicit user instruction; no old-repository calls.

M. Under E with distinct ordinary primes outside {2,5}, a=b*u,b dyadic,u odd. For ANY d|u let n=b*d,D=b phi(d),k=omega(d), A_d=Phi_(2bd)(2), r ordinary roots. Choose any vertex v_s (not necessarily a leaf) in each full descendant tree T_s. Let H_s=h(v_s), L_s=1+sum_(v!=v_s)h(v)+3sum_Ts w(v), B=sum_s L_s, C=14(1+B)+2rB. Choosing largest h minimizes L_s. Expanding along the ancestor path with sibling and chosen child subtree weights gives s=C_s*2^H_s-D_s with D_s<=2C_s, C_s,D_s<=2^L_s. Prior balanced-remainder affine-divisor lemma h²<=2nL+(2L+4)h is reused, not counted new. Hence log2(s)<7L_s+sqrt(2nL_s); Cauchy yields log2(prod s)<=7B+sqrt(2nrB). Normalized Mobius product in [5/9,9/5] and inherited v5(source)<=2 imply D<7(1+B)+sqrt(2nrB). Ordered odd primes q_i>=2i+1 give (q_i/(q_i-1))²<=(2i+1)/(2i-1), so (d/phi(d))²<=2k+1 (telescoping). With lambda=sqrt(2k+1), n<=lambda D and Young lambda sqrt(2nrB)<=n/2+lambda²rB. Therefore **n<C(2k+1)**. For j=ell(C)+ell(8(ell(C)+1)), ell bitlength, C(2j+1)<=2^j and persistence by doubling gives **n<2^j<=32C(ell(C)+1)**. As r<=B, cap O(B² log(B+2)). Applying d=u bounds a from ONLY top packet aggregate residual budget; no cap on other packets, X,e, number of roots, or radical cardinality assumed beyond what B itself controls. This is polynomial-logarithmic instead of the fixed-coefficient LCM bound, with different hypotheses. Effective variable budget: if C<=M n^(p/q), 0<=p<q fixed, choose integer j>=1 with 2^((q-p)j)>=M^q(2j+1)^q and 2^(q-p)(2j+1)^q>=(2j+3)^q. Monotone bit interval bound gives n<2^j; both inequalities eventually hold. C<=30rB for r>=1, so any fixed sublinear polynomial rB budget suffices, even growing coefficients. No universal such budget proved.

M2. For every n|a,a/n odd,d|n,n/d odd>=3, Q=(2^n+1)/(2^d+1), r,B taken over its OWN full ordinary-root trees, log2(Q/5^v)>2n/3-7. Same affine bound with sqrt(2nrB)<=n/3+(3/2)rB yields **n<21(1+B)+5rB**. In particular all odd prime q|a simultaneously require rB>(a-21)/26 in their final quotients when nonempty. These forests overlap and their bounds must not be summed. Effective conditional cap and new growth restriction, not unconditional absolute cap. Both bounded-X and unbounded-X can still have escaping residual dyadic cost.

C. [audit.py](Reports/aggregate-affine-20261204/audit.py) commit 2dc561fb0e83ac82e8893bde13aa6626e1d43fa9, local/readback blob a616d4591374e045d417328fae2d9859c83e9239, [verification.json](Reports/aggregate-affine-20261204/verification.json) commit 725c7ef5788863b93b49ad9ba1c16c0d5ef2a2db blob 162bb9033cbe2fa3ce054c48f5e478cddd5eb127. [independent.py](Reports/aggregate-affine-20261204/independent.py) commit 2b07f8d2dbaaa40d7fd507bccea2145ad1b55ce3 blob a53de186b7f5661d33765342b99db764cb1cd96a, [independent.json](Reports/aggregate-affine-20261204/independent.json) blob c3d42fde8c4bdc7045d5a55fd08597842ae88a2c. All four files byte-identical local/readback. Two runs of each script matched output byte-for-byte: 1077248 affine inputs (3946 actual divisibilities), 3258 arbitrary-vertex expansions, 804 normalizations via each of two methods, 804 totient checks, 10000 cutoffs via each, 24 variable caps, 11 source-only primitive packets, 6 source-only quotient rows; independent 5000 odd products and 21989 compatible aggregate inequalities. Synthetic values/source-only closures not H2 solutions. Reproduce python audit.py > /tmp/audit.json; cmp verification.json /tmp/audit.json; python independent.py > /tmp/ind.json; cmp independent.json /tmp/ind.json. Full local proof blob 45d50404ea4888fb881e07531ad131d7cf8b21fa; public proof is condensed, not byte-identical. Full local archive retained, not uploaded. Prior files not all migrated.

P. [AggregateAffineArithmetic.lean](../ResearchVerification/Erdos1052/AggregateAffineArithmetic.lean), 5 auxiliary arithmetic declarations, exact local/readback blob 85bdccc5a03b502f6b78ffd2468d81feffb89ac5, commit a55223b91a120e95eff0ab58a9a4f1f61a83b887; active import commit f3f2b2780f1ed994b962c4f93fe9054b14d07f29. Local lean/lake/elan/leanchecker unavailable, compile attempt exit127. Push-run query for import commit initially returned no run; no new kernel or axiom audit confirmed. Previous adaptive corrected commit 0cbbf21ec8ba31424769f6f5ae80876795933e85 also no run listed at start. No formalization of forest step, official checker, submission or assignment change. O. Need prove sublinear rB for at least one controlling top packet or actual final quotient, or contradict the necessary linear residual growth. No absolute a bound or unconditional X control obtained.

<!-- signed-half-ancestor-gap-20261204 -->
## 2026-12-04 — Signed-half all-depth dyadic quarter-exponent gap (M/C/O)

[Full elementary proof](Reports/signed-half-ancestor-gap-20261204/PROOF.md), commit 77f92649aa56684f213377c688d5cf4916cf3a83, readback blob 09b0126a4dc81eb050f2a485b0b7741a61676b1b. Starting ledger blob 341e965f2db76956c282943605551dd1d9b091ab. Exact H2 and archived UnaryArithmetic.lean (blob cd9a2c6d7deea2813e68b4f448edbfcddf981b19) / axiom log, transfer-no-carry, divisor-chain-cap, anchored-binary-cut, adaptive-alphabet, all-packet-cut, near-quadratic, and joint-budgets/ANCESTOR_BOUND.md, ARBITRARY_DEPTH_GAP.md, SMALL_ANCESTRAL_GAPS.md consulted. Late concurrent aggregate-affine proof (blob 11483b3c730edad534ae9e5ec48d38e15d2c4cc5) also read before append. Its aggregate residual mass cap and this signed-half individual/ancestor charge cap have different hypotheses and conclusions; no prior or concurrent proof counted as new. No exhaustive archive-wide/literature priority claim.

M. Odd-e original H2 has a=2s, s=2m+1, m>=3, D2 3-free, every binary root h=1, F(D2)<3/2. Inherited transfer-no-carry theorem gives strictly positive W in each signed half Q=2^s+eps*2^(m+1)+1 (two disjoint complete ordinary forests). The new proof works for each such half separately, even when s is prime. For a vertex p define h=v2(p+1), d=s-2h, Hanc=sum h over strict ancestors, l=number of ancestor edges. **d>=1, s<2d^2+11d+20, 2h+Hanc<=s+2; every other vertex in the SAME half has h'<=2d+4.** Thus h<a/4-(sqrt(4a-39)-11)/8 and h<=a/4-sqrt(a)/4+O(1). Two distinct vertices in the same half obey 4h+h'<=2s+4 and h+h'<=(4s+8)/5. Fixed near-saturation loss a/4-h<=C gives actual conditional absolute cap a<16C^2+44C+40. No assumption bounding X, M2/M5, number of roots, depth, or size of s.

Proof: for upward ancestor path U including p, Q F(U)/2^s=2^(sum_U h-s)*odd boundary factor, whose odd factor is 3-free and >1 by W>0 or nonempty boundary. Put z=2^-m,f=1+eps*z+z^2/2,R=1+eps*z. Path telescope gives 0<V-R<=2f/(p-1)+z^2/2, V=QF(U)/2^s. If h>=m+2 the dyadic grid forces gap>=z, contradiction. If h=m+1, the same gap forces p=2^(m+1)-1, exponent prime, m even and p not root. Its coarser grid forces V=1 (negative sign) or V=1+2z (positive sign); the former impossible by positive odd factor, the latter has numerator divisible3. Hence h<=m. For h>=3 use root-to-p affine coefficients Q=M_i p_i-B_i, 0<=B_i<M_i, M_{i+1}=c_i M_i,B_{i+1}=B_i+M_i. Let x=2^h,Z=2^d,E=2^((d+1)/2), A=(p+1)/x odd, C=(M+B+1)/x positive integer, V0=C+eps E. Then AM=Zx+V0, AC<4Z, |V0|<5Z. V0=0 forces M0=1,A=1 and a single pure path, contradicting W>0. Thus v2(M)=v2(V0)<=d+2, giving ancestor budget. Signed determinant Z(B+1)=(AC-Z)M-CV0 yields M_i|Z(B_i+1)+CV0. Positivity for eps=-1 follows from Z+CV0=(C-E/2)^2+Z/2>0. For M_i>2|CV0|, (B_i+1)/M_i>1/(2Z), so subsequent entering multipliers <4Z. Initial cofactor or last small-prefix mass A M_i<40Z². Thus Zx<45Z²(4Z)^l, hence s-h<6+2d+(d+2)l and l<=d+2. Every step cofactor <22Z² and initial cofactor <21Z², so every off-path label in this half <22Z² and h'<=2d+4. Ancestors satisfy stronger bound d+2. h=1,2 cases use H<=s-2 from QF(S)=2^H5^W<2^(s+1). This refines whole-source a/2-type loss to signed-factor a/4-type loss on the stated odd-e branch. The proof does not establish the same for even e.

C. [Executed audit.py](Reports/signed-half-ancestor-gap-20261204/audit.py) commit 757be15f4042b22747c385a8d050d57e2ed81770, exact local/readback Git blob 23acccb4d81bc6c61dcd53440ade5051c26dc493, SHA256 7f75e0ad12065bf54f73d6ed47df2b41c2c92854abcf67c50f6c7c0f01c1ba7b. [verification.json](Reports/signed-half-ancestor-gap-20261204/verification.json) commit c3bb26f2d5771d48338300dedde10c0c8c81086f, exact local/readback blob 3e85511ae5bb1b715403848686e047a7d4f722df, SHA256 2259e0f0b4310e96396a14d07302894869da294f10c94e061bb8a4683d69d895. Two actual Python runs with SymPy1.14.0 matched by cmp. 17629 integer divisor paths, 136187 affine prefix checks, 3132 nondegenerate affine paths/22995 determinant prefixes, 1192 exact rounding checks, 1000 determinant positivity checks, 40600 integer constant checks. 56 small signed halves: 3 locally admissible 3-free positive-charge prime forests, 4 collision and 49 non-3-free rejections; 10 prime-path cuts/10 other-vertex tests; no unresolved factorizations in this small range. Paths can have composite labels, the 3 local forests are not full E/H2 solutions. Arithmetic regressions are not a proof of universal statements. No local Lean/lake, no new kernel or axiom audit, no official submission/assignment change. Original H2 and Erdős 1052 remain OPEN. Next target multiple marked-path cofactor identities plus cross-source disjointness, especially profiles with all individual h far below quarter exponent and arbitrarily many vertices, not another finite exponent sieve.


<!-- polynomial-top-packet-20261204 -->
## 2026-12-04 — Polynomial top-packet mass cap; arbitrary branching with several commensurable marks (M/C/P/O)

[Proof](Reports/polynomial-top-packet-20261204/PROOF.md) commit 2ffc831e751337b4c7da355492d6c5d24add72e5, readback blob 4908767fff61900aa10701c938755bd113c1a120. Start ledger 88d4efb6c7e24a58ad489cf5227d273ed1b5f822; LEDGER_SOURCE, VERIFICATION, RESEARCH_WORKFLOW, active root and prior aggregate-affine and signed-half ancestor results checked; exact H2 source data retrieved by blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 in new repository. Preappend ledger 88d4efb6c7e24a58ad489cf5227d273ed1b5f822. No old-repository calls or official submission. No previous work recounted.

M. E and inherited v5(2^a+1)<=2; write a=b*u (b dyadic, u odd). For top packet Q=Phi_(2a)(2), every ordinary root p has ord_p(2)=2a by ordinary-prime supply uniqueness across lower divisor packets. If p=P(2^h)|2^n+1, P integral degree 1<=d<=D, positive leading coefficient, coefficient height<=K, positive real root, L=bitlength(K), then **h and log2 p <= A sqrt(n), A=12DL**. For h>=L+1, all complex roots have magnitude <=K+1, so a prime value forces irreducibility by Gauss (any nonunit factor evaluates to magnitude>1). Balanced remainder of n modulo h gives T(X)=2^r X^k+1 or X^k+2^(h-r), k<=n/h+1, p|T(2^h), coefficients<=2^(h/2). T has no positive root, hence resultant N nonzero and p|N by Sylvester determinant. Root-product bound |N|<=2^((d+1)kL+d(h/2+1)), p>=2^(dh-1), gives h²<=4nL+(4L+4)h. For h<=L trivial. M2. For any odd modulus U, d+1 distinct h_i in a width-J window with P(2^h_i)=1 mod U imply U|c_d prod_(i<j)(2^(h_j-h_i)-1) by Vandermonde adjugate and removal of the 2-part. Thus U>=K2^(JV), V=D(D+1)/2, gives <=d exponents per window, no prime-modulus hypothesis. M3. Suppose a subset of ordinary TOP roots accounts for >=1/m of log mass of Q's ordinary part, represented by <=T fixed-height/degree polynomial types as above. If u^q>=a/2^(q B0), then **a<2^J0**, J0=max(16,2q(B0+L+V+1),1024(qVmTDA²)^2). Indeed j=floor(log2 a)>=J0 gives mass(R)>a/(2sqrt(2j+1)) from normalized cyclotomic and ordered-odd-prime totient bound; J=floor((j-q(B0+L))/(qV))>=j/(2qV), u>=K2^(JV); controlled mass<=TDA sqrt(a)+2qVTDA²a/j<=a/(4m sqrt(2j+1)), contradiction. No bound on root count or other packets. One controlled P(0)!=1 already forces b<=2^((D+1)L), by v2(p-1) or small h bound; take q=1,B0=(D+1)L. Odd e has b=2, take q=1,B0=1 without constant condition.

M4. In a complete ordinary tree select common H per tree, h_v=j_v H+delta_v at marks (j_v>=1), unmarked j_v=0,delta_v=h_v>=1. B_p=sum delta_v+3sum w_v,D_p=sum j_v>0. Recursion P_v(X)=2^delta_v 5^w_v X^j_v prod_child P_c(X)-1 gives p=P_p(2^H), degree D_p, positive leading, l1 coefficient norm<=2^(2B_p+D_p), positive real root propagated from deepest mark. Marks may branch arbitrarily; if all marks on one path constant stays negative. Thus fixed B,D on any fixed positive mass fraction of top roots suffice with K=2^(2B+D),T=(2K+1)^(D+1) and the above conditions on b/u, without a bound on #roots or uncontrolled trees. Generalizes single-mark affine estimates to several commensurable exponents. O. Uniform degree/height/mass fraction not proved. For fixed such parameters any escaping sequence must have log(u)/log(a)->0, and all controlled polynomial representations eventually have constant 1; odd-e escape then impossible only under the polynomial mass hypothesis. Bounded X still permits incommensurable dyadic exponents; unbounded X can also have growing coefficients. P=X²+1,p=17,h=2,n=4 is a negative control against dropping positive-root condition in resultant argument. Original H2 and conjecture OPEN. No progress percentage or literature-wide novelty claim.

C. [audit.py](Reports/polynomial-top-packet-20261204/audit.py) commit 19fdd3bdd4d4da173e59d693d1a6d5a157de7e78, exact local/readback blob 93dfbc14c27689fff591e09a937ebd6b2e38ed17, SHA256 d280382e2535b994ed2e2ae853c450dbaa41572f04218cf21f8e297f4cee0148. [verification.json](Reports/polynomial-top-packet-20261204/verification.json) blob c6ca8040c4b1cc9b1f4bddea39dbb8783f45ba76. 745 prime evaluations,550 even orders,389 large-h,128 exact resultants incl 90 separately evaluated Sylvester determinants,49 reverse remainders,2500 Vandermonde checks incl 405 nontrivial odd gcds,3000 path identities,400 branching trees/exact Sturm counts incl 281 single-path marks,52 ordinary-squarefree source controls,6000 threshold cases. First full audit completed, second invocation timed out; no repeated full-run agreement claimed. [independent.py](Reports/polynomial-top-packet-20261204/independent.py) blob 8748bb5b42c08d82bf6bd10c2e69ed8044dd1bcd, [independent.json](Reports/polynomial-top-packet-20261204/independent.json) blob 48ca23240e15b2ae3ad14db70a004ded0ecbac1e: actual independent 1715 quadratic identities,49 roots from 33 source controls,216 thresholds. These are finite arithmetic tests not H2 solutions or a proof of uniform hypothesis. Public proof condensed, full local proof blob cf16145f99b7bf5a2d332d8b0875a2d8156fa857, SHA256 10236b3e7a1631b337cf1493f9ac241becef35c30d188e398470751e86ea9ca5. All scripts/results and Lean byte-identical by readback.

P. [PolynomialTopPacketArithmetic.lean](../ResearchVerification/Erdos1052/PolynomialTopPacketArithmetic.lean), 4 auxiliary arithmetic declarations, exact blob 82eef05fecb04e2a1aa58fb092a30e29cf13327b, commit 95146405af1252ffe9b07e42613c133b1344c106; active import commit 5994d14955454ebca1f596e2897a17d49f385052, root readback 5f7f40ca97a17ae7c9cec9653829b1d72b633043. Local lean/lake/elan/leanchecker absent. [Run 47243078639](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47243078639) in progress when queried, no kernel/axiom audit success established. Previous aggregate-affine run 47241341183 at f3f2b2780f1ed994b962c4f93fe9054b14d07f29 cancelled, not a verified success. No formalization of full polynomial forest/resultant argument or official H2. Next: prove a uniform positive polynomial mass fraction or a quantitative substitute from cross-source balance, not impose additional unproved caps as if universal.

<!-- small-multiplier-closure-20261204 -->
## 2026-12-04 — Absolute low-multiplier closure, independent source obstruction, and uncontrolled high part (M/C/O)

User's direction: do not turn an unproved bound on another parameter into an absolute bound for H2. [Proof and scope](Reports/small-multiplier-closure-20261204/PROOF.md), commit 0ba11d6d48543a51e57fe800b2d08be94298b148, blob 54ddf3d07de435bc0cccada47b527892cf574c9a. Starting ledger blob 88d4efb6c7e24a58ad489cf5227d273ed1b5f822; relevant signed-half, aggregate-affine, adaptive-alphabet, joint-budget, small-prime-capacity, global-budget and global-followup originals reviewed; not an exhaustive reproof of every historical file. Concurrent append preserved.

M/C. Exact FiveSupport balance (E), h=v2(p+1), w=v5(p+1), M=2^h5^w. S_B consists of vertices whose complete descendant trees exclude 3 and have all multipliers <=B. This defines a subset, NOT a hypothesis that all actual multipliers are bounded. S_B downward closed, labels 1 mod3, h+w odd, unique leaf labels. For EVERY E (all parities), absolute bounds (#S_B, sum h, sum w, maximum label): B20 (13,27,7,4280919280471), B32 (28,75,12,10285523282130806731635929179). Complete leaf-mask partition recurrence and exhaustive increasing unary closure p=Mq-1, retaining even composites if they pass sound rejection filters; queue actually empties, no depth, label, state or time cutoff in certificates. Independent FIFO closure followed by backwards DP reproduces counts 206 and 85693, sizes and weights. B32 checks 643912 branch candidates, 342772 unary transitions and 342772 rechecks.

M/C. Odd-e H2: a>=14, a=2 mod4, v5(2^a+1)=1, 3 is five-source root/leaf. Earlier global-followup theorem C forces three blocks (7,13,103),(19,37,73),(31,61), ordered upwards. Rechecked all eight absence cases using exact original certificate blob 20d04d24729a59bb04c03627673379fa838cdbdc and independent rounded BigInt bounds; [result](Reports/small-multiplier-closure-20261204/prior_core_check.json) blob a12599093e190ac9b0bd616041d658e0c0f50fa9. Contract forced blocks; B50 allows {2,8,20,32,50}. Complete finite closure 37537 states gives #S50<=39, sum h<=93, sum w<=28, maximum label 412103704876588719325991666694833673540760939; F(S50)<=54975581388800000000/38302332613595429179. Independent maxima, not claimed simultaneously sharp. Genuine source root products R checked over every subset and disjoint partition (122052 distinct products): 5R=2^a+1 gives only a=2, 6R=5^e+1 gives only e=1, independently checked by generating powers up to derived maximum R. Thus EACH actual source forest in odd-e H2 MUST have a multiplier >50. No bound on their number assumed or proved.

M/C. Without a cardinality cap on high vertices, use P'=P minus 3, F(P')<3/2. U=P' minus S50 is union of upward paths from nodes with M>50. Telescoping bounds log F(U)<=sum_high 2/(p-1). High internal nodes choose distinct child q>=7, M>=80, p-1>=79q, so total <20/(21*79). High leaves have distinct smooth exponent pairs; exact finite rejection-filter sum plus geometric tails gives combined log bound <3/40. Hence F(P')<(40/37)F(S50). Resulting upper envelope ~1.55168 exceeds 3/2; NOT a contradiction. Resource-limited explorations B50 without mandatory blocks and B80 with blocks did not complete and yield no finite closure claim.

C. [audit.py](Reports/small-multiplier-closure-20261204/audit.py) blob f3228134c6d5f72629681163044ee02652eaeb7b; [verification.json](Reports/small-multiplier-closure-20261204/verification.json) blob 7041f1292fc59b353cc9f1c3e57df4bc4da7ba32. [core_audit.py](Reports/small-multiplier-closure-20261204/core_audit.py) blob 98c163b0faa6d795ed68119006138dec238c9a3a; [core_verification.json](Reports/small-multiplier-closure-20261204/core_verification.json) blob b4361a76f49cbec3576efb8c29da56312f74e678. Both primary scripts actually executed twice, JSON identical. [independent.py](Reports/small-multiplier-closure-20261204/independent.py) blob 343338c06e33578d53a1d9df32464bb8f017dc9c; [independent.json](Reports/small-multiplier-closure-20261204/independent.json) blob 26175e90c23f376c69d7dd417e5f06f3d055cc88. Independent run completed, all compared fields agree. Readback exact local Git blobs for these six files. No actual solution constructed, no probabilistic primality acceptance needed, no local Lean/lake or new kernel verification. O. Original H2 and original Erdős #1052 remain OPEN. No absolute bound on a,e,X,total leaves or total exceptional vertices. Next needed: an unconditional separating inequality on the high-multiplier complement, or an all-size joint source contradiction, rather than another assumed parameter bound. No official submission/assignment change or old-repository modification.

## 2026-12-04 — Whole-row capacity, closed approximants, and independent unary words

Start snapshot 8a8d8bc39b067fe15350db81ea9514f4f465fa2b. Report checkpoints 3cfc86f51201732d984151bc1a2164fffb9b7635 and c45ea828d2e418ce11f8aad4a87b716a1725ab27. Complete report snapshot b0c034a1e7fe38b64d83991d06dc237d6fa6a3af. [Japanese overview](Reports/support-cuts-20261204/README.md).

M. For general exact solutions, uniformly for moving prime bases, rows with high exponent t send \(1-o(1)\) of logarithmic mass above \(2t\exp(\kappa\log(2t)/\log\log(2t))\), for \(0<\kappa<1/104\); summed inequality (6) accounts for shared target multiplicities. Finitely many if max exponent is at least any fixed positive fraction of max prime, or if max prime is at most a fixed polylogarithmic factor times anchor count. Paper deductions from Stewart (2013), no numerical onset. The explicit two-step divisor \(K\) blocks returns to every member of a chosen odd-prime set dividing the exponent, with uniform absolute log error at most \(1/(b-1)\). [Mass proof](Reports/support-cuts-20261204/ORDER_MASS.md), [two-step proof](Reports/support-cuts-20261204/TWO_STEP_CUT.md), [anchor contraction](Reports/support-cuts-20261204/ANCHOR_ORDER.md).

M. There are genuine integers closed under EVERY primary row, including the dyadic source and all primitive targets, with exact dyadic balance, unbounded anchors and abundance below two by at most \(\exp(-c\log m/\log\log m)\). Large source collisions at 3 and many undersupplied primes prevent exact perfection. This is separate from earlier meshes satisfying a growing set of small odd capacities. [Construction](Reports/support-cuts-20261204/FULLY_CLOSED_MESH.md), [large reservoir using AGP](Reports/support-cuts-20261204/MULTIROOT_RESERVOIR.md), [reverse capacities](Reports/support-cuts-20261204/TOP_BAND.md).

M. For exact H2 forest templates a common unknown word may occur on both sources with intervening fixed forks and arbitrary nesting. Generic-fibre elimination and the finite-rank unit equation give finiteness, with effective fixed-template bounds via Yu. On a moving forest \(K\) copies cost a positive explicit proportion of their logarithmic multiplier outside the copies. For *independent* words, bounded-length sparse binary calibrations at fixed tips, also ratios of such sums, give finiteness on any fixed five-source scaffold. Minimal zero blocks split by bounded vs divergent five-adic valuations. The truncated forest has positive labels, contradicting its source product times two being one. Growing integer factors force the calibrations automatically when their number matches all variable binary prime tags. In particular every fixed two-pair template on \(a=2\bmod4\) has finitely many exact solutions. Untagged two-pair sequences must instead put dyadic and five-adic linear charges on opposite words, with reverse charges \(O(\log a)\). A general root path costs \(H\ll C_*^{5/4}\log(2C_*)+(C_*5^W)^{1/3}\), counting all bypassed ordinary factors in \(C_*\). It supplies a lower bound on needed transfer, not a uniform contradiction. [Independent words](Reports/support-cuts-20261204/SPARSE_TAG_WORDS.md), [automatic factors](Reports/support-cuts-20261204/SPARSE_PACKET_FACTORS.md), [untagged cuts](Reports/support-cuts-20261204/UNTAGGED_PAIRS.md), [path costs](Reports/support-cuts-20261204/PATH_PLATEAUS.md).

C/L. All five known solutions replayed with actual exponents and anchor counts 1,1,1,2,7. Complete support of old examples m=26,32,50 first leaves P unchanged, abundance 3.908777, 4.121490, 4.408946 (rounded). After resetting a to 338,408,640 and reclosing, P is about 2.16e29, 1.16e77, 5.25e101. All 14 scripts re-executed. Ten standalone Lean 4.33.1 modules compiled in fresh directories and replayed with leanchecker; extracted arithmetic, moving-word bounds and pruned-forest positivity only. [Python replay](Reports/support-cuts-20261204/PYTHON_REPLAY.txt), [Lean replay](Reports/support-cuts-20261204/KERNEL_REPLAY.txt). No formal submission. O. Original H2 and #1052 open; no uniform bound on \(a\) or \(m\), and no complete exclusion of the two exceptional residue classes. Key remaining obstacles are asynchronous uncalibrated paths or growing cores and capacity on large singleton targets.

<!-- first-high-frontier-20261204 -->
## 2026-12-04 — Absolute first-high frontier bounds and two guaranteed extra leaves (M/C/O)

[Proof](Reports/first-high-frontier-20261204/PROOF.md), commit 88720e0b282113f350bbed505954c1514d8df34b, exact readback blob 866c43f0eda8c749c4de67682592f24216b526d2. Starting ledger 655e56c8d63d9ffd0119fe180710d86fca3c41cc. Reviewed prior small-multiplier, global-followup, theta branch forcing, conditional prefix-tree, reserved-paths, collision and cross-source originals; not a line-by-line reproof of all historical archive files. Earlier reported 487/1951 split and conditional cores distinguished from newly verified numerical certificates. No old-repository writes, formal submission, or assignment change.

M/C. Exact E, odd-e original H2, e>=41. P'=P minus isolated source leaf3, h=v2(p+1), w=v5(p+1), M=2^h5^w, S50=all vertices whose complete descendants have M<=50, U=P' minus S50. Previous mandatory 15 ordinary labels besides3 rechecked all 15 absence inequalities in the actual original dual certificate (blob 20d04d24729a59bb04c03627673379fa838cdbdc), [BigInt result](Reports/first-high-frontier-20261204/prior_core_check.json) blob e3c2a9ff3415f4169dea38ef100138f69178b1a4, [reproduction source](Reports/first-high-frontier-20261204/prior_core_check.cjs) blob c6abfa5197cb28f35c9bd5d1e0613ae35a1ddb57. Forced blocks (31,61),(19,37,73),(7,13,103),(79,157,313),(199,397),(127),(499), a>=38 follows by dyadic budget. Exact lower L=(3/2)/[(1+2^-38)(1+5^-41)].

M1. Every minimal U vertex has M>50. If internal, all children are S50 roots. Unique supply injects minimal internal U vertices into S50 roots, hence at most 3, since distinct roots contain distinct leaves 7,19,31. All U covered by full upward paths from these minimal internal vertices and high leaves. For chosen clean root q, first high ancestor p=mq-1 has entire cofactor m>=80, m=2 mod6, may include other children. Uniform path product bound Lpath(p)=(p+1)/(p-1). Use exact recursive envelope with mandatory edges, necessary cofactor factors/unique supply and sound composite filters, all m beyond fixed computational range bounded by decreasing Lpath, depth-zero bound covers all further length. Thus F(U)<=B_H prod_cleanroots A(q), B_H product of all 34 potential high leaf path factors (h<=20,w<=10 rectangle) and rigorous geometric tail, A(q)<=80q/(80q-2). Main MC512/depth6, B_H<1.047. Distinct clean roots dominate distinct 61,73,103, so **F(U)<1.0481**, with NO bound on total high vertices. The new frontier count is not a bound on their ancestors.

M2/C. Complete clean mask generation 37537 states (same as previous), tracked component maximum F/N/H/W plus intersection of all mandatory labels <=100000 across derivations. Whole full-mask root tuples 114432 (overestimate), 40001 survive exact necessary abundance inequality, max clean label 502209962590037445815963115896753551933549; N,H,W<=39,93,25. **F(P')<1.50266**, vs previous ~1.55168. Omission tests forbid selected mandatory labels in clean states and high paths, leaving omitted large-cofactor tail and original clean-continuation caps safe. Absence of {487,1951}, {1249,1279}, {1279,1999} gives upper 1.499918677640998,1.499276305931626,1.499670544517575 respectively, below L>1.499999999994543. Thus actual parent of61 is either487 or1951, unconditional numerical upper1951 (independent confirmation of old reported split). With other mandatory high leaves retained, choose k largest caps in an optional-leaf prefix; k=0 through1279 and k=1 through5119 both impossible even with unrestricted tail. **Two distinct additional leaves exist, smallest<=1279 and second<=5119** beyond 7,19,31,79,127,199,499 and isolated3. Exact possible additional labels <=5119 are 1249,1279,1999,4999,5119, orders (2,5) respectively (156,624),(639,639),(333,999),(357,119),(2559,2559). All cannot be actual source roots: odd orders, or 1249 needs 3|a (13 already has parent103) or even e. Hence the two guaranteed leaves have actual ordinary parents. No bound on all leaves.

M3/C. Exhaustive 487-absent branch: 13 exact omission inequalities force 823,1459,2503,2539,997,1993,1249,1279,1999,4999,5119,8191,1951. Contract now proved clean blocks (31,61,1951),(19,37,73,1459),(7,13,103,823), add forced high edges and new leaves. Dyadic sum>=94. MC4096/depth9 and exact SPF hereditary rejection through 10^6 (larger vertices still included by path envelope). Complete closure 5939 states, 19359 root tuples, 820 survive; max S50 label 251447225762493122575607436652208539, **N,H,W<=33,74,20**. Every survivor has 2917, forcing edge2917->1459. Total upper <1.50016, still above exact lower; branch NOT closed. At least 3 more leaves beyond enlarged mandatory set, ordered absolute upper labels 20479,49999,79999. These bounds hold in the proved alternative without assuming unknown global bounds. No claim of novelty for previously reported mandatory cores.

C. [verify.py](Reports/first-high-frontier-20261204/verify.py) commit b3ff5e32bce3ec087b12e4e843d61c65954e6bfc, executed/readback exact Git blob db5721c48ec66d24ab60f711c5789b55fb6dbeb7, SHA256 26f24a66f1491cbb77c860762e4f4621df24b48695a11394faae81fcd1180e29. [verification.json](Reports/first-high-frontier-20261204/verification.json) commit 5d78f59eeaf3f25b454459eabc5ba87b15968805; [independent.json](Reports/first-high-frontier-20261204/independent.json) commit f05fb8aa89b68413bf24ffc3aa8b73545c1f974c. Both byte-identical executed/readback blob 5906b8760c68874f8331185a64b67e9ebbf368a6, SHA256 ddbdc5d8f778f1ee21199a290320396d463be792dd8bfaa44791661d70bffb32. Heap increasing closure vs independent FIFO label closure/backwards statistic recurrence both completed and cmp passed. Main 422570 branch tests,187685 unary and closure rechecks; second pass 77210 branch tests,29695 unary/rechecks. All comparisons exact Fraction, outward rounding only in output. Relaxed tuples not exact solutions. No local Lean/lake, no new kernel or axiom acceptance. O: original H2, original Erdős1052, uniform a/e/X/whole-leaf or high-count bounds OPEN. Need use actual two-source equations to resolve unrestricted high part; merely further local envelopes cannot assume an unproved bound.

<!-- source-free-prefix-20261204 -->
## 2026-12-04 — Actual source-free prefix through 10^6 and absolute next-prime cap in the 1951 branch (M/C/O)

[Full proof](Reports/source-free-prefix-20261204/PROOF.md), commit cce848024bacbda48a1d9e925939fae10e62eb47, exact readback blob 33b0141a20cfdea645809d1b871c14dcbb608fcb. Starting ledger blob 723e29cc89171aea4c36a3ff14478e4ccb1448fe. Exact original H2 unchanged. Reviewed preceding first-high-frontier original/code/result, small-multiplier, global-followup, theta forcing, reserved paths, collision examples, conditional prefix-tree and cross-source reports. No archive-wide reproof or historical priority assertion.

M1/C. Exact odd-e H2, e>=41, a=2s with gcd(s,15)=1, s odd, 3 isolated five-source root. Earlier independently verified exhaustive alternative parent(61)=487 or1951 and associated mandatory blocks used, not conditional 68-label set. In 1951 branch use all 29 previously proved mandatory ordinary labels besides3, including2917. At B=100000,D=1000000 construct exact eligible descendant trees through D by independent SPF/prime sieve, child uniqueness, disjointness and previously locked edges. No bound on actual labels above D. Each actual prefix is disjoint leaf-mask packing of complete trees, and a component intersecting any mandatory tree in leaves must contain its mandatory label. Tail along first outside parent of root q costs <=(m(q)+1)/(m(q)-1) with least eligible parent m(q)>B through D or D+1. All other tail vertices covered by upward paths from high leaves. Their distinct smooth pairs h,w in rectangle H24,W12 have finite product, outside contribution <=1/(1-eta), eta=3*(5/(4*2^H)+1/(4*5^W)). Therefore an all-size upper envelope is valid regardless of how many high nodes occur. Exact omission tests force **2557,5077,5113**, with upward locks1279->2557->5113 and2539->5077. Rounded-up full F(P minus3) caps on scale10^15 are1499414319266565,1499967976986491,1499933219916421 respectively, below required L from a>=95 and e>=41. New mandatory set implies a>=98; no upper bound assumed. No historical novelty assertion for these particular labels.

M2/C. Same 1951 branch, 115 eligible labels through D,60 through B,20 possible low leaves. Exact complete mask packing with all 32 mandatory labels, excluding products >=3/2 and completions whose rigorous tail bound is insufficient, yields 10638 relaxed prefixes (tested necessary conditions only, not exact solutions). Independent least/greatest-leaf recursions agree count, max product, max root count and witness. Forward40330 nodes,9737 gap rejects,18 overshoots; reverse47404 nodes,15107 gap rejects,28 overshoots. F(A) for A=P intersect [7,100000] is <= exact fmax in verification.json, <1.499998283239304, below L=(3/2)/[(1+2^-98)(1+5^-41)]. Root count <=20. Thus next prime r>B necessarily exists. If r>=t then log(F(P minus3)/F(A))<=J(t)=40/(t-1)+sum_retained_leaf>=t 2/(leaf-1)+eta(40,25), covering all arbitrary high tails; 62 retained high-leaf candidates in rectangle. gamma=(L-fmax)/L>1144507131/10^15. Exact bisection J(36199498)<gamma<=J(36199497), J(36199498) upper rounded1144507117/10^15. Therefore **100000<min{p in P:p>100000}<=36199497** in this entire branch. Absolute upper bound on next label, not maximum label or a. Exploratory complete enumeration at B=10^6 timed out and is not claimed closed.

M3/C. Actual source order constraints across BOTH odd-e branches. Eligible complete-tree labels through C=2000000:256(487),139(1951); <=10^6:201,115. Binary source root p requires ord_p(2)=4d, d odd,d|s; five-source requires ord_p(5)=2d,d odd,d|e. Each ordinary prime divisor of the corresponding minimal source 2^(2d)+1 or5^d+1 is necessarily sourced for all odd multiples. All candidate d rejected by original/inherited forbidden divisors, five prime factors q|e needing q=1 mod3 (direct quotient(5^q+1)/6 mod3), explicit collision paths, or a directly verified ineligible source factor r<=C. All ord computed exactly and checked for minimality. Binary obstruction **80923 does not divide s**: actual prime12469586917 divides2^161846+1 and path12469586917->1888759->23->3 forces second supply of3. Older83 obstruction independently rechecked with13063537->6531769->23->3. All labels exact trial-division prime and modular/divisibility identities verified. Rejections: 487 base2 61(49 forbidden,10 ineligible,2 explicit path), base5 45(39 forbidden,6 mod3); 1951 base2 36(29 forbidden,6 ineligible,1 path), base5 23(19 forbidden,4 mod3). Hence **in every odd-e H2 solution, the only ordinary prime <=10^6 dividing either actual source is 3**. Other actual ordinary labels up to10^6 must have ordinary parents. This is an all-exponent exclusion, not an absolute bound on a or e.

C. [Executed audit.py](Reports/source-free-prefix-20261204/audit.py), commit5f8306861e482542af1ffa680109328e5f870baf, exact local/readback blob3b1461d617ad914895bbd5a0c19303a258801ece, SHA256 43d2c25c73b74584022966106d9a17e31f631bd0bfef8cc6cd87b8a1173964c5. [Full compact verification.json](Reports/source-free-prefix-20261204/verification.json), commit15408c8fe3952eb3776b91efa8cc26db1d1e24e2, exact local/readback blob e124a68971880505981d9d96a5a97e795f399289, SHA256 ce4eefdfddc2dc58f62d22600c2d7d6e6cff447c915be6d3fc77029c9980961e. Two actual whole-script runs matched pretty JSON byte-for-byte; compact JSON preserves all 165 candidate rejection rows. Independent prime sieve and reverse prefix recursion internal checks, not separate end-to-end proof. Initial exploratory parity filter corrected before retained final certificate; final code explicitly verifies odd d and order minimality. No actual H2 solution obtained. Lean/lake unavailable locally, no new kernel or axiom audit. O: uniform a,e,X, all-prime/vertex/leaf bounds and original H2/#1052 remain open. Need exploit source-free prefixes and absolute next-label intervals jointly with both actual sources and find uniform control of the unrestricted tail; do not infer that iterative finite branching terminates. No official submission, role change, or old-repository writes.

<!-- large-target-balance-20261204 -->
## 2026-12-04 — External supply to the giant band, rigid self-returns and H2 packet incidence (M/C/L/O)

[Japanese overview](Reports/large-target-balance-20261204/README.md). Starting main ae2342097cc12c447fda805b321f33fc9e66e177, LEDGER_SOURCE.txt and previous support-cuts report checked. Report commits a3c2fc6f8b099ec1248e995715b88859e00d41b8, 7e6c7e72bcb03792288a2d26d1e9e23c68a14249 and 1212c5c36f6fb67ef6c2642e774cc7085410387a. Concurrent first-high-frontier and source-free-prefix results retain their separate ledger entries.

M. For exact N, the mass of the same target band q>Q is bounded in terms of above-Q outputs of the primary sources by a depthwise product bound eliminating intervening singleton parents. Multiplicities from different parents add. In a single row the *small* log mass at the Stewart threshold Q_t is uniformly O(exp(-lambda f(2t))) times the input for all prime bases and all lambda<1/104-kappa, lambda>0. A positive fraction of leakage from every high row cannot supply the proposed contradiction. [Target bound](Reports/large-target-balance-20261204/FRONTIER_CUT.md), [Stewart refinement and CRT models](Reports/large-target-balance-20261204/SMALL_LEAKAGE.md).

M. If E(D) is the external input product to any nonempty set D of bases with all multiplicities, 1/E(D) <= 2 sum_D p^(-t_p) after internal transfers cancel. At T=max t_p, the union of the high-exponent and giant-base bands must receive at least kappa f(2T)-O(1) log mass from parents outside both. A cut around maximal sources and their own giant singleton descendants forces new input to the maximal source columns themselves, even after cancelling mutual trades. For any binary or odd repeated origin b^t, its k largest singleton self-returns total at most (1-2^-k)(t+log_b(64k)), allowing moving bases. For odd b the single-site bound is 4v_b(p+1)<=t+phi(2t); equality in the older half bound 2w=t forces t=2, w=1 and the whole source a single dyadic chain with b Mersenne and end p=2b-1. N=90 realizes this. [Cluster input and reciprocal denominators](Reports/large-target-balance-20261204/GIANT_RETURNS.md), [dispersion](Reports/large-target-balance-20261204/SELF_DISPERSION.md), [cofactor and cyclotomy](Reports/large-target-balance-20261204/EXTREMAL_RETURN.md).

M. In H2, an arbitrary fixed k ordinary sites in the five forest can carry at most (1-2^-k+o(1))e log 5 of mixed 2/5 charge, independent of the remaining shape. Corresponding binary statement when 5 divides the direct source; the common divisor version also covers untouched binary roots. The p-adic Subspace Theorem supplies the bound for coefficients outside a fixed finite set. Fixed-template unit-equation finiteness extends to multi-root packet incidence (including connected odd cycles), aligned interpolation and all 1+3/2+2 assignments for four variable binary roots consisting of two shared words used twice on the binary side, once on the five side. In odd e, bounded nested-repetition description size on **either one** signed half bounds a. Thus any divergent sequence in either exceptional residue class has independently unbounded complexity on **each** half. [Mixed charges](Reports/large-target-balance-20261204/CONCENTRATION.md), [incidence](Reports/large-target-balance-20261204/INCIDENCE_RESULTANT.md), [four roots](Reports/large-target-balance-20261204/PRODUCT_TAGS.md), [one signed half](Reports/large-target-balance-20261204/EXCEPTIONAL.md).

C/L. At kappa=1/208 certified 211 prime-power factorizations. For the earlier a=729,m=341 mesh at Q floor 1483 the actual high capacity is 2190.550028 while the factorization-free supply upper is 1969.518023 (rounded logs). A 7721-bit a=729,m=361 mesh meets every giant and dyadic valuation, abundance gap about 5.32866e-13, but 3 receives 243 vs 7. Five further finite witnesses match all primes above this cutoff and all primes up to 5,11,17,23,31 respectively, each failing at a specified middle prime. All five true solutions checked, with actual max exponents 1,2,2,6,18. Twelve Python scripts re-executed; eleven standalone Lean 4.33.1 modules built and leanchecker-replayed: arithmetic cuts, forest inequalities, parity, packet combinatorics, extremal integer steps and one exact 474-row finite certificate. Imported Diophantine theorems and the full asymptotic deductions remain paper proofs. [Measurements](Reports/large-target-balance-20261204/MEASUREMENTS.md), [shells](Reports/large-target-balance-20261204/BOUNDARY_SHELLS.md), [Python](Reports/large-target-balance-20261204/PYTHON_REPLAY.txt), [Lean](Reports/large-target-balance-20261204/KERNEL_REPLAY.txt).

O. No uniform bound on max t_p, on a in unrestricted H2, or on the number of anchors. Many outside suppliers and growing uncalibrated forests remain. No formal submission.
