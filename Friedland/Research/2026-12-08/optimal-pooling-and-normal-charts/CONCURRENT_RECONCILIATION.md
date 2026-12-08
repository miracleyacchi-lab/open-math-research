# 並行研究 exchange-symmetric-pencil と今回の三系列の照合

2026-12-08 16:18 JST。独立比較担当 `/root/uniform_proof`。読み取り対象は `origin/main=fbac3b3798cd9aafb0a563f976ba12b1992bc35f` に保存された commit `4395269aae5d61bfcb4ab46792bbdde0b3dc9ccb` の証明、監査記録、台帳追加、Lean ソースと root import。リポジトリを変更せず、新しい数学的テスト・全証明の再実行はしていない。以下は内容・依存関係・主張範囲の比較であり、並行研究の全幾何証明を独立に再証明したという認定ではない。

## 1. 並行研究が確立したものと残したもの

同じ実際の因子 `x_i, w_i+t u_i, w_i-t u_i` から、原接空間行列を

\[
J(t)=\begin{pmatrix}S_0+t^2S_2&tB\\tC&K_0\end{pmatrix}
\]

と表す。`t≠0` で `(w,u)↔(y,z)` は可逆なので、一般の pencil の全階数は原接空間の全階数と同値である。この点は任意の独立行列に置き換えた十分条件との重要な区別になる。並行証明の無限族の主張は、(i) `a≥2,m≥2,r≤floor(am/2)` での一般的な `K_0` 単射、(ii) critical `r=ceil(am²/(a+2m−2))`、`a≥9,m≥a` での一般的な `S_0` 全射である。両者は同じ実際の因子空間上の非空開集合として同時に成立するとされる。後者は二つの明示的構成・解析的不等式・375件の有限剰余から導かれ、有限実験からの外挿として提示されていない。

したがって `σ=r(a+2m−2)−am²`、`δ=(m−1)(am/2−r)` とすると、残る第一 jet は

\[
H(U)=\pi_A C(U)|_{\ker S_0}\colon\mathbb C^{\delta+\sigma}\longrightarrow\mathbb C^\delta.
\]

その全射は原問題の十分条件である。第一 jet が全射でない場合にも、同じ `δ×(δ+σ)` の有理 Schur 行列 `H(s)` の一般的な全行階数が原問題と同値になる。**`H(U)` または `H(s)` の一様な全階数は未解決**である。第一 `m+1` 本の slope を消す projective-frame gauge は第一 jet の不変性であり、pencil 全体の係数同一性ではない。この限定は本文でも明示されている。

## 2. normal chart・donor・cuts との関係

| 今回の結果 | 並行結果との重なりと相違 | 正当に言える接続・残件 |
|---|---|---|
| Normal chart の `q≥w`、`q−gcd(q,w)≤w(w−2)` のもとで `I=min(kw,pq)` | 同じ actual-factor 原則と非空開集合の交差を使うが、対象は固定 marked products の Grassmannian 上の像次元・実際の微分であり、exchange の対称・交代接空間ブロックとは異なる。定理の直接重複は認められない。 | この像次元公式から exchange の `H(U)` の任意係数や全射を直ちに得る橋は、どちらの文書にもない。`q,p,k,w` と `δ,σ` の次元一致だけで代用してはいけない。 |
| Donor の extra-arm 局所定理、odd-e pooling、最適タグ数、global allocation criterion | 局所 conormal を実際の pooled arm と二評価タグで消去し、条件付きで原接空間全階数に到達する構成。exchange の全サイズ diagonal-rank theorem とは別の定理である。 | ある形式に donor criterion が成立すれば、その原問題の全階数と exchange の可逆置換・一般開集合を通じ、その形式で一般 `H(s)` の全階数は帰結する。ただし特定の arc の `H(0)` 全射は帰結しない。donor の全奇数サイズでの allocation 成立もなお未証明。 |
| Donor capacity の parity formula と activation exchange | donor variables を厳密に消去する整数最適化であり、exchange の予算不等式や 375件の剰余とは別物。 | receiver の選択に関する残条件を解いてはいない。exchange の diagonal rank が成立しても donor allocation が自動的に成立するとは言えない。 |
| Cuts の全 critical square での整数 cut feasibility、actual star-quiver bridge | 両方とも単なる行列サイズや有限成功例では原問題が解けないことを明確にする。cuts は shared generic long factors の部分空間次元と整数容量、exchange は実際の行列係数まで保持した縮約。直接重複はない。 | 全 cut 成立から `H(U)` / `H(s)` 全階数を導くことはできない。cuts の既知 `3×3×3` 例はこの弱さの実例で、並行研究の `K_0` 単射主張とは矛盾せず、`S_0` の一様全射主張の範囲 `a≥9` にも入らない。 |

共通する根本的な残件は、実際の共有因子から生じる行列に対する一様な独立性・非相殺である。cut feasibility、quiver semistability、matrix blowup の全階数を、scalar original tangent や第一 jet の全階数と同一視できない。並行研究の新しい意義はこの残件の前段の二ブロックを全 `a≥9,m≥a` で済ませ、残る行列を明示した点にある。今回の normal/donor/cuts をこの結果の再証明として数える必要も、並行結果を今回の成果として二重計上する必要もない。

## 3. 実験・Lean・公式状態の区別

監査文書は、二つの素数での実際の因子による検査、null-product 検査と gauge 検査を報告する。特に `15×16×16,r=86` で `510×540` の第一 jet の階数510を報告している。これは記載された実行記録の比較であり、今回その archive 全体や raw logs を再実行・独立監査したわけではない。本文はその有限形式の原問題への持ち上げを主張するが、文献上の新規形式とも無限族の証明ともしていない。大きい直接 dense 計算の timeout は成功として数えられておらず、compressed 検査への切替が明記されている。

`ResearchVerification/Friedland/ExchangePencil.lean` の定理は正確に四つである。`exchangeCrossCertificate` は具体的な12×12整数行列の積が `378 I` になること、`exchangeSchurSym` と `exchangeSchurAlt` は線形写像の消去恒等式、`exchangeQuotaIdentity` は二倍した予算恒等式を述べる。これらのソースと root import は確認した。**全サイズの block geometry、375件から解析的不等式への包括的な formal bridge、rank-equivalence theorem、第一 jet の一様全階数、Friedland 本体が Lean 化されたことにはならない。** `#print axioms` はソースに含まれるが、その出力が合格したことは CI 完了と区別する。

読み取り専用の GitHub 照会で 2026-12-08 16:18 JST に、commit `4395269aae5d61bfcb4ab46792bbdde0b3dc9ccb` の [run 48007921148](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/48007921148)、job `147278516833` を確認した。`Check pinned versions and active module coverage` は success、`Build, recheck kernel environment, and audit axioms` は **in_progress**、`Report verified commit` は pending だった。従ってその時点で新4定理の検証完了を主張できない。`fbac3b3` 自体に push run は返らなかった。監査文書の旧成功 run `47999675517` はこの新モジュールの検証証拠ではない。公式提出・受理や親命題の閉鎖も報告されていない。

## 4. 比較に用いた固定ハッシュ

`origin/main` から読み取った実ファイルの SHA256:

| ファイル | SHA256 |
|---|---|
| `exchange-symmetric-pencil/PROOF.md` | `3f3535f22b0b1261ae48b9b3f46edfd43891700fd5275d5accd56de9f3c27c25` |
| `exchange-symmetric-pencil/AUDIT.md` | `18991819054fcbc1a04e0b0a3c819c624b1295bfa12c7b111dc2f55ae2e6be41` |
| `ResearchVerification/Friedland/ExchangePencil.lean` | `b4088646c2c2acc7b3694faed49c04f267fb6ddf651e4184f6eaafe9d081b0d3` |
| `exchange-symmetric-pencil/reproduce_budget.py` | `20f0061d35578bb5a15201f7058a083a14b6d6a2306085dee6138d55b969df15` |

本文が記す full local proof の `cd6cd921…` は別の長い local manuscript のハッシュである。condensed remote `PROOF.md` の上記ハッシュと同じ対象だと扱わない。この照合では full local manuscript を取得していない。

比較した今回の文書も固定ハッシュと一致した: normal `a91ceb758f2faa782736148dac3189eafb0d224014526521538171a7a9d1a889`、donor `2eb3529bc56a5de2735d036b3382444891bd46cb4374856a3f03c31658040525`、capacity `78f7d7552ac0e744933230ff88dffe0ad8f7d791c5e366ec79ea6bf69bc14f18`、cuts `049a4b259e7aa9548d5f87cfc4d89e7a63c487a5d4c88982c67cc7d09e89baf2`。既存の独立レビューの対象からの変更はない。

統合時は並行 commit とその root import・台帳項目を保存し、その後に今回の結果と本比較を追記するのが妥当である。研究全体の状態は「二つの新たな構成・整数縮約・cut 診断と、独立な exchange 縮約が得られたが、原予想の一様非相殺は未解決」とする。
