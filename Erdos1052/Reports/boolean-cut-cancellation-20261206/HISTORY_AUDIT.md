# Erdős 1052 歴史研究監査（台帳 1–1700 行）

監査日：2026-12-06 JST。対象 snapshot：`miracleyacchi-lab/open-math-research` main `c0849779b58cad018e05b81061345c8d1baaaefb`。

## 1. 何を確認したか

`Erdos1052/LEDGER.md` の **1–1700 行を全文読解**した。全台帳は 3397 行で、担当部分は 358,333 文字、Markdown リンクは 439 箇所・437 個の異なる対象を含む。長い一行が出力上限で途中省略された箇所は区間を分割して再読した。これは台帳全体の約半分であり、全リンク先の原証明・全計算ログ・全コードを再検証したという意味ではない。

加えて下記 6 原本を開始 SHA で取得して **全文読んだ**。

| 原本 | 今回の確認内容 |
|---|---|
| [`target_H2.txt`](https://github.com/miracleyacchi-lab/open-math-research/blob/c0849779b58cad018e05b81061345c8d1baaaefb/Erdos1052/Research/legacy/phase9/target_H2.txt) | 正確な量化・合同除外・偶奇条件。上流 H2 型の保存資料であって検証済み証明ファイルではない。 |
| [`ExactExplicitBound.lean`](https://github.com/miracleyacchi-lab/open-math-research/blob/c0849779b58cad018e05b81061345c8d1baaaefb/Erdos1052/Lean/legacy/phase9-378456c/ExactExplicitBound.lean) | K20 の定理型、内部補題への依存、L,K の仮定が残ること。 |
| [`UpstreamExplicitBound.lean`](https://github.com/miracleyacchi-lab/open-math-research/blob/c0849779b58cad018e05b81061345c8d1baaaefb/Erdos1052/Lean/legacy/phase9-378456c/UpstreamExplicitBound.lean) | 元の `IsUnitaryPerfect n` への橋渡し。K は実際の内部例外の数。 |
| [`PSEUDOFOREST_BALANCE.md`](https://github.com/miracleyacchi-lab/open-math-research/blob/c0849779b58cad018e05b81061345c8d1baaaefb/Erdos1052/Reports/global-budget-20261204/PSEUDOFOREST_BALANCE.md) | 正準閉包の二つの弱予算条件と exact balance の同値性。衝突を数える定義・分母恒等式・小パラメータ分岐。 |
| [`FRONTIER_CUT.md`](https://github.com/miracleyacchi-lab/open-math-research/blob/c0849779b58cad018e05b81061345c8d1baaaefb/Erdos1052/Reports/large-target-balance-20261204/FRONTIER_CUT.md) | 全入射多重度を保つ大素数境界の恒等式・一次源からの展開評価・深さ損失の限界。 |
| [`SMALL_LEAKAGE.md`](https://github.com/miracleyacchi-lab/open-math-research/blob/c0849779b58cad018e05b81061345c8d1baaaefb/Erdos1052/Reports/large-target-balance-20261204/SMALL_LEAKAGE.md) | Stewart 型小素数漏出上界と CRT 反模型、その support-closed・dyadically-exact な近似解への埋込み。 |

**今回 Lean の再ビルド、leanchecker、公理監査、過去の Python 検証器の再実行は行っていない。** 台帳中の K は過去の実行証拠についての表示である。紙上証明 M、計算 C、候補 P、未解決 O を混同していない。第三者先行文献の本文精査は別担当。

## 2. 定義の固定と重要な偶奇の注意

対象は Erdős #1052 全体ではなく、公開還元の葉

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`

である。`n` は unitary perfect、平方で割る奇素数はちょうど 5、`a=v₂(n)`、`e=v₅(n)≥41`、通常素数集合 `P` は 2,5 を除く因子とする。従って

\[
n=2^a5^e\prod_{p\in P}p,\qquad
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)=2^{a+1}5^e\prod_{p\in P}p.\tag{E}
\]

目標は該当する **すべての** `n` に共通する有限な絶対定数 `A` による `a≤A`。H2 の `Odd e → e mod 6=1` は含意であって、`e` が奇数という仮定ではない。偶数 `e` の枝を残す必要がある。また `8∤e` および列挙された合同・割切り除外がある。別の H4 や odd-e 下位枝の条件を H2 全体に移してはいけない。

辺 `p→q` は通常素数 `q|(p+1)`、`h_p=v₂(p+1)`、`t_p=v₅(p+1)`、`M_p=2^{h_p}5^{t_p}`。式 (E) の通常素数の指数が 1 なので各通常素数の供給元は一意、子は親より小さい。完全な実森は二源 `D₂,D₅` に分かれて互いに素、全通常素因数集合を被覆する。

`L` はこの **実際の完全な森** の総葉数。`K` は **内部頂点のうち** `M_p≠2` の個数で、葉を数えず、`M_p=2` の分岐頂点も数えない。緩和模型のブロック数と K は別物。

移送量の正しい定義は

\[
X=v_5(2^a+1)+\sum_{p\in D_2}t_p,\quad
Y=\sum_{p\in D_5}h_p.
\]

\[
2^Y<5^X<2^{Y+1},\quad
\sum_{D_2}h_p=a-Y,\quad \sum_{D_5}t_p=e-X,
\]

\[
F_2=\frac{5^X/2^Y}{1+2^{-a}},\qquad
F_5=\frac{2^{Y+1}/5^X}{1+5^{-e}}.
\]

## 3. 完成している中核と依存関係

### 3.1 元の整数から明示上界までの鎖は既に完成

K05 の normalization → K06 の一意供給二源森 → 純倍率 2 鎖の高さ制御 → 実森の逆数尾部 → 有限 prefix の有理ギャップ → critical interval 強制 → critical 頂点数 `≤2L+K` → K20 の明示上界 → K21 の元整数への橋渡し、という流れである。

\[
N=2L_0+K_0,\quad C(H)=H2^H,\quad D(x)=x^x,
\]
\[
H_0=2,\qquad H_{i+1}=64(L_0+1)D(C(H_i))^2,
\]
\[
L\le L_0,\ K\le K_0\quad\Longrightarrow\quad
\max(a,e)\le A(L_0,K_0)=2C(H_N)^2+4.
\]

`ExactExplicitBound.lean` の `explicit_max_bound` は interval forcing や tail estimate の結論を外から仮定していない。`UpstreamExplicitBound.lean` の `upstream_bounded_complexity_exponents` は実際の n に戻っている。この条件付き明示上界を再証明・再形式化することは新進展にならない。残るのは L,K の一様有界性、または別の方法で逸走を除くこと。

K01–K10 の補助核には、odd-e なら `a≡2 mod4`、E の下で `v₅(2^a+1)≤2`、`Σ_P h_p=a`、H2 範囲で `L₂≥3,L₅≥2`、`L₂≤2` の完全分類 `a∈{1,2,6,10}` がある。`v₅(2^a+1)≤2` は任意の a に対する算術事実ではない。

### 3.2 固定葉数下の例外数制御は何度も同値化済み

固定 `L` のもとで、`K` の有界性を以下へ移す結果が既に存在する。

- affine intercept の通常素因数支持の一様有界性。
- 正 S-unit 加法長の一様有界性。
- 二進 intercept の digit weight の一様有界性。
- bounded markings/terms/degrees を持つ正係数三角型多項式証明書。

固定支持に ESS を使う有限性の紙上証明と、単鎖非退化性の初等部分の形式化はある。ただし分岐に延長する際は消える部分和が実在する（1301 の子 `{3,7,31}` の例で `−64+64=0`）。正係数性・非退化性の確認は省略できない。ESS の解の**個数**上界を指数の**高さ**上界へ置き換えてはいけない。

### 3.3 一様尾部と有限延長は既にあるが、反復停止はない

全 smooth leaf 候補による L,K に依存しない尾部として

\[
\sum_{p>2^m}\frac1p\le\frac{2(m+1)^2+4}{2^m},\qquad
F(P)-F(P_{\le2^m})\le\frac{4(m+1)^2+8}{2^m}
\]

が記録されている。完全 prefix の既約分母は全素数積より小さい **境界根積** である。次の頂点・次の重要頂点までの有効有限 cutoff は既に構成されているが、その操作を無限に繰り返せないことは未証明。

純倍率 2 鎖や固定倍率鎖の停止、単一無限素数 ray の abundance 無理性も既存。ただし複数の無理因子の積が有理になることはあり、複合数ラベルを許す二 ray の緩和模型がある。純鎖の排除だけでは複数 ray・無限葉・可変 multiplier を排除できない。

## 4. 後続研究の実質的到達点

| 方針 | 既存の到達点 | 絶対上界にならない理由 |
|---|---|---|
| 固定移送量 X | e の有効上界。例 `e≤(3X+2)5^X` 型、charge・multiplicity による改善。 | a の逸走を止めない。X 自体が増大する族も残る。 |
| odd-e 半因子 | `a=2s` の Aurifeuillean 二半因子、互いに素な森、両方の正 five-charge、no-carry 分割。 | no-carry 長の一様上界は未証明。有限の連分数 record 除外でも無限の X が残る。 |
| five-source 直下積 M₅ | even-e で `e<M₅`、さらに logarithmic な相対上界、`M₅≤10⁸` の全サイズ排除。 | M₅ 自体が発散できる。M₅ は非基底根の直接の通常子積であり全子孫積ではない。 |
| binary-source 直下積 M₂ | odd-e で `a<M₂`。合成 s と非例外素数で `M₂>s²`。例外素数合同類は `67,3649 mod5000`。全域で任意 η>0 に対し eventually `M₂>s^(2−η)`。 | 下からの増大評価。実際の M₂ の上からの成長制限はない。全域近二次定理は非有効。 |
| 指数の素因数分解 | 固定 alphabet で multiplicity の有効上界、全約数 packet の大きな dyadic charge、素因数個数の相対制限。 | 新しい素数・増える alphabet・巨大な child products を止めない。 |
| prefix/合同探索 | 実際の低域 closure、強制素数、X の下界、次素数 cutoff、MITM certificate。 | 有限 prefix を延長し続ける可能性。小合同条件だけでは指数は上から抑えられない。 |
| 多点・lattice 圧縮 | 同時指数圧縮、signed marks、whole-source lattice、aligned primitive factors の条件付き有限性。 | 実際の森が有利な少数 marks・格子・低複雑度型を持つことが未証明。 |
| 素数経路の語複雑度 | 入れ子の modular return 禁止、各 suffix に private prefix、語複雑度超過の発散。固定 D 下の有効 finite gap。 | uniform D がない。可変語・diffuse profile が残る。 |
| 指数対の可除比較 | odd-e で a が真に割り込むと X が厳増、両指数共通可除で移送量跳躍を定量化。 | 急成長鎖や互いに比較不能な指数対は排除しない。 |

これらは多くの有効な必要条件を積み重ねるが、「ある量が大きくなくてはならない」を「その量は大きくなれない」へ結ぶ新しい一様入力がない。

## 5. 見落としやすい強い核：二つの弱予算条件

### 5.1 正準閉包の exact criterion

任意の正 a,e から、実際の二源 `2^a+1,5^e+1` の通常素因数を取り、各通常素数 p を一度ずつ `p+1` へ展開して正準閉包 U を作る。衝突があっても同じ頂点を再展開しない。下降性で U は有限。

\[
T=(2^a+1)(5^e+1)\prod_{p\in U}(p+1),\quad
B_2=v_2(T),\ B_5=v_5(T),\ c_p=v_p(T)\ge1.
\]

\[
E_c=\sum_{p\in U}(c_p-1),\quad D=\prod_{p\in U}p^{c_p-1},
\quad n_0=2^a5^e\prod_{p\in U}p.
\]

abundance `𝒜=σ*(n₀)/n₀` に対し

\[
2^{B_2-a-1}5^{B_5-e}D=\frac{\mathcal A}{2}.
\]

原本は

\[
(B_2\ge a+1\ \text{かつ}\ B_5\ge e)
\iff (B_2=a+1,\ B_5=e,\ E_c=0)
\iff n_0\text{ は unitary perfect}
\]

を主張・証明する。今回は ℓ=5 版の本文を読んだ。台帳には任意の distinguished odd prime ℓ への一般化も記録されているが、その全原本は今回確認していない。

衝突 `E_c≥1` なら weighted logarithmic deficit は

\[
\log\frac{2^{a+1}5^e}{2^{B_2}5^{B_5}}
>\log\frac{250}{247}+(E_c-1)\log\frac{12}{5}>0.
\]

葉 reciprocal sum `<601/1000`、collision accounting と source factor からこの評価を導く。無衝突の場合と小 a,e は別処理されている。有限 leaf/anchor 制限を仮定していないところが重要である。ただし **両予算を通る指数対が有限** とはまだ示されていない。

### 5.2 研究継続で使うべき判定形

必要なのは、大きい admissible `(a,e)` すべてについて

\[
a+1-B_2>0\quad\text{または}\quad e-B_5>0
\]

を示すこと。一側の `B₅<e` だけの一般主張は避ける。台帳は `(a,e)=(1122,43)` で `B₂=320,B₅=57` を記録し、five-budget が余剰でも binary-budget が不足する例を持つ。この例は H2 解ではないが、一側だけで一般 closure を扱う方針の障害になる。

## 6. 明示的に棄却・限定されている推論

1. **69 分岐は全 H2 の 69 候補ではない。** 既知 68 素数 prefix を仮定した探索の条件付き結果。元入力欠落は C08 で回収済みなので現在の障害として繰り返さない。
2. **distinct primes なら reciprocal sum が発散する、は誤り。** 大きい extra child の Graham loss はいくらでも小さくなりうる。
3. **`Σ(deg−1)=L−r` は分岐頂点数の下界ではない。** 上界方向の恒等式を逆用しない。
4. **`F(P)<2` は矛盾ではない。** 実際に `F(P)=2/((1+2^-a)(1+5^-e))<2` が必要。
5. **小素数への固定比率の漏出は強制されない。** Stewart 型評価は高指数 row の小素数部分の比率が小さくなりうることを示す。CRT で任意有限 incidence multiplicity と最小漏出 2 を同時実現できる。
6. **大きい target への合流は消失ではない。** 異なる供給元からの入射は receiving prime の exponent capacity に足し合わせる。落として数えると偽の deficit になる。
7. **support closure と exact dyadic balance は odd balance を意味しない。** arbitrary complex high rows・joint minimal leakage を持つ近似解への埋込みがある。全 receiving rows の正確な odd multiplicity が未充足。
8. **有限合同障害だけでは一様上界にならない。** 固定 modulus に対し巨大な prime indices を residue 1 に置ける。高素因数と全 descendant の予算が要る。
9. **intercept の大素因数は source/root 素因数とは限らない。** 実 balance `(a,e)=(18,4)` の `109→11→3` に intercept 11 の例がある。
10. **ブロック模型の K と実森 K を混同しない。** 古い整数模型の `K_block=1` 記述は C10 で訂正済み。`129→65` は smooth multiplier 10 を持つ。
11. **固定支持 S-unit solution 数、sparse exceptional primes、零密度は有限高さを意味しない。** 特に near-quadratic 下界を absolute cap と言わない。
12. **Miller–Rabin 生存を primality としない。** 過去の safe sieve は合成数の排除だけに用いる overenumeration。failed/cancelled CI を K に数えない。
13. **一部 arithmetic module のカーネル通過は analytic theorem の形式化ではない。** 過去の K 宣言数は import や監査出力の重複を除く必要があり累計を機械的に足せない。

## 7. 大素数境界の原本から得られる方法上の制約

一般 UPN で repeated prime block と 2 を primary sources とし、普通の singleton 頂点だけ展開する。境界 `Q` を越える target の全入射 multiplicity を残す exact cut identity は既にある。純一子鎖では `2Y_next≤Y+1` が等号となり、固定比率の log mass 損失は強制されない。`Q<q≤2Q−1` に落ちる terminal band と repeated receiver を明示して数える必要がある。

`SMALL_LEAKAGE.md` はさらに強く、有限個の指定された高指数 row と任意の有限 primitive collision matrix、small-prime part=2 が、support-closed、exact dyadic、abundance が 2 に下から近づく整数列に共存できることを示す。選ばれた高 row が全 log mass を支配するとまでは言っていない。これを本物の UPN counterexample と呼ぶのも誤りである。

従って有効な新入力は receiving rows の **正確な奇素数多重度と更なる出力**、または二源の joint budgets のうち未使用の制約に働く必要がある。高指数 row ごとの漏出下界だけでは既存反模型に当たる。

## 8. 最新研究へ渡す要点

- 初期の conditional bounded-complexity theorem と有限 prefix 延長の再提出を避ける。
- odd-e 専用結果を even-e に移さない。M₂/M₅/X/anchor 数などの定義を原本と合わせる。
- 新しい量に言い換える場合、既存 L,K/intercept support/additive complexity の単なる同値化でないか確認する。
- 通常素数 multiplicity capacity を保つ、両源を同時に扱う、全 growing regimes に効く入力が本質的。
- 候補命題には既存の composite-label multi-ray、closed near-solution、CRT incidence constructions を当ててから証明に進む。
- この監査は過去台帳前半と選定 6 原本の読解であり、全 437 リンク先や原研究全体の独立再証明ではない。最終報告でもこの範囲を明記する。

今回、新しい定理を証明したとは主張しない。前半台帳の到達点・失敗形・定義の監査を完了した。
