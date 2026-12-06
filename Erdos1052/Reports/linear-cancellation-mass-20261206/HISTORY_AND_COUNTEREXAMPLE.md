# 線形合同頂点上界の既存研究照合と、残差 61 の実例

2026-12-06 JST。過去台帳の監査対象 snapshot：`miracleyacchi-lab/open-math-research` main `c0849779b58cad018e05b81061345c8d1baaaefb`。今回の継続開始は `bba795aa993dcf136963f8159b15577bf1b2b572`、開始時の台帳 blob は `e317f1c663c86efdbb566773e700a8feea66b6d7`。前回の Boolean cancellation 追記も原文で参照した。

本メモは独立数学監査の補助資料である。公式提出・公開・Lean 形式検証を行ったという意味ではない。

## 1. 監査範囲

先行監査では `Erdos1052/LEDGER.md` の **1–1700 行を全文読解**した。対象部分は 358,333 文字、リンク 439 箇所・異なるリンク先 437 件。長行の出力欠落は分割して再読した。さらに正確な H2 型、K20/K21 の Lean ソース、weak-budget 同値の原証明、大素数境界、小素数漏出に関する計 6 原本を全文読んだ。詳細は[前回の HISTORY_AUDIT.md](../boolean-cut-cancellation-20261206/HISTORY_AUDIT.md) にある。

今回の差分監査では、3397 行の**全台帳本文をキーワード検索**した。検索には `2p+1`、`−1/2`、`nearest marked ancestor`、`marked ancestor`、`A+2B`、`m/3`、同 residue の頂点数、affine/residue/mass/marked count などを用いた。全文検索を、全 3397 行の逐語精読や全リンク先の独立再証明とは呼ばない。

近接する次の節を本文で照合した。

| 既存報告 | 読んだ台帳範囲 | 内容と今回との差 |
|---|---:|---|
| [aggregate-affine](https://github.com/miracleyacchi-lab/open-math-research/blob/c0849779b58cad018e05b81061345c8d1baaaefb/Erdos1052/Reports/aggregate-affine-20261204/PROOF.md) | 1507–1517 | 一つの selected vertex 以外の charge を使い、affine 展開から source root の高さ・質量を抑える。今回の全内部頂点の合同クラス個数上界とは異なる。 |
| [order-affine-dispersion](https://github.com/miracleyacchi-lab/open-math-research/blob/c0849779b58cad018e05b81061345c8d1baaaefb/Erdos1052/Reports/order-affine-dispersion-20261204/PROOF.md) | 1802–1814 | 共通する source order modulus の下で、低 residual budget を持つ真の source roots の質量を数える。今回には低 residual 仮定も root 限定もない。 |
| [path-residue-oscillation](https://github.com/miracleyacchi-lab/open-math-research/blob/c0849779b58cad018e05b81061345c8d1baaaefb/Erdos1052/Reports/path-residue-oscillation-20261204/PROOF.md) | 2025–2041 | 累積指数を円周上で丸める位相幅・ideal oscillation の評価。頂点ラベルが `−1/2 mod m` であることから数を抑える定理ではない。 |
| mandatory-internal-child / dyadic-padding-budget | 2149–2174 | 特定の内部子の residue を強制する計算証明書と、弱い局所合同条件の補修模型。任意 modulus に対する全 marked vertices の個数は数えていない。 |
| [protected-three-cut](https://github.com/miracleyacchi-lab/open-math-research/blob/c0849779b58cad018e05b81061345c8d1baaaefb/Erdos1052/Reports/protected-three-cut-20261204/PROOF.md) | 2178–2196 | 累積 valuation cut の予算、protected 3 の補正、bounded-core exposure。今回の nearest marked ancestor 圧縮とは適用する量が異なる。 |

加えて、今回の `boolean-cut-cancellation-20261206/PROOF.md` と既存の `dual-residual-ratios-20261206/PROOF.md` は全文読んだ。

**照合結果：** 任意の odd `m≥5` に対し、実際の source forest にある `m | 2p+1` の全頂点を `O(log(source root product)/log m)` で数える同じ定理は、確認した台帳記録には見つからなかった。古い affine 展開を用いる点は共通するが、対象・仮定・結論が同じではない。これは台帳と選定原本の範囲での差分評価であり、全アーカイブ・全世界の文献に対する優先権や新規性の主張ではない。

過去 Lean/Python の全再実行はしていない。下記の既知 E に対する整数恒等式と有限 cut 計算は今回独立に実行して確認した。

## 2. 実際の E における cancellation prime 61

### 2.1 整数と完全な二源森

\[
a=18,\qquad e=4,\qquad
P=\{3,7,11,13,19,37,79,109,157,313\},
\]
\[
n=2^{18}5^4\prod_{p\in P}p
=146361946186458562560000.
\]

直接の整数計算で

\[
(2^{18}+1)(5^4+1)\prod_{p\in P}(p+1)
=2^{19}5^4\prod_{p\in P}p=2n
\tag{E}
\]

を確認した。全普通ラベルは相異なる素数である。二源は

\[
2^{18}+1=5\cdot13\cdot37\cdot109,\qquad
5^4+1=2\cdot313.
\]

完全 binary forest は

\[
D_2=\{3,7,11,13,19,37,109\}
\]

で、通常辺と smooth multiplier は次の通り。

| p | p+1 | 通常の子 |
|---:|---:|---|
| 13 | `2·7` | 7 |
| 37 | `2·19` | 19 |
| 109 | `2·5·11` | 11 |
| 11 | `2²·3` | 3 |
| 7 | `2³` | なし |
| 19 | `2²·5` | なし |
| 3 | `2²` | なし |

完全 five forest は

\[
D_5=\{79,157,313\},\qquad
313+1=2\cdot157,\quad157+1=2\cdot79,\quad79+1=2^4\cdot5.
\]

従って、正しい移送量は

\[
X=v_5(2^{18}+1)+\sum_{D_2}v_5(p+1)=1+2=3,
\]
\[
Y=\sum_{D_5}v_2(p+1)=1+1+4=6.
\]

terminal residuals は

\[
t_2=5^3-2^6=61,\qquad
t_5=2^7-5^3=3,
\]

で、`t₂+t₅=2⁶`、`gcd(t₂,t₅)=1` を満たす。

### 2.2 非空の完全 complement と二つの residual

binary source を選び、祖先閉 cut の complement を

\[
I=\{7,19,37\}
\]

とする。これは通常の子について閉じている。対応する cut は

\[
A=D_2\setminus I=\{3,11,13,109\}
\]

であり、source roots から見て祖先閉である。

`β=2, γ=5, d=Y=6, k=X=3` とする。I の own/cross charge は

\[
h=3+2+1=6,\quad w=1,\quad j=k-w=2.
\]

I の根は 7 と 37 なので

\[
R=7\cdot37=259,\qquad V=2^6\cdot5=320.
\]

reverse residual と forward residual は

\[
\delta=V-R=61,
\]
\[
u=5^jR-2^{d+h}=25\cdot259-2^{12}=2379=61\cdot39.
\]

従って

\[
g=\gcd(u,\delta)=61,\quad x=\delta/g=1,\quad y=u/g=39,\quad L=39.
\]

dual identity も整数で確認できる。

\[
u+5^j\delta=2379+25\cdot61=3904=2^6\cdot61=2^h t_2.
\]

reduced identities は

\[
2^6=39+25\cdot1,\qquad
259=5\cdot39+2^6\cdot1.
\]

### 2.3 この実例が否定すること・否定しないこと

61 は P に含まれず、

\[
\gcd(61,n)=1.
\]

式 (E) の左辺は `2n` に等しいので、61 は本物の二つの source やどの row `p+1` の素因数でもない。それでも **非空 cut の共通 cancellation factor が 61** になる。

従って、追加仮定なしに

> residual cancellation の素因数は actual support に現れ、ordinary incoming multiplicity または receiving capacity を消費する

とする橋渡し命題は、実際の E について既に偽である。weak-budget criterion の `B₂,B₅` は本物の source/row の valuation を数える。差として作る u,δ の素因数をそのまま供給予算へ加算できない。

同じ例で reduced ratio の素因数支持も support 内に限定されない。`I={3}` とすれば `V=4,R=3,δ=1,u=125·3−2⁸=119=7·17` なので、`y=119` の素因数 17 は P の外にある。

この整数は **e=4 であり、H2 の e≥41 を満たさない**。従って H2 の反例でも、H2 に固有の追加条件を使う橋渡し命題への反例でもない。一般 E の構造だけを使う無条件の橋渡しを否定する実例である。

## 3. 新 marked-vertex bound の独立数学点検

実際の source forest で `T={p:m|2p+1}`, odd `m≥5` とする。T の nearest marked ancestor を親とする圧縮森を考える。

- 圧縮子の個数が 2 以上なら、子ラベル積は親ラベル以下。通常 frontier のラベル積は、ある頂点をその通常の子へ展開すると減少するからである。
- 圧縮 unary edge `p→q` は `p=Aq−B`, `A≥2`, `1≤B≤A−1` を満たす。間にある枝の side-child products は A に含められる。
- `m|2p+1,2q+1` から `m|A+2B−1`、従って `A>m/3`。
- `q≥(m−1)/2` と `q≥3` から `p/q>sqrt((m−1)/2)`。m=5,7 は `A≥2,3` で直接確認でき、m≥9 では `T₀=(m−1)/2≥4` として `p/q>(2T₀²−T₀+2)/(3T₀)≥(T₀+1)/2>sqrt(T₀)`。
- marked leaf は `p≥(m−1)/2`。

圧縮森の葉数 ℓ、unary 数 u、分岐数 b、根数 r について `b≤ℓ−r`、従って `|T|≤2ℓ+u−r`。対数を telescope すると

\[
|T|\log((m-1)/2)<2\log R_{\rm source}
\]

を得る（T が非空の場合）。ここで `R_source` は真の source roots の積。smooth mass まで緩める必要はない。source が `βⁿ+1` なら `R_source≤βⁿ+1`。

### 定理域の注意

1. 空 source forest に strict `<` をそのまま書くと `0<0` となる。全域版では `≤`、または非空性を明示する。H2 では両 source forest の非空性は既存の葉数下界から得られる。
2. cancellation cube の半数が同じ modulus で割れることから、すべての changed roots に `m|2p+1` を導く rigidity には **dimension r≥3** が必要。r=2 の偶 parity は `m|(p₁+p₂+1)`、奇 parity は `m|(p₁−p₂)` だけでも起こり、個別 `2p_i+1` は導けない。従って r≤2 の状態を同じ例外 cut 数上界に混ぜない。
3. frontier が T に含まれる cut の数が `≤2^|T|` という結論は正しい。complement は frontier の根とその完全子孫から一意に復元できる。ただし、すべての cut がその性質を持つとは主張しない。

## 4. 未解決の橋渡し

今回の線形合同頂点上界は actual source mass から例外状態の数を抑える構造的上界である。一方、残差 61 の例が示すように cancellation primes 自体を ordinary supply として課金することはできない。

また、最小反例を選ぶだけでは small reduced-height cut は得られない。binary の forward residual `u=1` は小さい a の exact E を再構成するが、H2 の合同除外を保存するかは別に確認が必要であり、`L=max(u/g,δ/g)` が小さい一般の場合は `u=1` と同じではない。

今回、一般 H2 の absolute a bound、全域 small-height cut の存在、両 weak-budget の少なくとも一方の不足は証明していない。

## 5. 保存直前の同時更新の照合

最新 main `ed89685998f4caae7aac460768982e72efe83f02` で、台帳に [frontier-private-coordinates-20261206](../frontier-private-coordinates-20261206/PROOF.md) が追加されていることを検出した。追加前の台帳本文は完全に保持されており、追記後の blob は `a586974007a84d6ede284af22e60823da1297726` だった。

その報告の固定 commit `7a3305b158384241478d3e47ed430ca7839164a0` から、公開済みの証明全文（blob `2d71e99df3d15efc164516f64d82d2a196954c51`）と検証出力（blob `933249d6b437e190ce31608b253026ac2c691caf`）を読んだ。今回、その別報告の全コードを再実行したとはしない。

同報告は任意の互いに交わらない切断ブロックの private-prime coordinates による積の単射性、固定次数での積の分離、約分因子の積による群分けを扱う。保護された modulus が十分大きく、残差の積が十分小さいことを仮定すると指数の上界を得るが、その条件を満たすブロックの存在は未証明と明記されている。

今回の主定理は、全実頂点の `m|2p+1` という条件の個数を根の積から抑えるもので、同じ定理の言い換えではない。一方、今回の full-frontier density 上界から、同報告の residual-product 上界・小さい群数・十分なブロック数を直ちに導くこともできない。特に任意深さのブロックを、同じ1段の full-frontier Boolean cube と混同しない。61の例も、同報告が用いる `g_i` と実際の供給積との互いに素性とは矛盾しない。

今回の台帳追記は、この同時更新を含む最新本文をそのまま保った末尾に加える。
