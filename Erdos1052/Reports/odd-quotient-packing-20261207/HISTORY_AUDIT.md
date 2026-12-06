# 大きい奇素数への source 拡張：原典監査と残る境界

## 0. この監査の範囲

参照基点は `miracleyacchi-lab/open-math-research` の main `178147928dcc4eb0ab9999d9b9336a894a540a14`、台帳 blob `74c6f0c4e4d4bfa746f25fcef141ff6bc6bd1a9d`。今回の継続では、その台帳全体を対象とするキーワード検索と、下記 **20 原典の全文読解**を実施した。全台帳を逐行で再読したという意味でも、全歴史的証明・計算を再検証したという意味でもない。

20 原典の取得内容は `prime_escape_sources/` に保存し、すべてのローカル Git blob が取得時の immutable blob と一致することを確認した。`prime_escape_history_manifest.json` にパス、blob、ローカル SHA-256、読解範囲を記録した。原典の計算プログラム、過去の巨大 contraction certificate、Lean 検証、Matveev・Xiao 等の外部定理を今回は再実行・再証明していない。読解対象は公開された原典本文であり、各本文が言及する未公開の長い原稿・ZIP 全体は今回の読解に含まれない。誤った候補パス 1 件の 404 は正しい `two-source-cap` の原典に修正した。

結論は次の四点である。

- 大きい新根の **根自身だけの abundance が 1 に近づくこと**は、既存の一様ラベル尾部評価から既に従う。新根の子孫全部が大きい、という結論にはならない。
- 根の数・葉数・分岐数と、正の五進付値を持つ頂点・根の木・円分 packet の数は異なる。固定 \(X\) だけで直ちに抑えられるのは後者であり、二進森林全体の個数の一様上界は、この対象監査では見つからない。
- \(a=2s\) の signed factor を使う \(q\equiv1,3\pmod8\) 制約には明確な既出の奇数 \(e\) 版がある。全 \(e\) の ordinary-admissible source への拡張は、別に既出の法 3 の積の議論と合成できる。
- true-root 除去後の直下の子の積が、固定 \(X\) では \(2^{a-o(a)}\) になるという整理は正しい。ただし既存の root-removal 恒等式と leaf-budget root count の直接系であり、二層目以降にそのまま反復することはできない。

## 1. 定義と付値予算

対象の必要条件は正整数 \(a,e\) と、\(2,5\) を除く相異なる素数の有限集合 \(P\) に対する
\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]
ordinary prime の右辺付値は 1 なので、各 ordinary prime は左辺でちょうど一度供給される。二つの source と各 \(p+1\) の普通素因数から、下向きに完全な二つの森林 \(D_2,D_5\) が得られ、その普通素数集合は互いに素である。

\[
h_p=v_2(p+1),\quad w_p=v_5(p+1),\quad
F(S)=\prod_{p\in S}\left(1+\frac1p\right),
\]
\[
c=v_5(2^a+1),\qquad
X=c+\sum_{D_2}w_p,\qquad Y=\sum_{D_5}h_p.
\]
既存の正確な収支は
\[
(1+2^{-a})F(D_2)=\frac{5^X}{2^Y},\qquad
(1+5^{-e})F(D_5)=\frac{2^{Y+1}}{5^X},
\]
\[
Y=\lfloor X\log_2 5\rfloor,\quad
\sum_{D_2}h_p=a-Y,\quad
\sum_{D_5}w_p=e-X,\quad F(P)<2.
\]
以下では \(e\) を奇数に限定する箇所を明記する。それ以外は偶数 \(e\) を含む。[PE03][PE07][PE18]

**混同しない三種類の charge。** root \(p\) 自身の \(w_p\)、その root の完全な子孫木の総和 \(W(p)=\sum_{T(p)}w_v\)、円分 packet の direct source 五因子を含む総 charge \(W_d\) は異なる。例えば \(w_p=0\) でも、その木は \(W(p)>0\) になり得る。

## 2. 根自身の reciprocal / abundance に対する既存の上界

### 2.1 一様ラベル尾部：固定 \(X\) を仮定しない既出評価

`shared-frontier-ray-gap` §2 は、完全な相異なる普通素数森林 \(S\) の任意の整数 \(M\ge2\) に対し
\[
\sum_{\substack{p\in S\\p>M}}\frac1p
 \le U(M):=\sum_{h\ge1,w\ge0}
       \min\left(\frac2M,\frac4{2^h5^w}\right)
 =O\!\left(\frac{(\log M)^2}{M}\right)
\]
を証明している。葉始点の経路分割と
\(p_{\rm parent}-1\ge2(p_{\rm child}-1)\) を使う。原典は \(U(M)\) の厳密な有限有理数表示と、有限個の合成 smooth leaf 候補を除去する改善も与えている。[PE07]

したがって、全根が \(M\) より大きい任意の根集合 \(R\subset S\) に対して
\[
0\le \log F(R)\le\sum_{p\in R}\frac1p\le U(M)\longrightarrow0.
\]
ここで \(\log\) は自然対数。この系は根の数の上界を必要としない。

全森林の ordinary 五進 charge が \(K\) 以下で \(M=2^m\) のとき、同じ原典はさらに
\[
\sum_{\substack{p\in S\\p>2^m}}\frac1p
 \le \frac{2(\pi(m)+K+2)}{2^m}. \tag{2.1}
\]
を明記する。mixed leaf は高々 \(K\) 個、pure leaf は相異なる Mersenne 素数指数を持つことを用いる。固定 \(K\) ではこれは \(O_K(\log M/(M\log\log M))\) の形になる。単に \(O_K(\log M/M)\) として使ってもよい。

**適用境界。** 新根がすべて大きくても、その子孫は小さい固定素数に到達し得る。\(F(R)\to1\) を \(F(\bigcup_{p\in R}T(p))\to1\) に置き換える推論は成り立たない。

### 2.2 distinct arithmetic progression roots の調和和

前回の exact order 条件により、actual primitive packet の index を \(n=bd\) とすると各 ordinary root は
\[
\operatorname{ord}_p(2)=2n,\qquad p\equiv1\pmod{2n}.
\]
異なる \(n\) の true-root 集合は異なる解の間でも互いに素である。これは以前から用いられている exact-order の帰結であり、子孫の解をまたぐ互いに素性ではない。[PE08][PE09][PE13]

相異なる正整数 \(j_i\) により \(p_i=1+Mj_i\)、\(\prod p_i\le A\) と書けるなら、昇順に \(j_i\ge i\) なので
\[
r\log(M+1)\le\log A,\qquad
\log F(\{p_i\})<\frac{H_r}{M}
 \le\frac{1+\log r}{M}\quad(r\ge1). \tag{2.2}
\]
primitive packet では \(M=2n\)、その根積は \(2^n+1\) 以下だから、根だけの寄与に \(O(\log n/n)\) が出る。固定 \(a_0=bu_0\) を \(a_0\ell\) に拡張する新根には \(M=2b\ell\)、根積 \(A\le2^{a_0\ell}+1\) を使える。

式 (2.2) のこの一般形の明示は、今回読んだ 20 原典と対象台帳検索では見つからなかった。ただし、distinct residue roots の調和和という機構には、既存 star-frontier の charged-root 評価 \(H_X/2^{k+2}\) がある（今回は当該原典を全文再取得せず、台帳 2108・2139 行の記録で確認）。また固定 \(X\) の actual 森林では (2.1) が既に使える。従って「根の寄与が初めて消えると分かった」と表現するのは不正確である。(2.2) の利点は charge bound や完全子孫の量的評価を使わず、根の order・相異性・積から直接導ける点である。

### 2.3 解をまたぐ全 primitive root 集合の既存 summability

`weighted-order-mass` は、intrinsic ordinary tree が相異なるラベルを持ち \(F(T)<2\) である素数 \(p\) の集合 \(\mathcal A\) について
\[
\sum_{p\in\mathcal A}p^{-\sigma}\lambda^{W(p)}=C_\sigma<\infty,
 \quad \lambda=10^{-8},\quad 13/50<\sigma<1
\]
を証明している。公開証明には 504,900 状態の有限 contraction certificate への依存がある。今回そのプログラムを再実行してはいない。[PE09]

異なる解に現れる全 distinct primitive indices \(n\) に対し、根の最大値 \(P_n\)、根の対数質量 \(L_n=\sum\log_2p\)、packet charge \(W_n\)、degree \(D_n=b\varphi(d)\) を使って
\[
\sum_n \frac{L_n}{\log_2P_n}
 P_n^{-\sigma-\log_2(1/\lambda)W_n/L_n}\le C_\sigma,
\]
特に \(W_n\le K\) の族に
\[
\sum_n \frac{(D_n-7)_+}{P_n^\sigma\log_2P_n}
 \le C_\sigma\lambda^{-K}. \tag{2.3}
\]
これは共通 upper host を仮定せず、既に全体に渡る量を扱っている。

**残る境界。** \(P_n\) の上界なしでは (2.3) の各項は急速に小さくなり得る。原典は \(P_n\le n^B\) を追加した条件付き指数個数上界を持つが、その仮定自体を全 actual packet に証明してはいない。根が巨大になることと級数が収束することは矛盾しない。

## 3. 法 3 と signed factors：既出範囲と全 \(e\) への整理

### 3.1 普通素数 \(2\bmod3\) の容量

普通素数 \(p\equiv2\pmod3\) は \(p+1\) で 3 を供給する。ordinary 3 の許容付値が 1 なので、全 ordinary 支持にそのような頂点は高々一つ。3 が source から供給されていれば、そのような頂点は存在しない。

`divisor-chain-cap` §3 は、\(a=2s\)、奇素数 \(q\mid s\)、\(q\ne5\) の subsource
\[
2^{2q}+1=5Q
\]
で \(Q\equiv1\pmod3\)、3 は根でないことを使い、\(Q\) に \(2\bmod3\) の根が一つでもあれば、積の符号から二つ以上必要になり衝突すると明記している。これは **両 \(e\) 奇偶**で使われ、有限の \(q\le149\) 排除証明書に適用されている。[PE02]

### 3.2 signed residue 条件の明確な既出

奇数 \(r\) に対し
\[
A_r^\pm=2^r\pm2^{(r+1)/2}+1,\quad
\chi(r)=(-1)^{(r^2-1)/8},\quad
B_r=A_r^{-\chi(r)},\quad C_r=A_r^{\chi(r)}.
\]
\(B_r\) は 5-free half、\(C_r\) は 5-bearing half で、
\(B_rC_r=2^{2r}+1\)、\(\gcd(B_r,C_r)=1\)。

`dual-signed-layers` は奇数 \(e\) を仮定して、\(B_r\bmod3\) が \(r\equiv1,3\bmod8\) で 1、\(r\equiv5,7\bmod8\) で \(-1\) と計算し、全 \(r\mid s\) に \(r\equiv1,3\bmod8\) を導く。`signed-charge-cores` §2 も **every divisor \(d\mid s\)** について同じ条件を明記する。[PE01][PE11]

したがって符号障害そのもの、奇数 \(e\) での全 divisor 制約、そこからの \(q\mid s\Rightarrow q\equiv1,3\bmod8\) は既出である。

### 3.3 全 \(e\) / ordinary-admissible source への直接合成

\(q\ne5\) では \(v_5(2^{2q}+1)=1\)。もし \(q\equiv5,7\bmod8\) なら \(B_q\equiv-1\bmod3\)。§3.1 の ordinary root product \(Q\equiv1\bmod3\) と合わせると \(C_q/5\equiv-1\bmod3\)。両者は互いに素なので、それぞれ少なくとも一つずつ異なる \(2\bmod3\) ordinary root を持ち、3 の供給が衝突する。従って
\[
q\mid s,\ q\ne5\quad\Longrightarrow\quad q\equiv1,3\pmod8. \tag{3.1}
\]
この証明は full balance の abundance 予算も \(e\) の奇偶も使わず、source と successor の ordinary admissibility で足りる。

今回の読解範囲では (3.1) をこの弱い仮定で明示した原典は見つからなかった。位置付けは **既出の signed residue と全 \(e\) の ordinary-product parity を合成した仮定の弱化**が妥当であり、符号機構を新発見と数えない。

一般 \(s\) でも \(B_s\bmod3=(-2/s)\)。source の direct five 付値 \(c\) が奇数で \(s\equiv5,7\bmod8\) なら二つの 5 除去 halves がともに \(-1\bmod3\) となり衝突する。既存の \(c\le2\)（\(25\mid s\) なら 41 と 101 の 3 二重供給）と (3.1) を合わせれば、\(5\nmid s\) では \(s\equiv1,3\bmod8\)、\(5\mid s\) では \(s\equiv5,7\bmod8\) が必要になる。[PE06][PE13]

大きい奇素数 \(\ell\) の候補を無限個まとめて除く制約ではあるが、許容類 \(1,3\bmod8\) 内の大きい素数を抑える数値上界ではない。

## 4. 固定 charge で使える最強の一般個数制約

### 4.1 頂点・根・葉・分岐を区別する

| 対象 | 実際に使える上界 | 仮定・境界 |
|---|---|---|
| 二進森林の \(w_p>0\) 頂点 | \(X-c\) 以下 | 各頂点が少なくとも一単位を消費 |
| 正の ordinary 五進 charge を持つ root の木 | \(X-c\) 以下 | \(w_p>0\) の root 自身だけを数えるのではない |
| 正 charge の primitive packet | \(X\) 以下 | direct source 5 も含める |
| 五進森林の全 ordinary 頂点 | \(|D_5|\le Y=\lfloor X\log_2 5\rfloor\) | 各頂点が \(h_p\ge1\) を消費 |
| 二進の全 root・全葉・全分岐 | \(a\) も使う次の leaf-budget bound | 固定 \(X\) だけで一定個数とはならない |

任意の disjoint complete root trees の集合に \(V=\sum h_p,W=\sum w_p\) を取り、一つずつ相異なる counting leaf を選ぶと、
\[
r\le\pi(T)+\frac VT+
 \min\!\left(V,W,\left(\frac{9VW}{2}\right)^{1/3}\right),
 \qquad T\ge1. \tag{4.1}
\]
mixed leaf の相異なる \((h,w)\) 対を三角領域に詰めることから \(2M^3\le9VW\)、pure leaf の指数和から \(\pi(T)+V/T\) が出る。[PE06]

同じ counting proof を全葉に適用しても同形の葉数上界が得られる。有限森林の正確な恒等式
\[
L-r=\sum_{\text{internal }v}(\deg(v)-1)
\]
により分岐頂点数 \(B\) は \(B+r\le L\)。これらは分岐数の **上界**であり、正の損失の下界ではない。

全 binary forest で \(V=a-Y\le a,W=X-c\le K\)、\(a\ge64\)、\(T=\sqrt{a\log_2a}\) とすると、原典の初等評価 \(\pi(T)\le9T/\log_2T\) から
\[
r\le19\sqrt{\frac a{\log_2a}}+K. \tag{4.2}
\]
\(K\) のみの上界ではなく、root count が \(a\) に対し sublinear であるという既存の直接系である。

### 4.2 prime-power layer と全 divisor 数

初期の multiplicity budget では、奇数 \(a\) に
\(\tau(a)-1\le X,\ \Omega(a)\le X\)、一般 even dyadic base \(b\) に
\(\Omega(a_{\rm odd})\le D_b(X+1)+1\) がある。これは値の大きい素因数を許す。[PE14]

その後の原典には次の強化がある。

- H2 domain の \(8\nmid e,\ v_2(a)\ne2\) では、正 charge layer と pure first layer / no-consecutive-pure 条件から \(\Omega(a_{\rm odd})\le2X+3\)、相異なる奇素因数は高々 \(X+3\)。[PE08][PE12]
- original odd-\(e\) H2 の追加 mandatory-core 入力を使えば、five-free signed half の charge だけで \(\Omega(s)\le W(B_s)\le X-4\)。この追加 H2 入力の昔の計算は今回は再実行していない。[PE11]
- 最も後の `auxiliary-prime-local-charge` は、全 exact \(E\)、両 source、全 dyadic valuation について
\[
\tau(n_{\rm odd})=O_\varepsilon\!
  \left(\log(K_\beta+2)^{2+\varepsilon}\right), \tag{4.3}
\]
ここで \(K_\beta\) は **最大 primitive packet cross charge**。従って
\[
\tau(a_{\rm odd}),\tau(e_{\rm odd})
 =O_\varepsilon(\log(X+2)^{2+\varepsilon}),
\]
\[
K_2,K_5\gg_\varepsilon
 \frac{X}{\log(X+2)^{2+\varepsilon}}. \tag{4.4}
\]
を与える。先行 binary \(4+\varepsilon\)、中間 \(3+\varepsilon\) で止めるのは不十分である。[PE03][PE20][PE19]

同じ最新原典 §6 は、local charge \(\le K\) の marked prime-power layers を一つの actual host 内で
\[
J_{\rm low}(K)=6R(3R+1)=O(\log(K+2)^4)
\]
個以下に抑える。全 prime-power layer がその bound 以下なら
\(\Omega(a_{\rm odd})\le2J_{\rm low}(K)\)、
\(\Omega(e_{\rm odd})\le J_{\rm low}(K)\)。
actual common host 内の bounded-charge divisor cone は
\(2^{2J_{\rm low}(K)}\) 個以下となる。これは以前の exponential-in-\(K\) な \(C_\beta(K)\) を改善している。[PE12][PE19]

**二つの注意。** (4.3) の最大は primitive packet 全体の最大であり、prime-power layers だけの最大に無条件で置換できない。また一つの host 内で異なる packets の葉が互いに素であることを、異なる解の間に拡張できない。

\(\tau(\ell)=2\) なので、これらの強い個数制約でも単一の大きい奇素数の値は抑えられない。

### 4.3 charged root order への既存還元

`charged-order-quadratic` は H2 domain に
\[
ab\le B^2,\qquad
B=\max\!\left(10,\ \operatorname{ord}_p(2)/2:
  p\text{ は正 ordinary 五進 charge の木を持つ true root}\right)
\]
を証明する。\(k=1\) では charged packet indices の lcm が full \(a\)、奇数 \(a\) でも full core、高い dyadic layer では一つの prime-power residual だけが残る。[PE13]

奇数 \(e\) ではさらに five-free signed half 単独の charged root orders の lcm が \(s\) になる。[PE11] 固定 \(X\) ではそれらの根の木は高々 \(X\) 個だが、その order や根の値は依然として上に抑えられていない。

## 5. true-root layer を除いた後のほぼ全質量：正しい直接系

### 5.1 原典に既にある恒等式

`two-source-cap` §1 は true roots を除去した下方閉森林 \(B_2\) の root product を \(M_2\) と定義して
\[
2^{H_{B_2}}5^{W_{B_2}}=M_2F(B_2)<2M_2
\]
を明記する。§6 では even \(a\) の true root は \(h=1\) であることを用い、
\[
a=Y+n_2+s_{I,2}+H_{B_2}
\]
および mixed-root-leaf count を含む量的な \(a\) の上界を既に得ている。[PE18] 以前の root-only source normalization も同じ行積の消去を使う。[PE15]

### 5.2 leaf-budget bound との合成

even \(a\) とし、true ordinary root 集合 \(R\)、\(r=|R|\)、
\(w_R=\sum_{p\in R}w_p\)、直下の ordinary child の積
\(J=\prod_{p\in R}\prod_{q\in C(p)}q=M_2\) とおく。子は ordinary supply 一意性から重複しない。

各根の \(h_p=1\) なので正確に
\[
J=\frac{(2^a+1)F(R)}{2^r5^{c+w_R}},\qquad
H_{B_2}=a-Y-r. \tag{5.1}
\]
\(c+w_R\le X\le K\) から
\[
\log_2J>a-r-K\log_25
 \ge a-19\sqrt{\frac a{\log_2a}}-K(1+\log_25). \tag{5.2}
\]
また \(r\ge1,F(R)<2\) より \(\log_2J<a+1\) でよい。従って固定 \(K\)、\(a\to\infty\) では
\[
\frac{\log_2J}{a}\to1,\qquad
H_{B_2}=a-o(a).
\]
二進 root layer 自体の dyadic charge \(r\) は \(o(a)\) であり、ほぼ全対数質量が直下の ordinary child product に残る。

式 (5.2) のこの明示形は、今回の原典読解では見つからなかった。しかし (5.1) は既出で、(4.2) を代入するだけである。**既出結果の統合・定量的な直接系**と記載し、child product の新たな無条件 upper bound としては扱わない。

odd \(a\) では true roots に \(h_p\le2\) が既知なので同じ消去から
\[
\log_2J>a-2r-K\log_25
\]
も得られる。従って fixed \(K\) の \(J=2^{a-o(a)}\) 自体はこの粗い形で両 \(a\) 奇偶に成立する。[PE18]

### 5.3 なぜ depth にそのまま反復できないか

二層目以降の frontier roots は source \(2^a+1\) の直接の根とは限らない。そのため \(\operatorname{ord}_p(2)\) による \(h_p=1\) を使えず、内部の一頂点が大きな dyadic charge を消費し得る。有限 depth と (4.2) だけから全 dyadic charge が \(o(a)\) になるとは言えない。

今回の targeted ledger 検索と上記原典には、「固定 \(X\) と fixed maximum depth のみで \(a\) を一様に抑える」と明示した一般定理を見つけなかった。これは存在しないという網羅的主張ではない。既存 star / bounded-residual / bounded-mark-complexity の定理は、それぞれ別の追加仮定を置く。根の \(h=1\) を内部の子にも使うことは、その仮定を省略する誤りになる。

同様に half-mass-divisor-cut は、任意 cut の小さい **abundance tail** を仮定して指数を局所化するが、その小さい tail が十分な own-height を残す cut に常に実現するとは証明していない。[PE17]

## 6. まだ閉じない大きい \(\ell\) の経路

固定 \(X\) の divergent source family には、以前から、有限集合の小さい smooth leaf が無限個の異なる marked packet indices に繰り返し属する必要があることが分かっている。より強い shared-frontier result は、任意 cutoff \(B\) より上にある二つの bounded actual frontier subtrees の反復まで与える。[PE08][PE07]

新しい true roots は異なる index について互いに素で、その寄与は小さくなる。にもかかわらず、その下の fixed low leaf / fixed subtree は異なる解で繰り返し現れ得る。この重複を「ordinary supply 一意性」によって一律禁止することはできない。一意性が直接禁止するのは **同じ一つの actual host 内**の二重供給である。

global summability (2.3)、近指数サイズの直下積 (5.2)、charge 個数 bound (4.3) を併用しても、現在確認した証明は以下を強制する向きに留まる。

- 新しい根や charged ancestor roots が大きくなる。
- root layer だけではほぼ全 own-height を消費できず、子孫に大きい量が残る。
- bounded-charge packet には小さい leaf / frontier subtree が必要で、それらが異なる指数に反復する。

これらを同時に満たせないことを示す arithmetic mechanism、またはその反復回数・ancestor odd order の一様上界が、なお必要である。源の完全性を外した relaxed tree は、この隙間を埋める \(E\) 反例にはならない。

## 7. 原典一覧と検証区分

以下はすべて今回の基点 main から取得し、公開本文を全文読んだもの。詳細パスと full blob は manifest に保存。今回の監査で、歴史的な実行結果は「原典の報告」として読み、再実行済みとは扱わない。

| ID | 原典 | 今回の主な用途 |
|---|---|---|
| PE01 | dual-signed-layers | 奇数 \(e\) の \(1,3\bmod8\) と signed quotient |
| PE02 | divisor-chain-cap | 全 \(e\) の法 3 root-product parity、条件付き chain cap |
| PE03 | logarithmic-divisor-packing | 初期の全 \(E\) divisor packing |
| PE04 | paired-adic-growth / SOURCE_ROOTS | individual root の child-product growth、Xiao 依存 |
| PE05 | root-charge-budget | five roots の direct-child / charge 予算 |
| PE06 | leaf-budget-root-mass | mixed leaf count、root count、aggregate mass |
| PE07 | shared-frontier-ray-gap | 一様 reciprocal tail、二 frontier、反復 attribution |
| PE08 | leaf-packet-attribution | 有限 low-leaf alphabet と fixed-\(X\) 還元 |
| PE09 | weighted-order-mass | 全 primitive root indices の weighted summability |
| PE10 | unsigned-packet-cover | pure first-parent と層 charge |
| PE11 | signed-charge-cores | five-free half の full order core |
| PE12 | low-transfer-cone | host 内 cone、旧 exponential local-layer bound |
| PE13 | charged-order-quadratic | \(ab\le B^2\)、whole-source charged core |
| PE14 | prime-power-budget | pure \(3\)-free gap、初期 multiplicity bound |
| PE15 | leaf-order-cap | root-only normalization と条件付き leaf order |
| PE16 | ROOT_SOURCE_AUDIT | finite source sieve の境界、上方 supplier の非一意数え上げ |
| PE17 | half-mass-divisor-cut | arbitrary cut と小 tail 仮定の境界 |
| PE18 | two-source-cap | root removal identity、既存直下積の収支 |
| PE19 | auxiliary-prime-local-charge | 最終 \(2+\varepsilon\) divisor exponent、polylog low-layer count |
| PE20 | refined-binary-divisor-parity | 中間の \(3+\varepsilon\)/低 dyadic \(2+\varepsilon\) |

**本監査からの新しい global finiteness claim はない。** 原 H2 の解決、all-\(X\) bound、large odd exponent prime の絶対上界、過去全研究の再証明を主張しない。


[PE01]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/dual-signed-layers-20261203/README.md
[PE02]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Research/2026-12-02/divisor-chain-cap/README.md
[PE03]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/logarithmic-divisor-packing-20261205/PROOF.md
[PE04]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/paired-adic-growth-20261204/SOURCE_ROOTS.md
[PE05]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/root-charge-budget-20261203/README.md
[PE06]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/leaf-budget-root-mass-20261204/PROOF.md
[PE07]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/shared-frontier-ray-gap-20261205/PROOF.md
[PE08]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/leaf-packet-attribution-20261205/PROOF.md
[PE09]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/weighted-order-mass-20261205/PROOF.md
[PE10]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/unsigned-packet-cover-20261204/PROOF.md
[PE11]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/signed-charge-cores-20261204/PROOF.md
[PE12]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/low-transfer-cone-20261205/PROOF.md
[PE13]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/charged-order-quadratic-20261205/PROOF.md
[PE14]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Research/2026-12-02/prime-power-budget/README.md
[PE15]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/leaf-order-cap-20261203/README.md
[PE16]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Research/2026-11-30/root-source/ROOT_SOURCE_AUDIT_20261130.md
[PE17]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/half-mass-divisor-cut-20261205/PROOF.md
[PE18]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/two-source-cap-20261203/README.md
[PE19]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/auxiliary-prime-local-charge-20261205/PROOF.md
[PE20]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/refined-binary-divisor-parity-20261205/PROOF.md

## 8. 追加監査：有限段階の prime-extension conflict alphabet と weighted packing

この節は、上記原典監査後に root から提示された候補の比較・数学確認。shared-frontier 原典 [PE07] §4 は既に、任意 cutoff \(B\) に対して二つの bounded actual frontier subtrees が反復するという、単なる fixed low-prime hit より強い漸近結論を持つ。「初めて異なる指数の閉包の共有を強制した」と位置付けない。

### 8.1 明示的な有限段階版

合法な baseline binary source \(a_0=bu_0\) の完全 closure を \(C_0\)、固定した \(X\le K\) と五進森林を \(D_5\) とする。候補はこの baseline を含む actual \(E\) の prime extensions \(a=a_0\ell\)。\(T=5^X/2^Y\)、\(F_0=F(C_0)\) と置く。

baseline ordinary root product \(R_0>1\) なら
\(F_0=2^{H_0}5^{W_0}/R_0\) の ordinary denominator は消えないので \(F_0\ne T\)。empty baseline なら \(F_0=1<T\)。extensions が実在すれば \(F_0<T\)。新しい complete forest \(S_\ell=D_2(a)\setminus C_0\) は
\[
F(S_\ell)=\frac{R}{1+2^{-a}},\qquad R:=T/F_0>1
\]
を満たす。

uniform tail により、明示の十分大きい \(a,M\) に対して、新しい閉包は必ず
\[
H=\{q\le M:q\text{ ordinary prime}\}\setminus(C_0\cup D_5)
\]
を hit する。新根の下限 \(p\ge2b\ell+1\) から、\(\ell>M/(2b)\) なら witness は内部頂点である。

同じ \(q\in H\) を含む二つの異なる prime extensions は、新根集合の ordinary coprimality と前回 odd-source-obstructions の closure-disjointness criterion により、joint source \(a_0\ell_1\ell_2\) で ordinary supply を満たせない。各候補を含む最小の \(q\in H\) で色分けすれば、有限個の pairwise incompatible classes で覆われる。

**注意。** \(q\) は小さいラベルの closure overlap witness。直接の二重供給が必ず \(q\) 自身に起きるとは限らない。最大の共有祖先で初めて二つの incoming supplier が分かれる場合がある。「直接の衝突ラベルが必ず \(\le M\)」とは記載しない。

今回の対象台帳・20原典では、この finite-color formulation の明示は見つからなかった。内容は既存 uniform tail・fixed low witness・packet flag criterion の **有効有限段階かつ coprime-extension 特殊化**であり、初の shared-subtree theorem ではない。

### 8.2 abundance-weighted packing の確認

\(R=A/B>1\) を既約の正有理数で書き、
\[
2^a(A-B)\ge2B,\qquad
U_K(M)\le\eta:=\frac{A-B}{4A}
\]
を満たす \(a,M\) を取る。最初の条件から
\(F(S_\ell)\ge2A/(A+B)\)。
また \(\log F(S_\ell\setminus[1,M])\le U_K(M)\) と
\(e^{-\eta}\ge1-\eta\) より
\[
F(S_\ell\cap[1,M])
 \ge\frac{2A}{A+B}(1-\eta)
 =S:=\frac{3A+B}{2(A+B)}>1. \tag{8.1}
\]
互いに joint ordinary-legal な \(n\) 候補の low-new sets は pairwise disjoint なので
\[
S^n\le F(H),\qquad
n\le N:=\left\lfloor\frac{\log F(H)}{\log S}\right\rfloor. \tag{8.2}
\]
計算上は有理数比較 \(S^n\le F(H)\) で最大整数 \(N\) を定義でき、浮動小数の対数は不要。\(N=0\) なら閾値以降の候補は存在しない。

過去の low-transfer cone は一つの actual host の \(F<2\) を使う。ここでは「各 pair の joint source が ordinary-legal」という条件だけから low sets の非重複を得て、有限の \(F(H)\) に charge する。この仮定の弱さと明示的な有限段階 packing constant が差分候補。shared-frontier と普通素数の一意供給そのものは既出である。[PE07][PE12][PE19]

候補 \(n\) 個の conflict graph（joint ordinary-illegal なら edge）は \(\alpha(G)\le N\)。\(N\ge1\) のとき標準的な elementary graph argument から
\[
|E(G)|\ge\frac{n(n-N)}{2N}
\]
が従う。一様 random order で各頂点を隣接頂点すべてより先なら選ぶと independent set が得られ、
\[
N\ge\sum_v\frac1{d_v+1}
 \ge\frac{n^2}{2|E(G)|+n}.
\]
これは packing bound の標準的な graph consequence であり、新しい数論的 mechanism ではない。

### 8.3 解決していないこと

有限個の incompatible classes の一つが無限個の候補を持つ可能性は残る。pairwise incompatibility は各候補単独の不可能性ではない。(8.1)–(8.2)、finite coloring、edge density は、許容 \(\ell\) の絶対上界、候補総数の有限性、原 H2 の解決を与えない。


## 9. 追加監査：fixed-baseline low-leaf alphabet の \(O_{a_0}(\log^2K)\) 化

root の後続候補は §8 の low ordinary vertex を **本当の葉**に替えるもの。新 quotient の閉包は完全なので、低い普通頂点があれば、その下に同じ cutoff 以下の真の葉がある。葉 alphabet の packing は、abundance-weighted な (8.2) と別の、しばしば小さい個数上界になる。

最も近い原典は **[PE19] auxiliary-prime-local-charge §6**。同節は
\[
Q=\frac{2^{mq}+1}{2^m+1},\quad
f=\frac{1+2^{-mq}}{1+2^{-m}},\quad
T=fF=5^W2^{-z},\quad
U=T(1+2^{-m})=\frac{5^W(2^m+1)}{2^{z+m}}
 =F(1+2^{-mq})>1
\]
に三つの対数の Matveev 評価を適用し、\(m\le M=O(\log K)\) まで一様化して \(O(\log^4 K)\) の low-charge layer 数を得ている。三つ目の base の height まで \(O(\log K)\) にするため、原典の gap exponent は \(O(\log^2K)\) になる。

今回は \(m=a_0\) 固定なので、第三 base \(2^{a_0}+1\) の height が固定。原典の同じ計算を固定 \(m\) に特殊化すると
\[
U-1\ge(K+2)^{-C(a_0)}
\]
の形になる。gap 証明自体は \(m=bq^{i-1}\) という prime-power-layer 形を使っていない。任意の actual odd-prime quotient、特に \(Q=(2^{a_0\ell}+1)/(2^{a_0}+1)\) に適用できる。

正確には \(D=a_0(\ell-1)\)、\(H=\sum_{S_\ell}h_p\)、\(W=v_5(Q)+\sum_{S_\ell}w_p\le K\)、\(z=D-H\)。\(1/2<T<2\) から \(0\le z\le3K+1\)。\(U>1\) が非零性を保証し、base 間の multiplicative independence を追加仮定しない。\(2^{-a_0\ell}\le\frac12(K+2)^{-C(a_0)}\) なら
\[
F(S_\ell)-1
 =\frac{U-1-2^{-a_0\ell}}{1+2^{-a_0\ell}}
 \ge\frac14(K+2)^{-C(a_0)}.
\]
係数の具体的な安全定数・原論文の定理照合は root / recent agent が別途確認する対象。この監査では外部 Matveev を再取得・再証明していない。

既存の葉経路積と smooth-grid tail によって、ある
\[
m=O_{a_0}(\log(K+2))
\]
で、各 sufficiently large extension の新閉包に葉
\(\lambda=2^h5^w-1\le2^m\) が必要になる。candidate leaf 数は
\[
\pi(m)+\left\lfloor\frac{(m-1)^2}{4}\right\rfloor.
\]
pure leaves は相異なる prime exponent \(h\le m\)。mixed leaves は
\(h+2w\le m,\ h,w\ge1\) という格子点数で上から抑える。この格子点計数自体は [PE06] の low-root mixed leaf counting と同じ。

同じ baseline を持つ pairwise joint ordinary-legal な異なる prime extensions の新森林は disjoint なので、これらの低い葉もすべて相異なる。従ってそのような extension 集合の個数は
\[
O_{a_0}(\log(K+2)^2)
\]
で抑えられる。source exponent が最初の閾値未満の有限個を含めるなら、その数 \(O_{a_0}(\log(K+2))\) を加える。この局所 quotient 証明では \(X,e\) を同じ値に固定する必要はなく、各 actual host の \(X\le K\) で足りる。

**先行との差分。** Matveev gap、low-leaf witness、smooth leaf count は既出。固定 baseline で第三 base の height が固定される改善は、その局所計算の特殊化。異なる actual solutions の coprime extensions について、joint actual upper host を仮定せず **pairwise ordinary legality の packing number**を抑えることが今回の統合対象である。これを以前の single-host primitive divisor-count theorem と同一とはしないが、既存機構を初出として数えない。

**残る限界。** packing number は compatible な部分族の最大個数。全 extension 候補の個数や \(\ell\) の上界ではない。有限個の mutually incompatible classes 内に候補が無限に残る可能性は、なお排除されない。

## 10. Release review: quotient 単独の仮定への拡張と最終的な優先範囲

対象原稿は Reports/odd-quotient-packing-20261207/PROOF.md。全文を読み、特に §0、§9、§10 の新規性・先行適用域・残る義務を照合した。本節は §§8–9 の途中段階で置いていた actual-host 条件や \(F<2\) に依存する係数評価を、最終稿のより一般的な局所条件へ更新する。今回新たな原典探索や過去プログラムの再実行は行っていない。

### 10.1 最終稿の局所定理に必要な仮定

固定 \(a_0\ge1\)、整数 \(B\ge0\)、任意の奇数 \(t>1\) に対して
\[
Q_0=2^{a_0}+1,\qquad a=a_0t,\qquad
Q_t=(2^a+1)/Q_0
\]
と置く。必要なのは **\(Q_t\) 自体の ordinary admissibility と、その完全閉包を含む局所 five charge \(W(Q_t)\le B\)** である。\(Q_0\) や全 source \(2^a+1\) の ordinary admissibility、exact E completion、\(F(Q_t)<2\)、own-2 charge や depth の上界は不要。

完全閉包での約分により
\[
Q_tF(Q_t)=2^H5^W,\qquad
U_t=\frac{5^WQ_0}{2^{a-H}}
   =(1+2^{-a})F(Q_t)>1.
\]
ここで \(a-H\) は負でもよい。奇数 \(N_w=5^wQ_0>1\) を
\[
d_w=\lfloor\log_2N_w\rfloor,\qquad
R_w=N_w/2^{d_w}\in(1,2)
\]
と正規化すれば、\(N_w/2^v>1\) である任意の整数 \(v\) に対して \(v\le d_w\)、したがって \(N_w/2^v\ge R_w\)。従って
\[
\delta(a_0,B)=\min_{0\le w\le B}(R_w-1)>0,\qquad
U_t\ge1+\delta.
\]
この正規化が、従前の \(F<2\) から \(a-H\) を制御する経路を不要にする。Matveev を使う場合にも、適用対象は \(R_w-1\)、係数は \(w,-d_w,1\) であり、\(d_w\le a_0+3B\) が既に保証される。無制御の \(a-H\) を線形形式へ入れていない。

\(2^a\delta\ge4\) なら
\[
F(Q_t)\ge(1+\delta)/(1+\delta/4),\qquad
\log F(Q_t)>\delta/4.
\]
すべての葉が \(2^m\) より大きいと仮定すると、既存の leaf-path partition と「mixed leaves は高々 \(B\) 個」から
\[
\sum_{p\in C(Q_t)}1/p\le(2B+4)/2^m.
\]
よって \(2^m\delta\ge8(B+2)\) で矛盾する。log を使わない有理数の積評価による別証明も最終稿にあり、この部分に外部解析定理は要らない。

### 10.2 低い葉の数と、一般の coprime odd multipliers

最終稿は §9 の安全だが粗い格子点数を一段改善している。混合葉 \(\lambda\le2^m\) は奇数だから \(\lambda+1\le2^m\)。従って \(5^w>2^{2w}\) と合わせて
\(h+2w\le m-1\) となり、
\[
|\mathcal L|\le\pi(m)+\left\lfloor(m-2)^2/4\right\rfloor
\le\left\lfloor m^2/4\right\rfloor .
\]
これは妥当な sharpened count であり、葉の構造や計数法そのものの新規性を主張しない。

Theorem 2 の packing は **完全な頂点集合が互いに素**である quotient の族に対するもの。\(t\) が素数、または二つずつ互いに素であることさえ、この定理には不要。根だけの disjointness では足りない。

衝突を joint source へ移す §6 の段階では、奇数 \(t,u>1\) の \(\gcd(t,u)=1\) を用いる。plus-source gcd identity と LTE により
\[
\gcd(Q_t,Q_u)=1,\qquad Q_tQ_u\mid2^{a_0tu}+1.
\]
よって quotient の完全閉包が共通の葉を持てば、先行 factor-compatibility lemma [PC01] により joint source は ordinary-inadmissible。個々の full source の admissibility はこの含意に必要ない。共通の葉が直接 oversupply されるとは限らない点も、最終稿の \(11,43\) の例で正しく区別されている。

### 10.3 actual E / H2 への適用域と、固定基点依存

actual E では source の分解から
\[
W(Q_t)=X(a)-X(a_0).
\]
従って各解が \(X(a)\le K\) を満たせば、共通の局所上界
\(B=K-X(a_0)\ge0\) を使える。**異なる解で \(X\) や \(e\) が同一である必要はない。** H2 が偶数 \(e\) を含むこととも整合する。そもそも局所定理には \(e\) は現れない。

Matveev-dependent な
\(O_{a_0}(\log^2(B+2))\) は **指定した固定基点 \(a_0\)** に依存する有効上界である。\(a_0\) が動く場合の一様上界、全体を通じた charge 上界、単独の \(t\) や \(a\) の上界は与えない。さらに上界は disjoint な森林の族、または二つずつの joint source が合法な族の大きさである。同じ低い葉を繰り返す、互いに incompatible な quotient が無限に残る可能性を排除しない。この区別は H2 の未解決部分として維持すべきである。

### 10.4 優先性・引用・release 文言の確認

- 最も近い原典は [PE19] §6。exact quotient cancellation、第三の底を使う Matveev gap、low leaf と packing の機構は既出。固定基点での height の固定、正規化による \(F<2\) の除去、任意の ordinary-admissible quotient への局所化、異なる quotient 間の disjointness packing が今回の統合・仮定弱化である。
- [PE07] §4 は divergent actual-source families の安定 core 等の設定で、任意の指定 cutoff より上の反復する incomparable な部分木対を既に強制する。今回を「最初の共有部分木の強制」と呼ばない。今回の有限閾値と単独 quotient の局所条件はその actual-source sequence の仮定とは異なる。
- 最終稿 §9 の root-layer identity は [PE18]、根数評価は [PE06] の既存結果。両者の直接合成という記述は適切であり、必要な子孫資源の下界を depth や source exponent の上界へ読み替えていない。
- 最終稿 §0 の “strengthening of hypotheses” は数学的には逆向きなので、“extension to weaker local hypotheses” 等への修正を root に提案した。§7 は \(a_0\) 自体が奇数とは限らないので、“For \(a_0\mid a\) with \(a/a_0\) odd” が正確。
- 公開前の追跡確認では、§0 は “extension to weaker local hypotheses”、§7 は “For any divisor a0 of a with odd quotient a/a0” に修正済み。§10 には基点が動く場合やその dyadic part が増加する場合の一様上界を与えないことも追加されており、提案した範囲修正が反映されている。
- 最終稿の [I2]–[I6] の blob はこの20件の immutable manifest と一致。[I1] と [I7] は以前の継続からの参照であり、下記 [PC01]–[PC02] と manifest の continuity_references に別記する。今回全文読解20件という数には加えない。両者の現在のローカル原本は、記載された immutable Git blob と一致することを確認した。
- 外部 [E1] の著者・題名・巻頁・DOI、および使用する rational Matveev formulation のメタデータは、同じ原稿付属の MATVEEV_REVIEW.md と整合する。元の出版者本文をこの監査担当が新たに取得したとは主張しない。[E2] はその原定理の出典として区別されている。
- §10 の「20原典」「過去プログラムや広範な文献をすべて再実行・再読してはいない」「世界的優先性を主張しない」という範囲表示は、この監査記録と整合する。

[PC01]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/odd-source-obstructions-20261206/PROOF.md
[PC02]: https://github.com/miracleyacchi-lab/open-math-research/blob/178147928dcc4eb0ab9999d9b9336a894a540a14/Erdos1052/Reports/source-path-dyadic-valuation-20261206/PROOF.md

**Continuity reference identities.** [PC01] は report commit
4305d0be105a62f86bfe75927a2c5b76ca719b21、blob
05652bd6255b9e64e40c5ba6edcf2eaa71577cbd。[PC02] は blob
5f0052ff451f32a9e32817d57bd1fe6ed2579aac。これらは既往ターンの原典読解を引き継ぐものであり、今回の20原典一覧とは別区分である。
