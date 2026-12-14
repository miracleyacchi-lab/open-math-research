# Erdős #1052 — 任意の奇ハブの自己供給指数と外部供給量の一様評価

2026-12-14 ｜ M（導出）＋ C（有理数による12行証明書）。元問題・H2 の完成を意味しない。

## 1. 定理

$n$ をユニタリ完全数とし、$N_p=v_p(n)$ と書く。ハブ集合 $B$ は $2$ と、$n$ を平方で割る奇素数の全てを含み、$n$ の素因数のみで構成する。さらに、指数1の奇素因数を任意に追加してよい。以下では $|B|\ge2$ とする（奇ハブ $\beta$ を指定すれば自動的に成立）。$P$ は残りの素因数集合。供給元の定義は下記。

$\beta\in B$ の森を $S_\beta$、$N=N_\beta$、$r=|S_\beta|$ とし、

$$
Z=N-\sum_{p\in S_\beta}v_\beta(p+1),\qquad
c=\left\lceil\log_\beta(4\max(1,r))\right\rceil,\qquad C=2c+2,\qquad
\lambda=159/100
$$

と置く。すると

$$
N+5C\ \le\ 3\lambda^r(Z+5C).\tag{A}
$$

特に **任意の奇ハブ** $\beta$ に対して

$$
\boxed{\, Z\ge1,\quad 0\le r<Z\log_2\beta,\quad
N <93\, Z\,\beta^{(\log_2(159/100))Z}\, .}\tag{B}
$$

定数は $\beta$、重複素数の個数、他の指数、根数・葉数・深さに依存しない。$\beta$ が動く場合、$Z$ が有界でも (B) だけでは $N$ が有界とは限らない。$\beta=2$ に対して (A) は成り立つが、(B) の $r$ の評価を主張しない。

## 2. 分解と外部供給量

ユニタリ完全数は偶数である。実際、奇数で異なる奇素因数が2個以上なら $\prod_{p\mid n}(p^{N_p}+1)=2n$ の2進付値が合わず、奇素数冪と1も直接除かれる。$2$ の冪のみでも解はない。

普通素数 $p\in P$ は右辺で指数1。ゆえに $p\mid q^{N_q}+1$ となる $q$ は一意で、付値も1である。これを $p$ の供給元（親）と呼ぶ。親が普通素数なら $p\mid q+1$ より $p<q$。有限なので親を繰り返すと一意なハブに到達する。そのハブが $\beta$ となる普通素数を $S_\beta$ とする。従って普通素数は重複のない森に分かれる。ハブに達したら必ず停止するので、ハブ同士の供給に閉路や複数の親があっても問題はない。

$\gamma\in B$ への総供給を

$$
H_{\beta\gamma}=v_\gamma(\beta^N+1)+\sum_{p\in S_\beta}v_\gamma(p+1),
\qquad Q_0=\prod_{\gamma\in B\setminus\{\beta\}}\gamma^{H_{\beta\gamma}}
$$

とする。ここで $H_{\beta\beta}=N-Z$ であり、$\beta$ が奇数なら $Z=\sum_{\eta\ne\beta}H_{\eta\beta}$、$\beta=2$ なら $Z=\sum_{\eta\ne2}H_{\eta2}-1$。後者は奇ハブの存在により非負。列和が $N_\gamma+[\gamma=2]$ であることを用いた。

普通素数を約分すると

$$
 (\beta^N+1)\prod_{p\in S_\beta}\frac{p+1}{p}
 =Q_0\beta^{N-Z},\qquad
 1< \frac{Q_0}{\beta^Z}
 =(1+\beta^{-N})\prod_{p\in S_\beta}(1+1/p)<2.\tag{C}
$$

最後の厳密不等式は、全ハブの積がちょうど2で、他に少なくとも1個のハブがあり、その因子が1より大きいため。特に $Z=0$ は $1<Q_0<2$ となり不可能である。奇ハブなら $\beta^N+1$ と全 $p+1$ が偶数。従って $2^{r+1}\le 2^{H_{\beta2}}\le Q_0<2\beta^Z$、これで $r<Z\log_2\beta$ を得る。

## 3. 任意の基数に対する行不等式

以下で用いる12行の係数証明書は同梱の **erdos1052-h2-check.py**。その入力が任意のハブの森でも成り立つことを示す。

$S_\beta=\{p_0<\cdots<p_{r-1}\}$、$p_i+1=M_i\beta^{h_i}$、$\beta\nmid M_i$ とする。$z_0=Z$、$z_{i+1}=z_i+h_i$、$Q_{i+1}=Q_i p_i/M_i$。各 $M_i\mid Q_i$ である。実際、普通素因数は必ず既処理の小さい子で他の行では使われず、$\beta$ 以外のハブの必要な全冪は最初の $Q_0$ に計上済みである。よって $Q_i$ は $\beta$ と互いに素な正整数で、

$$
F_i=\prod_{j\ge i}(1+1/p_j),\quad
1<Q_i/\beta^{z_i}=(1+\beta^{-N})F_i<2,\quad
\delta_i=Q_i-\beta^{z_i}\in\mathbb Z_{>0},\quad
\delta_{i+1}=\beta^{h_i}\delta_i-Q_i/M_i.
$$

$z_r=N$。$z_i=N$ への最初の到達添字を $s$ とし、証明には $i<s$ の行だけを用いる。$F_i$ は末尾のゼロ行も含める。$m_i=\log_\beta M_i$、$t_i=h_i+m_i$、$v_i=z_i+C$。$t_i$ は増加。特に $\beta=3$ や二進最終行を別扱いせず、厳密な書き直し

$$
 \delta_i=Q_i(1-1/F_i)+\beta^{z_i-N}
 \le 2r\,\beta^{z_i-t_i}+1/\beta
$$

を使う。ここで $1-1/F_i\le\sum_{j\ge i}(p_j+1)^{-1}$。$1/\beta\le\delta_i/2$ を吸収すると

$$
 \log_\beta\delta_i\le z_i-t_i+c,\quad t_i\le z_i+c\le v_i. \tag{D}
$$

**区間。** $i<j<s,\ j-i\le3$、$h_*=\min_{i\le k<j}h_k$、$M=\prod_{i\le k<j}M_k$ とする。$M Q_j=Q_i\prod_{i\le k<j}p_k$ から

$$
 M\delta_j-(-1)^{j-i}\delta_i\equiv0\pmod{\beta^{\min(z_i,h_*)}}.
$$

非零なら絶対値の両側評価より
$\min(z_i,h_*)\le\max(z_i-t_i,\sum_{k=i}^{j-1}m_k+z_j-t_j)+c+1$。
$h_*\le z_i+c$ より

$$
 h_*\le \max\left(v_i-t_i,\sum_{k=i}^{j-1}m_k+v_j-t_j\right).\tag{I}
$$

零の場合は長さ2で $M\mid\delta_i$。$\gcd(Q_i,\delta_i)=1$、$M_i\mid Q_i$ より $M_i=1$。奇ハブでは $p_i+1$ が偶数なので不可能。二進側で $M_{i+1}>1$ ならその素因数は $Q_i p_i$ と $\delta_i$ を割るから $p_i$ である。よって $\delta_i\ge 2^{h_*}-1$ から (D) により (I)。$M_{i+1}=1$ なら $p_i,p_{i+1}$ は相異なるメルセンヌ素数で、指数を $h<k$ とする。$\delta_i=\delta_{i+2}$ から
$Q_i(p_i p_{i+1}-1)=2^{z_i}(2^{h+k}-1)$。両辺の2進付値より $z_i=h$。$h=2$ なら $v_i-t_i=C\ge2$。それ以外は $h,k$ が奇素数なので $k\ge h+2$、$x=2^{-h}\le1/8,\ y=2^{-k}\le x/4$。上式から $\delta_i=(x+y-xy)/(x(1-x-y))$。分子は $x$ より大きく $5x/4$ 以下、分母は $x$ 未満かつ $27x/32$ 以上なので $1<\delta_i<2$ は矛盾。

**二段の正剰余。** $i+2<s$ とし、
$R_i=M_i\delta_i-\beta^{z_i-h_i}=\beta^{-h_i}(\delta_i+M_i\delta_{i+1})>0$。
すると

$$
M_{i+1}\delta_i+M_iR_{i+1}
 = M_{i+1}\beta^{h_i}R_i-M_i\beta^{z_i+h_i-h_{i+1}}.
$$

右辺の付値は少なくとも $\min(h_i,z_i,z_i+h_i-h_{i+1})$。左辺は正で分母が $\beta$ の冪なので、対数もその最小値以上である。(D) と $R_{i+1}$ の正の式から
$\log_\beta R_{i+1}\le z_i+h_i+m_{i+1}-\min(2t_{i+1},t_{i+2})+c+1$。
従って左辺の対数は高々
$z_i+m_{i+1}+\max(-t_i,t_i-2t_{i+1},t_i-t_{i+2})+c+2$。
$h_i\le v_i$、$c+2\le C$ なので

$$
\min(h_i,v_i+h_i-h_{i+1})
\le v_i+m_{i+1}+\max(-t_i,t_i-2t_{i+1},t_i-t_{i+2})+C.\tag{II}
$$

## 4. 証明書からの全長帰納

$u_0=v_0$、$u_i=v_i+m_{i-1}$（$i\ge1$）。連続する12行を局所的に $0,\ldots,11$ と付番し直す。局所的な先頭 $u_0$ は $v_0$ とする。次の含意が有限な係数証明書の内容である：

$$
\bigl(\forall\,0\le i\le11,\ u_i\le D\lambda^{i-11}-4C\bigr)
\Longrightarrow u_{12}\le D\lambda-4C,\quad D\ge0.\tag{W}
$$

非負の変数は $(v_0,h_0,\ldots,h_{11},m_0,\ldots,m_{11})$。行条件は $t_i\le v_i$、$t_i$ 非減少、窓内の (I) と (II)。各 $\min L\le\max R$ は $\ell\in L,\rho\in R$ の一対に対する $\ell\le\rho$ の選言である。全分岐において制約の行 $A_k$、目標 $u_{12}$ の行 $g$ に対し、正の分母 $d$ と非負整数重み $w_k$ が
$\sum w_kA_k\ge d g$（各成分）、$\sum w_k b_k\le d\lambda$、$H>d$、$J\le4(H-d)$ を満たすことを有理数で確認する。ここで $b_k$ は過去の上限行に限り $\lambda^{i-11}$、他は0。$H$ は上限行の重み和、$J$ は選言から追加した行の重み和である。従って
$d u_{12}\le Dd\lambda-4CH+CJ\le d(D\lambda-4C)$。証明書は上記の実数不等式のためのもので、$n$ を有限範囲で試したのではない。

初期条件は $u_{i+1}\le2v_i$ と $u_{i+2}=v_i+h_i+t_{i+1}\le3v_i$。後者は (I) の長さ1の場合に、$h_i\le v_i-t_i$ なら $2h_i\le v_i$ と $t_{i+1}\le v_i+h_i$、そうでなければ $t_{i+1}\le m_i+v_i$ と $t_i\le v_i$ から従う。初めの12項では $u_i\le 2^{i\bmod2}3^{\lfloor i/2\rfloor}v_0\le3\lambda^i v_0$。$A=3(v_0+4C)$ と置くと $u_i+4C\le A\lambda^i$。窓開始位置 $j$ で $D=A\lambda^{j+11}$ を (W) に代入する。窓の先頭値 $v_j$ は大域的 $u_j$ 以下なので帰納を続けられる。$s=0$ の場合も含め、

$$
 N+5C=v_s+4C\le u_s+4C\le3\lambda^s(Z+5C)
       \le3\lambda^r(Z+5C)
$$

により (A) が従う。奇ハブで $r\ge1$ なら $4r\le 4^r<\beta^{2Z}$（$r\le4^{r-1}$）。$r=0$ でも $4<\beta^{2Z}$。ゆえに $c\le2Z$、$C\le4Z+2\le6Z$。従って
$N\le3\lambda^r(Z+5C)\le93Z\lambda^r<93Z\beta^{(\log_2\lambda)Z}$。これが (B) である。

**系（外部寄与の下界）。** $b=\log_2(159/100)$ と置くと、奇ハブで
$Z\ge\log_\beta(N/93)/(b+1)$。実際 $Z\le\beta^Z$。より鋭く、$N\ge 3$ で $Z\le\log_\beta N/b$ なら
$Z>(\log_\beta N-\log_\beta(93\log_\beta N/b))/b$、そうでなければ $Z>\log_\beta N/b$ が直接成立する。これは必要条件であり、外部寄与に絶対上界を課すものではない。

## 5. 検証記録と先行結果の区分

- 参照固定点：[d35436ee の Erdos1052](https://github.com/miracleyacchi-lab/open-math-research/tree/d35436ee5217116833757808f9bc419c94bd3b33/Erdos1052)。Git の再帰ツリーは打ち切りなし。[共同研究台帳](https://github.com/miracleyacchi-lab/open-math-research/blob/d35436ee5217116833757808f9bc419c94bd3b33/Erdos1052/LEDGER.md) 全文を取得。サブツリー全3,888ファイルをスナップショットの各 Git blob SHA-1 と突合し、不一致・欠落なし。Reports 直下のフォルダ529個、Reports 内2,333ファイル。大小文字の異なる reports も含め、全1,247件の Markdown をキーワード横断照合し、該当する既往成果を重点確認した。全証明を一つずつ独立再証明・全履歴・他ブランチまで網羅したという意味ではない。
- [全長 Fibonacci](https://github.com/miracleyacchi-lab/open-math-research/blob/d35436ee5217116833757808f9bc419c94bd3b33/Erdos1052/Reports/all-length-fibonacci-20261209/PROOF.md) は基礎となる区間法。[ハブ間供給](https://github.com/miracleyacchi-lab/open-math-research/blob/d35436ee5217116833757808f9bc419c94bd3b33/Erdos1052/Reports/cross-hub-slack-20261211/PROOF.md) が既存の分解。[葉経路の圧縮](https://github.com/miracleyacchi-lab/open-math-research/blob/d35436ee5217116833757808f9bc419c94bd3b33/Erdos1052/Reports/leaf-path-contraction-20261214/PROOF.md) の約1.59964は二経路用。[0.643856… の別評価](https://github.com/miracleyacchi-lab/open-math-research/blob/d35436ee5217116833757808f9bc419c94bd3b33/Erdos1052/Reports/global-surplus-pressure-20261214/PROOF.md) は指数層の生存個数の評価で、ここでのハブの指数 $N$ とは対象が異なる。[既出 159/100](https://github.com/miracleyacchi-lab/open-math-research/blob/d35436ee5217116833757808f9bc419c94bd3b33/Erdos1052/Research/2026-12-03/Recovered/pure_half_gap/README.md) も積の数値上限であり、成長率ではない。先取権は主張しない。
- 今回は同日の単一5型原稿の二段の正剰余・12行係数証明書を再使用。追加点は (C) の一般化、全基数共通の誤差吸収 (D)、および (B) の明示定数。Python 3 の標準ライブラリで同梱の証明書を実行すると 1,119 節点、901 終端、重み9,524、誤差比最大 $27/7$、SHA-256 は d96dc0fe2560ab6e44d6568ea2b1c0aed31200848bf9158079476fc903f5205f。
- 同日の別の葉数分類原稿は [既存の一経路の議論](https://github.com/miracleyacchi-lab/open-math-research/blob/d35436ee5217116833757808f9bc419c94bd3b33/Erdos1052/Reports/two-complex-rays-20261214/PROOF.md) と区別する。葉数 $L\le2$、重複奇素数の種類数 $R\le2$ の四解分類は、各節点で次の素数冪の上限を残差から導出しており、先に $n$ の探索上限を課すものではない。297節点の四解と、$R\ge3$ の必要条件を与える3,176節点の有理数検査を再現。後者の55接頭集合は55解ではない。
- [Left to Solve の原問題](https://lefttosolve.com/p/Erdos1052.erdos_1052) は全解集合の有限性。[担当 H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2) は唯一の重複奇素数が5、$e\ge41,\ 8\nmid e$ 等の明記された除外条件の下で $a=v_2(n)$ の一様上界を要求する。$e$ は奇数だけではない。今回の評価で $X=Z_5$ も $r_2$ も有界とは結論できない。原問題・担当 H2 とも閉じていない。Lean・公式採点結果ではない。
- 一次資料：[Subbarao–Warren (1966)](https://doi.org/10.4153/CMB-1966-018-4)、[Maciejewski, bounded-box (2026)](https://arxiv.org/abs/2605.20475v2)、[同、小さい二進指数の分類](https://certxiv.org/abs/certxiv%3A2611.00005)、[Hargrave, snapshot 5 の定理一覧](https://zenodo.org/records/24713536/files/STATEMENT.md?download=1)。有限範囲の分類や反復指数の特定の場合と、(B) の一様不等式は異なる。これらの外部の計算結果は本証明には仮定していない。

