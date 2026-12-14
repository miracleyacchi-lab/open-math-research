# Erdős #1052・H2｜二段先の正の剰余による一様な成長率の改善

2026-12-14 ｜ 紙上の補題＋有理数証明書。**H2 の絶対上界および元問題の完全証明ではない。**

## 1. 結論

[Left to Solve の対象 H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2) は、5 だけが平方で割り切る奇素数、$e=v_5(n)\ge41$、$8\nmid e$、その他の合同除外の下で $a=v_2(n)$ を絶対定数で抑える命題である。**奇数 $e$ だけが対象ではない。** 本稿は、より広い次の等式だけを仮定する。$a,e\ge1$、$P$ は 2,5 を除く相異なる素数の有限集合とし、

$$
 (2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p. \tag{E}
$$

$p\in P$ は左辺でただ一度供給される。$q\mid p+1$ で $q\in P$ なら $q<p$ なので、供給元を逆にたどると $2^a+1$ または $5^e+1$ に一意に達する。両者から出る普通素数の森を $D_2,D_5$ とし、

$$
 X=v_5(2^a+1)+\sum_{p\in D_2}v_5(p+1),\qquad
 Y=\sum_{p\in D_5}v_2(p+1)
$$

とおく。$F(S)=\prod_{p\in S}(1+1/p)$。森ごとに約分すれば

$$
 5^X/2^Y=(1+2^{-a})F(D_2),\qquad
 2^{Y+1}/5^X=(1+5^{-e})F(D_5).
$$

積は 2 で両者とも 1 より大きいので $Y=\lfloor X\log_2 5\rfloor$、$X\le e$、$Y\le a$。

**定理.** $(\beta,N,Z,S)=(2,a,Y,D_2)$ または $(5,e,X,D_5)$ とする。$r=|S|$、$c=\lceil\log_\beta(4\max(1,r))\rceil$、$C=2c+2$、$\lambda=159/100$ とおけば

$$
 \boxed{N+5C\ \le\ 3\lambda^r(Z+5C).} \tag{1}
$$

葉数・根数・分岐数・深さ・指数の偶奇に上限は一切置かない。とくに $|D_5|\le Y$ より

$$
 e=O\!\left(X\,5^{(\log_2 1.59)X}\right),\qquad
 \log_2 1.59=0.6690267655\ldots .
$$

[既存の全長 Fibonacci 評価](https://github.com/miracleyacchi-lab/open-math-research/blob/d192408562f1a1e28944f076eeb7b98f85945979/Erdos1052/Reports/all-length-fibonacci-20261209/PROOF.md) の指数 $\log_2((1+\sqrt5)/2)=0.6942419136\ldots$ より小さい。小さい $r$ の数値上界は既存評価との小さい方を取る。新しい点は通常の区間合同に **もう一段先の正の剰余** を組み合わせ、Fibonacci 率を実現する抽象配置を排除することにある。

## 2. 整数の接頭辞と行評価

$S$ を小さい順に $p_0,\ldots,p_{r-1}$ とする。$p_i+1=M_i\beta^{h_i}$、$\beta\nmid M_i$、$z_i=Z+\sum_{j<i}h_j$、
$Q_0=5^X$（二進側）または $2^{Y+1}$（五進側）、$Q_{i+1}=Q_i p_i/M_i$ とおく。$M_i$ の普通素因数はすべて処理済みの子であり、別の行に重複供給されない。それ以外は $Q_0$ にある他方の素数の未使用分なので、$M_i\mid Q_i$。よって各 $Q_i$ は $\beta$ と互いに素な正整数である。

$$
 Q_i/\beta^{z_i}=(1+\beta^{-N})F(\{p_j:j\ge i\}),\quad
 \delta_i=Q_i-\beta^{z_i}>0,\quad
 \delta_{i+1}=\beta^{h_i}\delta_i-Q_i/M_i. \tag{2}
$$

$z_r=N$、$\delta_r=1$。$z_i=N$ に初めて達したら、それ以降の行は捨てる。残る行数を $s\le r$ とする。

$m_i=\log_\beta M_i$、$t_i=h_i+m_i=\log_\beta(p_i+1)$、$v_i=z_i+C$。$t_i$ は増加し、$v_{i+1}=v_i+h_i$。残りの積について $1-1/F\le\sum_{j\ge i}1/(p_j+1)$、$F<2$ なので

$$
 \delta_i\le 2r\beta^{z_i-t_i}+2\beta^{z_i-N}.
$$

第2項は $\beta=5$ または $N-z_i\ge2$ なら $1/2$ 以下で、$\delta_i\ge1$ から吸収できる。$\beta=2,N-z_i=1$ では最後の行、$h_i=1$、$\delta_{i+1}=1$ なので $M_i\delta_i=(Q_i+M_i)/2\le Q_i<2^{z_i+1}$。従って残した全行で

$$
 \log_\beta\delta_i\le z_i-t_i+c,\qquad t_i\le v_i. \tag{3}
$$

## 3. 通常の区間合同（長さ 1, 2, 3 のみ）

$i<j<s$、$j-i\le3$、$h_*=\min_{i\le k<j}h_k$、$M=\prod_{i\le k<j}M_k$ とする。(2) の積より

$$
 M\delta_j-(-1)^{j-i}\delta_i\equiv0\pmod{\beta^{\min(z_i,h_*)}}.
$$

左辺が非零なら、その絶対値と (3)、$h_*\le z_i+c$ により

$$
 \min_{i\le k<j} h_k\le
 \max\left(v_i-t_i,\ \sum_{i\le k<j}m_k+v_j-t_j\right). \tag{4}
$$

左辺が零になり得るのは長さ 2 のみ。$\gcd(Q_i,\delta_i)=1$ と $M_i\mid Q_i$ より $M_i=1$、従って二進側に限る。$M_{i+1}>1$ なら、その任意の素因数は $Q_{i+1}=Q_i p_i$ と $\delta_i$ を割るため $p_i$ に等しく、$\delta_i\ge 2^{h_*}-1$ から (4) が従う。

$M_i=M_{i+1}=1$ なら両行は相異なる Mersenne 素数。$h=h_i<h_{i+1}=k$ とする。$\delta_{i+2}=\delta_i$ から $Q_i(p_i p_{i+1}-1)=2^{z_i}(2^{h+k}-1)$、従って $z_i=h$。$h=2$ は (4) に既に含まれる。$h\ge3$ では $h,k$ は奇素数なので $k\ge h+2$。$x=2^{-h}\le1/8,\ y=2^{-k}\le x/4$ とおくと

$$
 \delta_i=\frac{x+y-xy}{x(1-x-y)}.
$$

分子は $x$ より大きく $5x/4$ 以下、分母は $x$ 未満かつ $27x/32$ 以上。すると $1<\delta_i<2$ となり矛盾。これが区間合同で必要な零例外のすべてである。

## 4. 正の二段剰余

$i+2<s$ とする。$R_i=M_i\delta_i-\beta^{z_i-h_i}$ は分母が $\beta$ の冪の有理数で、(2) より

$$
 R_i=\beta^{-h_i}(\delta_i+M_i\delta_{i+1})>0.
$$

隣り合う二式から

$$
 \underbrace{M_{i+1}\delta_i+M_iR_{i+1}}_{>0}
  =M_{i+1}\beta^{h_i}R_i-M_i\beta^{z_i+h_i-h_{i+1}}. \tag{5}
$$

右辺の $\beta$ 進付値は $\min(h_i,z_i,z_i+h_i-h_{i+1})$ 以上。左辺は正で分母が $\beta$ の冪だから、その実数値は $\beta$ のこの冪以上である。零になる例外はない。一方、(3) より

$$
 \log_\beta R_{i+1}\le
 z_i+h_i+m_{i+1}-\min(2t_{i+1},t_{i+2})+c+1.
$$

よって (5) の対数の上界は
$z_i+m_{i+1}+\max(-t_i,t_i-2t_{i+1},t_i-t_{i+2})+c+2$。
両側から $z_i$ を引く。$h_i\le v_i$ より
$\min(h_i-v_i,h_i-h_{i+1})\le\min(h_i-z_i,0,h_i-h_{i+1})$、また $c+2\le C$。したがって

$$
 \boxed{\min(h_i,v_i+h_i-h_{i+1})\le
 v_i+m_{i+1}+\max(-t_i,t_i-2t_{i+1},t_i-t_{i+2})+C.} \tag{6}
$$

ここで加法誤差 $C$ を無視してはならない。次の係数証明書はこの誤差も含めて検証する。

## 5. 12 行の証明書と帰納法

$u_0=v_0,\ u_i=v_i+m_{i-1}$（$1\le i\le s$）とする。次の補題は添付の **erdos1052-h2-check.py** で有理数により検証した。

**12 行補題.** 行を局所的に $0,\ldots,11$ と振り直し、非負変数 $v_0,h_i,m_i$ に対し $t_i=h_i+m_i,\ v_{i+1}=v_i+h_i$ とする。$t_i\le v_i$、$t_i$ 非減少、(4)、(6) を窓内だけで仮定する。局所的な $u_0=v_0$ とし、任意の $B\ge0$ に対し
$$
 u_i\le B\lambda^{i-11}-4C\quad(0\le i\le11)
 \quad\Longrightarrow\quad u_{12}\le B\lambda-4C. \tag{7}
$$

**証明書の読み方.** 条件 $\min L\le\max R$ は、左から一つ、右から一つ選んで左が右以下となる選択肢の和集合である。(4) は $2(j-i)$ 択、(6) は 6 択。分岐するたびに選択肢のすべてを子に持たせる。終端では、それまでの条件だけで結論が従うので、未選択の条件は使わない。

変数ベクトルを $(v_0,h_0,\ldots,h_{11},m_0,\ldots,m_{11})$ とする。各条件の左辺から右辺の変数部分を引いた行を $A_k$、目標 $u_{12}$ の行を $g$ とする。過去の上限行だけ $b_k=\lambda^{i-11}$、それ以外は $b_k=0$。各終端で正整数 $d$ と非負整数重み $w_k$ を与える。過去の上限行の重み和を $H$、分岐行の重み和を $S'$ とすると、検証項目は

$$
 \sum_k w_k A_k\ge d\,g\ \text{（成分別）},\qquad
 \sum_k w_k b_k\le d\lambda,\qquad
 H>d,\qquad S'\le4(H-d).
$$

変数の非負性により $d\,u_{12}\le Bd\lambda-4CH+CS'\le d(B\lambda-4C)$。これは (4) の各分岐にも余分に $C$ の誤差を許す安全側の検証である。圧縮 JSON は分岐と整数重みだけを含み、式はスクリプトの冒頭で再構成している。線形計画ソルバーは証明書の探索時のみ使用し、検証には不要。有限個の候補数を調べる検査ではなく、**全ての非負実数変数** に対する線形不等式の証明である。

**帰納法.** 任意の連続する 2 行に対して $u_{i+2}=v_i+h_i+t_{i+1}\le3v_i$。実際、(4) の長さ 1 で $h_i\le v_i-t_i$ なら $2h_i\le v_i$ かつ $t_{i+1}\le v_i+h_i$。そうでなければ $h_i\le m_i+v_{i+1}-t_{i+1}$ から $t_{i+1}\le m_i+v_i$。また $u_{i+1}\le 2v_i$。よって $i<12$ では
$$
 u_i\le 2^{i\bmod2}3^{\lfloor i/2\rfloor}v_0\le3\lambda^i v_0.
$$

$A=3(v_0+4C)$ とおくと $u_i+4C\le A\lambda^i$ が初めの 12 項で成り立つ。窓の先頭を $j$ として $B=A\lambda^{j+11}$ を (7) に入れれば、次の 1 項でも成立する。窓先頭の局所値 $v_j$ は大域値 $u_j$ 以下なので、先頭の前の乗数を捨てても仮定は保たれる。従って $N+5C=v_s+4C\le u_s+4C\le3\lambda^s(Z+5C)$。$s\le r$ により (1) が証明された。

## 6. 再検証と限界

Python 3.10 以降の標準ライブラリで、同じフォルダの証明書を次のように実行できる。

    python3 -I erdos1052-h2-check.py

通常実行と最適化実行（-O）で一致した結果：

    PASS: lambda=159/100; window=12; nodes=1119 leaves=901 weights=9524 depth=12
    Max error coefficient S/(H-d) = 27/7

証明書ファイルの SHA-256：
`d96dc0fe2560ab6e44d6568ea2b1c0aed31200848bf9158079476fc903f5205f`

**未解決点。** $X$ の絶対上界は得ていない。さらに $e$ が固定でも $|D_2|$ の絶対上界がないため、(1) は $a$ の絶対上界を与えない。固定 $e$ で $a$ が発散するなら $|D_2|\ge\log_{1.59}a-O_e(\log\log(a+2))$ が必要となるが、これは発散の否定ではない。Lean カーネル検証・公式提出はしていない。原問題の背景は [Erdős Problems #1052](https://www.erdosproblems.com/1052) と [Maciejewski の有限範囲に関する結果](https://certxiv.org/abs/certxiv%3A2611.00005) を参照。先行研究全体に対する優先権の主張はしない。

