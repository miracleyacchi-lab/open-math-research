# 任意の奇ハブ：円分群の正剰余を途中で止める方法と、低移送・少頂点の同時排除

2026-12-14 JST ｜ M/C/O。**元問題の解決、あるいは担当 H2 の絶対上界ではない。**

すべての対数は添字がなければ底2。$\lambda=159/100$、$\kappa=\log\lambda=0.6690267\ldots$ とする。

## 1. 結果

任意のユニタリ完全数 $n$ で、ハブは2と指数2以上の奇素数すべて、残りの素因数は通常素数とする。奇ハブ $\beta$ を一つ固定し、$N=v_\beta(n)=bu$（$b$ は2冪、$u$ は奇数）、$T=\tau(u),\ r=\max(1,\omega(u))$ と書く。親をたどって $\beta$ に着く通常素数全体を $P_\beta$、その個数を $R$ とする。

- $Z=N-\sum_{p\in P_\beta}v_\beta(p+1)$ は、他のハブの森およびそのハブ本体から $\beta$ に供給された総指数。
- $S$ は逆に $\beta^N+1$ および $P_\beta$ の $p+1$ が供給した **$\beta$ 以外のハブへの因子の積** の対数。2以外の重複素因数への移送も含む。

円分群を後述のように $G$ 個に分け、各有効スケールを $m_g$、$L=\sum_g\log m_g$ とする。どの軸についても

$$
 Z\ge T,\qquad
 L\le \kappa R+G\log(31Z/G)
 <\kappa R+G\log\!\left(\frac{31 S}{G\log\beta}\right). \tag{1}
$$

[従来のペア法](../astra-ultra-integrated-20261214/PAIRED_CYCLOTOMIC_TRANSFER.md) の $L\le S+G\log(3S/G)$ に対し、線形項を **$\kappa R$** とし対数項に $Z$ を使う。小さい場合には両者の小さい方を使う。$\beta$ や他ハブの数・指数を固定せず、$8\mid N$ でもよい。

$V=\log N/(3r)$（$u$ 平方自由なら $\log N/(2r)$ に改善可能、$u=1$ なら $\log N$）とする。ある軸で $L\ge TV$ なので、

$$
\boxed{\quad V\le\kappa R/T+\log(31 Z/T).\quad} \tag{2}
$$

二つの異なる帰結がある。

1. **移送量だけの無条件下界。** $N\to\infty$ で一様に $S\ge(1/\kappa-o(1))TV$。したがって $S\le c TV$（固定 $0<c<1/\kappa$）を満たす奇ハブの **指数 $N$ の集合は有限**。ここには $R$ の追加仮定はない。
2. **少頂点の代価。** $0<\varepsilon<1$ とし、$R\le(1-\varepsilon)TV/\kappa$ なら
$$
 Z/T\ge 2^{\varepsilon V}/31,\qquad
 S/T>(\log\beta)\,2^{\varepsilon V}/31 .
$$
特に任意の定数 $A>0,D\ge0$ に対し、その少頂点条件と $Z/T\le A(1+V)^D$ を **同時に** 満たす $N$ の集合は有限である。右の仮定を $S/T\le A(1+V)^D$ に替えても成立する。少頂点だけからは有限性を主張しない。

これらは指数集合の有限性であり、$n$ の集合の有限性ではない。

## 2. 群の構成

$\prod_{p\mid n}(p^{v_p(n)}+1)=2n$。奇数解は左辺の2進付値と素数冪の場合から排除される。通常素数は左辺でただ一度だけ供給され、通常素数同士の辺は親から子に向かって真に減少する。よって通常素数から親をたどれば一意なハブに到達する。ハブで必ず止めるのでハブ間の閉路は許される。

$\beta^N+1=\prod_{d\mid u}\Phi_{2d}(\beta^b)$。各因子を一群としてもよい。軸 $q^k\parallel u$ を選ぶ場合、各 $d_0\mid u/q^k$ について $d_0,qd_0$ を合わせ、$q^j d_0\ (2\le j\le k)$ は単独とする。$\Phi_{2d_0}(x)\Phi_{2qd_0}(x)=\Phi_{2d_0}(x^q)$ なので、どの群も

$$
 Q=\Phi_{2d'}(\beta^{b'}),\quad D=b'\varphi(d'),\quad
 m=b'd'/\mathrm{rad}(d'),\quad f=Q/\beta^D
$$

と書ける（$\mathrm{rad}(1)=1$）。$D\ge m$。選んだ一つの分割の中では、群の普通素因数から降りる全子孫は互いに素な集合になる。各群の通常素数の個数を $\ell$、積 $\prod (1+1/p)$ を $F$、この群の $\beta$ への帰還指数を $W$、他ハブへの全因子の積を $M$ とする。すると
$$
 QF=M\beta^W,\quad z=D-W,\quad M/\beta^z=fF,\quad
 \sum_g z_g=Z,\quad \sum_g\ell_g=R,\quad \sum_g\log M_g=S.\tag{3}
$$
$1\le F<2$ は全体の積公式による。$M\ge2^\ell$、かつ $\ell=0$ なら $M=Q>1$。従って常に $M\ge2$、また $R\le S$。群を全部掛ければ
$1<2^S/\beta^Z=(1+\beta^{-N})\prod_{p\in P_\beta}(1+1/p)<2$。
従って $S>Z\log\beta$。

## 3. 群ごとの正の初期指数

$x=\beta^{-m}\le1/3$ とおく。メビウス反転により
$$
 f=\prod_{v\mid\mathrm{rad}(d')}(1+x^v)^{\mu(\mathrm{rad}(d')/v)}.
$$
指数 $v$ は奇数であり、正の冪の因子のみを残せば
$$
 f\le(1+x)\exp\!\left(\frac{x^3}{1-x^2}\right)
 \le \frac43\cdot\frac{24}{23}=\frac{32}{23}.
$$
$z<0$ なら $M/\beta^z\ge6$ だが $fF<64/23$。$z=0$ なら $M<64/23$ より $M=2$、$\ell\le1$、$F\le4/3$。ところが $fF\le128/69<2$。従って **各群で $z\ge1$**。単独分割で足すと $Z\ge T$。特に $\log(31Z/G)$ に負の寄与はない。

## 4. 正剰余が保証される場所までで止める

目標は群ごとの

$$
 \boxed{m\le31 z\lambda^\ell.}\tag{4}
$$

$m=1$ は自明。以下 $m\ge2$。すると $x\le1/9$ で、
$|\ln f|\le x/(1-x)\le1/8$ より $7/8\le f\le8/7$、$|f-1|\le9x/7$。ここで $\ln$ だけは自然対数で、$e^t-1\le t/(1-t)$ を用いた。

通常素数を小さい順に $p_0,\ldots,p_{\ell-1}$ とし、$p_i+1=\beta^{h_i}M_i$（$\beta\nmid M_i$）。$z_0=z,Q_0=M$ として
$$
 z_{i+1}=z_i+h_i,\qquad Q_{i+1}=Q_i p_i/M_i.
$$
$M_i$ の通常素因数はすでに処理した子で他の行に重複せず、外部因子も $M$ に含まれるため $M_i\mid Q_i$。従って $Q_i$ は $\beta$ と互いに素な正整数。$F_i=\prod_{j\ge i}(1+1/p_j)$ とすると
$$
 Q_i/\beta^{z_i}=f F_i,\qquad z_\ell=D,\qquad
 \delta_i=Q_i-\beta^{z_i},\quad
 \delta_{i+1}=\beta^{h_i}\delta_i-Q_i/M_i .
$$

$f$ は1未満でもよい。したがって $\delta_i>0$ を末尾にまで仮定してはならない。$z_i\ge m$ の最初の添字 $s$ で止める（$z_\ell=D\ge m$ より存在）。$i<s$ のみで
$$
 \delta_i=Q_i(1-1/F_i)+\beta^{z_i}(f-1),
 \quad |\beta^{z_i}(f-1)|\le 3/7,\qquad
 Q_i/\beta^{z_i}<16/7.
$$
$\delta_i$ は整数で $-3/7$ 以上、かつ $z_i\ge1$ と $\beta\nmid Q_i$ から非零。ゆえに $\delta_i\ge1$。$t_i=\log_\beta(p_i+1)$ とすると
$$
 \delta_i\le(16/7)\ell\,\beta^{z_i-t_i}+3/7
 \ \Longrightarrow\ 
 \delta_i\le4\ell\,\beta^{z_i-t_i}.\tag{5}
$$
ここで定数項を $3\delta_i/7$ で吸収した。$\delta_s$ の正負も値も用いない。

## 5. 12行証明書への接続

$c=\lceil\log_\beta(4\max(1,\ell))\rceil,\ C=2c+2,\ v_i=z_i+C,\ m_i=\log_\beta M_i$（局所変数 $m_i$ は群スケール $m$ と異なる）。$t_i=h_i+m_i$ は増加し、(5) は $\log_\beta\delta_i\le z_i-t_i+c$、従って $t_i\le v_i$ を与える。

[前回の任意ハブの行補題](../astra-ultra-integrated-20261214/ODD_HUB_GROWTH.md) の (I),(II) は以下のようにそのまま適用できる。

- $i<j<s,\ j-i\le3$ の区間について、$M'=\prod_{k=i}^{j-1}M_k$ とすれば $M'\delta_j-(-1)^{j-i}\delta_i$ は $\beta^{\min(z_i,h_i,\ldots,h_{j-1})}$ の倍数。両端が正であり、零なら $M_i\mid\delta_i$ だが $M_i\mid Q_i,\ \gcd(Q_i,\delta_i)=1,\ 2\mid M_i$ に反する。従って前回と同じ区間不等式 (I) が出る。
- $i+2<s$ についての二段剰余 $M_i\delta_i-\beta^{z_i-h_i}=\beta^{-h_i}(\delta_i+M_i\delta_{i+1})$ および次の剰余はともに正。前回 (II) が用いるのはこの恒等式、正値性、(5)、$v_i$ の更新だけである。末端が $Q=\beta^N+1$ であることは不要。

よって $u_0=v_0,\ u_i=v_i+m_{i-1}$ として、前回 (W) の全長帰納を $0,\ldots,s-1$ の行に適用できる。$s=0$ なら $m\le z$ で直ちに (4)。初期定数だけを記す。

$y=\beta^z\ge3$。$2^\ell\le M<16y/7$ より、$y=3$ では $\ell\le2$。$y\ge5$ なら $16y/7<3y\le2^y$ より $\ell<y$。いずれも $4\max(1,\ell)\le y^2$。従って $c\le2z,\ C\le6z$。
$K_i=2^{i\bmod2}3^{\lfloor i/2\rfloor}$ とすると、初期の存在する $0\le i<12$ で、前回の一行・二行初期化から
$$
 u_i+4C\le K_i(z+C)+4C\le(7K_i+24)z\le31\lambda^i z.
$$
最後の12不等式は付属検査で整数評価できる。前回 (W) を順に使えば
$$
 m+5C\le z_s+5C\le u_s+4C\le31\lambda^s z\le31\lambda^\ell z .
$$
これで (4) を得る。全長証明書の実体は [既存の有理数検証コード](../astra-ultra-integrated-20261214/erdos1052-h2-check.py)。二段剰余の推論に最後の $\delta_s$ を使っていない点が重要である。

## 6. 軸を選び、全ハブに同時適用する

(4) の対数を取り、対数の凹性で $\sum_g\log z_g\le G\log(Z/G)$。これが (1) である。$u>1$ なら $k\log q$ が最大の $q^k\parallel u$ を選ぶ。ペアの数え上げは
$$
 L/T\ \ge\ \frac{k}{k+1}\log b+
 \frac{1+k(k-1)/2}{k+1}\log q .
$$
他の素数からの非負の項を捨てた。第2係数は $k/3$ 以上（$(k-2)(k-3)\ge0$）。$k\log q\ge(\log u)/r$ であるから $L/T\ge V$。平方自由なら両係数は $1/2$。$u=1$ なら $L=\log N$。異なる軸の下界を加算せず、最も良い一つを用いる。

$G\le T\le Z$ なので、$x\log(31Z/x)$ の単調性から $G\log(31Z/G)\le T\log(31Z/T)$。従って (2) を得る。また、全奇ハブについて同時に

$$
 \sum_{\beta\ \mathrm{odd\ hub}}
 \left[L_\beta-G_\beta\log(31 Z_\beta/G_\beta)\right]_+
 \le\kappa\,(a+1-K-R_2) ,\tag{6}
$$

ただし $[x]_+=\max(0,x)$、$a=v_2(n)$、$K$ は奇ハブ数、$R_2$ は二進森の通常頂点数。実際、各奇ハブ本体および各通常頂点が2進付値に少なくとも1ずつ寄与するため $K+R_2+\sum R_\beta\le a+1$。

最後に $Z\le S$ および $R\le S$ を (2) に入れ、$w=S/T$ と書くと $V\le\kappa w+\log(31w)$。$w<V/\kappa$ なら $w\ge(V-\log(31V/\kappa))/\kappa$ であり、そうでなくても $w\ge V/\kappa$。$N\to\infty$ で $V\to\infty$ は、$r$ が有界な場合は明らかで、$r\to\infty$ なら $N\ge(r+1)!$ から従う。これで移送量の主係数と有限性が示された。少頂点の場合は (2) にそのまま代入すれば $2^{\varepsilon V}\le31 Z/T$。多項式上界と同時には $V$ は発散できず、従って $N$ も有界である。

**単一5型の読み替え。** $N=e,\ Z=X,\ S=Y+1$ で $X\log5<Y+1<X\log5+1$。従って一様に $X\ge(1/\kappa-o(1))TV/\log5$。例として $u$ が相異なる3素数の積なら $TV=(4/3)\log e$、よって $X\ge(4/(3\kappa)-o(1))\log_5 e$。偶奇を問わず、$8\mid e$ でも同じである。$X$ の上界や固定 $e$ での $a$ の上界は得ていない。係数改善は既報のペア化移送の漸近式との比較で、他の全評価に対する優越性・先取権を主張するものではない。

## 7. 検証・対象の区別

[前回統合点 fe988e85](https://github.com/miracleyacchi-lab/open-math-research/tree/fe988e85f5e755ea36e0d668e242700bc3f5fa75/Erdos1052) で Erdos1052 全3,910ファイルを Git blob SHA-1 と照合（欠落・不一致なし）。前の d35436ee から22ファイル増、1ファイル更新。全1,260 Markdown を語句横断照合し、[追加原稿](https://github.com/miracleyacchi-lab/open-math-research/compare/d35436ee5217116833757808f9bc419c94bd3b33...fe988e85f5e755ea36e0d668e242700bc3f5fa75) と既存の [全格子移送](../joint-lattice-entropy-20261214/PROOF.md)、[有理数ギャップ](../weighted-packet-gap-20261214/PROOF.md) を重点確認。全履歴・他ブランチの全論証を再証明したのではない。

既存の12行証明書は SHA-256 d96dc0fe2560ab6e44d6568ea2b1c0aed31200848bf9158079476fc903f5205f。実行は1,119節点、901終端、重み9,524件、誤差比最大 $27/7$。本稿の追加検査は初期係数・有理数評価・既知例の整合を照合する。追加検査の結果は初期12件・円分因子1,020件・ペア680件・既知5解。有限実験から漸近結論を推測していない。[原問題](https://lefttosolve.com/p/Erdos1052.erdos_1052)・[担当 H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2) とも完全証明ではない。Lean カーネル検証・公式提出は行っていない。

