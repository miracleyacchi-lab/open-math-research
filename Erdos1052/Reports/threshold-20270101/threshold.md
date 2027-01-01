# 底の閾値を横切る供給の評価

2027-01-01 JST。数学的な部分結果。自然対数。$n=2^a\prod p_i^{e_i}$ はユニタリ完全数、$t_i=p_i^{e_i}$ は奇数成分。$K=\Omega(n)-2\omega(n)+3$。実数 $Y\ge3$ に対し
$$
 b=\#\{i:p_i>Y\},\quad
 U=(v_{p_j}(t_i+1))_{p_i\le Y,\ p_j>Y},\quad
 \rho=\operatorname{rank}_{\mathbb Q}U\le b.
$$
U の空の場合のランクは 0。**全行列のランクと最大素因数の値に依存しない**以下の評価が成立する。$s=\rho+1$ として
$$
 \log K\le (b+\rho+1)\log 2+
  512s^2 2^{s-1}\log(2Y)+\log(16(Y+b+2)). \tag{1}
$$
従って特に
$$
 \boxed{\log K\le 1024(b+1)^2 2^b\log(2Y)}. \tag{2}
$$
b への依存があり、絶対上界は主張していない。前稿の全ランク固定の評価と違い、小さな底の間の部分行列には制限がない。

## 1　小さい素因数を一行ごとにまとめる

$H_i=\log(t_i+1)>1$、$D_i=\prod_{q\le Y}q^{v_q(t_i+1)}$（q は素数）。$p_i\le Y$ なら
$$
 \log D_i\le Y^3(1+\log H_i).
$$
実際、2 の寄与は奇指数なら $\log(2^{v_2(p_i+1)})$、偶指数なら $\log 2$。奇素数 $q\ne p_i$ が $t_i+1$ を割るとき $d=\operatorname{ord}_q p_i$ は $2e_i$ を割る。LTE で
$$
 v_q(t_i+1)\log q\le\log(p_i^d-1)+\log(2e_i)
 \le Y\log Y+\log(2H_i).
$$
2 もこの最後の上界に入る。項数は Y 以下、$Y\log Y+\log 2\le Y^2$。$p_i$ 自身の付値は零。

## 2　射影後の極小従属集合

U の極小従属な m 行を取り、高さの順に $H_1\le\cdots\le H_m=H$ とする。$M=m!(2H)^m$。[前稿](../moving-rank-20270101/moving.md) の余因子の議論により、全て非零の整数 $|c_i|\le M$ があり
$$
 \prod_{i=1}^m (t_i+1)^{c_i}=\prod_{i=1}^m D_i^{c_i}.
$$
これは $Y$ 超の素因数が全て U の列に出現するため。零行一本でも成立。各 j で
$$
 \prod_{i\ge j}(t_i/(t_i+1))^{c_i}
 =\prod_{i\ge j}p_i^{e_i c_i}
  \prod_{i<j}(t_i+1)^{c_i}
  \prod_{i=1}^m D_i^{-c_i}.
$$
左辺が 1 なら各 $p_i$ の付値の絶対値を $\log p_i$ で重み付けして比較し、
$\sum_{i\ge j}|c_i|\log t_i\le\sum_{i\ge j}|c_i|\log((t_i+1)/2)$ となり不可能。左辺の対数の絶対値は $2mM e^{-H_j}$ 以下。

[Matveev の明示評価、Bravo–Luca 定理 4](https://cs.uwaterloo.ca/journals/JIS/VOL17/Bravo/luca37.pdf) を有理数体で右辺に使う。$C_d=1.4\cdot30^{d+3}d^{4.5}$。項数は高々 $2m$、係数の絶対値は $2mMH$ 以下。各 $D_i$ は別々の一項とする。$H_j>\log(4mM)$ なら左辺の 1 との差の絶対値は $4mM e^{-H_j}$ 以下。小さい場合も含め
$$
 H_j\le R\prod_{i<j}H_i,\qquad
 R=\log(4mM)+C_{2m}(1+\log(2mMH))
       (\log Y)^m[Y^3(1+\log H)]^m .
$$
特に $H\le R^{2^{m-1}}$。小さい素数を一つずつ対数形式に入れると項数が Y に依存する。この段階で一行ずつにまとめたことが重要である。

## 3　明示的な閾値

$x=\log H,\ u=2^{m-1},\ l=\log(2Y)$ とする。
$1+\log(4mMH)\le 10m^2(1+x)$ と $\log(20m^2C_{2m})\le 50m$ から
$$
 x\le u(60ml+(m+1)\log(1+x)).
$$
$A=60uml,\ B=u(m+1)$ とおく。接線評価 $\log(1+x)\le\log(2B)+x/(2B)$ より $x\le 2A+2B\log(2B)\le512m^2ul$。最後は $\log(2B)\le 3m$ を使った。

よって
$$
 T=(2Y)^{512s^2 2^{s-1}}
$$
を超える高さを持つ $p_i\le Y$ の行は高々 $\rho$ 本。実際それ以上あれば $m\le s$ の極小従属集合を含み、今の高さ上界に反する。さらに、それらの行は U 上で一次独立である。

## 4　残りの成分を戻す

$p_i\le Y,\ H_i\le T$ の全成分の積を V とする。$\log V\le YT$。残る成分は 2 の成分を含め $J=b+\rho+1$ 個以下。残り j 個で最小の値を t とすると
$$
 1/(2V)\le\log(2V/\sigma^*(V))\le j/t.
$$
左は $2V-\sigma^*(V)$ が正整数であること、右は残りの積から従う。$Vt\le2JV^2$ を反復し
$$
 \log n\le2^J(YT+\log(2J)).
$$
$K\le3+\log n/\log 2$、$J\le 2b+1$ から (1)。さらに $\log(16(Y+b+2))\le\log(32Y)+b$ などから (2) が従う。□
