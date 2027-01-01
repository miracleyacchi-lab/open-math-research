# 最大素因数を正確に充足し、不足を任意に小さい相対尺度へ移す

[前稿の可変倍率鎖を含む安定積](../variable-chain-20270101/README.md) の有限段階を用いる。以下は真の解ではない。

**定理。** 任意の正数列 $\epsilon_j\to0$ に対し、$n_j$ の最大素因数を r として、$j<s<r^{\epsilon_j}$ なる素数 s を一つだけ例外とし、
$$
 v_p(\sigma^*(n_j))=v_p(2n_j)\qquad(p\mid n_j,\ p\ne s)
$$
を満たす整数列がある。$v_r(\sigma^*(n_j))=v_r(n_j)=1$、$s\nmid\sigma^*(n_j)$。$K(n_j)\to\infty$、積比は 2 未満から 2 に収束、尾は一様に消え、各固定素数で付値は最終的に一致する。最大の底は充足するが最大の素数冪には不足が残る。

## 1　補助素数の選択

固定した既約剰余類 $r\equiv a\bmod M$（$4\mid M,\ a\equiv1\bmod4$）と固定 $\epsilon>0$ を考える。任意に大きい素数 r をこの類に取り、素数 $s<r^\epsilon$ で
$$
 (s/r)=-1,\quad s^{r-1}\not\equiv1\bmod r^2,\quad s\nmid r+1
$$
を選べる。括弧は Legendre 記号。s も任意の固定下限を超えられる。

実際、整数 $k\ge3$ を $1/k<\min(\epsilon,1/2)$ で取り、
$1/k<\delta<\min(\epsilon,2/k,1/2)$ を固定。$X<r\le2X$、$Y=X^\delta$、$Y/2<s\le Y$ の素数の個数を N とする。整数 n 上で
$$
 \sum_{X<n\le2X}\left|\sum_s(n/s)\right|^2
 \ll XN+N^2Y\log Y .
$$
対角項は自明。異なる二素数の記号の積は法 $ss'$ の原始指標なので [Pólya–Vinogradov 不等式](https://archimede.pages.math.cnrs.fr/tme-emt-wiki/_downloads/7c45357d156132d1bf94ff51ee6d5c75/tme-emt-wiki.pdf#page=71) による。絶対値が $N/2$ 以上の例外は $O(X/N+Y\log Y)=o(X/\log X)$。固定法の算術級数の素数定理から、例外でない指定類の素数 r がある。平方剰余の相互法則で少なくとも $N/4$ 個が非剰余。

このうち $s^{r-1}\equiv1\bmod r^2$ なる素数が H 個あれば、相異なる k 個の積は $Y^k<X^2<r^2$ で全て異なる。全て同じ方程式の解で、解数は $r-1$（法 r の各非零剰余は微分が非零でただ一つ持ち上がる）。従って $\binom Hk\le r-1$、$H=O_k(X^{1/k})=o(N)$。$r+1$ の素因数を除外しても十分残る。法 M と k は各 j で固定してから X を増やす。可変法での一様素数定理は要しない。

## 2　先に 2 への不足を調整する

前稿の集合 $T_j$ を使い、$U$ は j 以下の T 以外の全奇素数（今回は 3 も含む）。$P=T_j\cup U$。
$$
 m=2^b\prod_{p\in T_j}p\prod_{l\in U}l^{e_l},\quad D=\sigma^*(m).
$$
b と U の指数は P 内の全 $p-1$ の十分大きい公倍数。前稿通り $D/m<2$、P での不足は非負、U の指数は j 以上、$b>j^2+2|P|+10$ とし $h=b+1-v_2(D)>2$ とする。ここで $v_2(D)$ は b を増しても変わらない。

補助素数 t を $t\equiv2^{h-2}-1\bmod 2^{h-1}$、$t\equiv1\bmod p$（$p\in P$）で、$t>\max(D,m,j)$、$D(1+1/t)/m<2$ となるよう取る（CRT と Dirichlet）。$m'=mt,\ D'=D(t+1),\ P'=P\cup\{t\}$ とすると 2 への不足は 2、各奇素数 $l\in P'$ の不足 $c_l=v_l(m')-v_l(D')$ は非負、$c_t=1$。

## 3　最大素因数とその供給元を同時に選ぶ

$L\ge2$ を $L>v_2(l-1)$（全 $l\in P'$）となるように取る。次の既約剰余類に第1節を適用する。
$$
 r\equiv1\bmod 2^L,\qquad
 r\equiv\begin{cases}l^{c_l}-1\bmod l^{c_l+1}&c_l>0,\\
 1\bmod l&c_l=0 .
 \end{cases}
$$
$\epsilon=\min(\epsilon_j,1/2)$ とし、$s>\max(D',m',j)$ も課す。$W$ は全 $l-1$ の奇数部分の最小公倍数。$r>W$ とし
$$
 E=W(r-1)/2,\qquad n_j=m' r s^E .
$$
$E$ は全 $l-1$ の倍数なので $s^E+1\equiv2\bmod l$。E は偶数で 2 への寄与は 1、r 行も 1。r は各 $c_l$ を正確に補う。非剰余性で $s^{(r-1)/2}\equiv-1\bmod r$、第1節の条件で付値はちょうど 1、W は奇数で r と互いに素なので LTE で $v_r(s^E+1)=1$。$s\nmid D'(r+1)$、$r>D'$ なので主張の全付値が合う。

X をさらに大きくして $F(m')(1+1/r)(1+s^{-E})<2$ とする。$T_j$ の積比が下から 2 に収束し、追加分は前稿同様 $2^{-b}+j\, 3^{-j}+1/t+1/r+s^{-E}$ 以下の対数寄与。K の発散は b の選択から従う。全ての j 以下の素数は含めた。

## 4　なぜこのままでは完成しないか

$\sigma^*(n_j)/(2n_j)=R/s^E$、$R=D'(r+1)(s^E+1)/(2m'r)$ は整数で $\gcd(R,n_j)=1$。$R/s^E\to1$ なので R は巨大で外部素因数が残る。しかもこの構成では $s^E>\sigma^*(m'r)$ を課せる。実際 E は r に比例し、$D'$ は先に固定した。従って不足は既存行だけでは埋まらない。例外の底の相対的な小ささを、付値の誤差の小ささと混同できない。