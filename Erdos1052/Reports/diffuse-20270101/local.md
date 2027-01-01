# 全成分数を入力にしない局所的な有限性条件

[尺度別評価](scales.md) の記号を用いる。$2^a\parallel n$、$a$ は十分大きいとする。$L=L(a)\ge1$ は任意にゆっくり無限大に向かう関数で、$L\le\log\log a$ とする。例は $\max(1,\log\log\log a)$。$R=(\log a)^L$ とおき
$$
 B=\sum_{\substack{3\le r\le R\\c(r)>\exp(\exp(\sqrt{\log r}))}}\frac1r .
$$
r は奇素数。さらに $T_i=\exp(\exp(\exp(2^i)))$、$i=1,2,\ldots$ とし、$j(t)=\min\{i\ge1:t\le T_i\}$。次はごく小さい成分だけの重み付き和である。
$$
 W=\sum_{t\le L}\frac1{j(t)} .
$$

**定理。** $B+W$ が有界な族では a と K は有界。したがって無限個の相異なる解があれば、どのような遅い L を採用してもその解列に沿い $B+W\to\infty$。これは全解での $B+W$ の上界を与えない。[先行する局所条件](../absolute-k-20261230/new/local.md) は始点に限定できる強みがあり、ここでは全成分に対し小さい重みと可変切断を用いる。

### 証明

絶対定数 C で、十分大きい $T\le L$ に対し
$$
 D(T)\le C e^B\left(\frac1{\log\log T}+\frac1L\right). \tag{1}
$$
実際 $T/2\le X\le a^2$ の二進区間で [尺度別評価](scales.md) の z を
$$
 z=\min(R,\exp((\log\log X)^2/4))
$$
に変更する。大きな X では $z<X^{1/128}$ かつ $r\le z$ なら $\exp(\exp(\sqrt{\log r}))\le\exp(\sqrt{\log X})<\sqrt X$。従って $c(r)>\sqrt X$ の素数を B のみで補正できる。それ以外への送付行を除き、同じ篩で各区間の対数寄与は
$$
 \ll e^B\left(\frac{1}{\log X(\log\log X)^2}
 +\frac1{\log X\log R}\right)+X^{-1/4}.
$$
和の第1項は積分比較で $O(e^B/\log\log T)$、第2項は $O(e^B\log\log a/\log R)=O(e^B/L)$。残った $a^2$ 超の成分は各奇成分が少なくとも一度 2 を送るため $(a+2)/a^2$ 以下。真の冪と偶数成分の尾は前稿と同じ。(1) を得る。

$B\le M$ とする。$T_i\le L$ で $s_i$ を $T_i$ 以下の成分数とする。$2^a>L$。残差評価を s=0 でも使えるよう弱めると
$$
 3^{-2^{s_i}}\le D(T_i)\le 2Ce^M\exp(-2^i).
$$
従って $2^{s_i}\log3\ge2^i-M-\log(2C)$、M に依存する $i_0$ から先は $s_i\ge i-1$。$h=\max\{i:T_i\le L\}$ とし、該当 i がない場合は 0。部分和を取ると
$$
 W\ge\sum_{i=i_0}^{h-1}\frac{s_i}{i(i+1)}
 \ge\sum_{i=i_0}^{h-1}\frac{i-1}{i(i+1)} .
$$
右辺は h とともに発散する。$B+W\le M$ なら h は有界で L も有界。L の発散から a が有界。$k=\omega(n)\le a+2$ と [積の上界](../endpoint/product.md) で K も有界。□

### 解釈

例えば全ての個別寄与が消える列、すなわち最小成分が無限大に向かう列では、$L=\min(\log\log a,\sqrt{\min t})$ と取れる。W は零だから B は無限大に向かう。この場合 (1) を $T=L$ で使うと、より直接に
$$
 B\ge\log\log\log L-O(1).
$$
逆に固定する底で指数が有限となる場合でも B が有界なら、小成分の累積個数に上記の下限が必要である。B と W の発散は相互排他的ではない。