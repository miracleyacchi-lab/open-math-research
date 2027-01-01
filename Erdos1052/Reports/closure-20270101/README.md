# Erdős 1052　上端での不足を位数で強化する

[原問題](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean) はユニタリ完全数の有限性。[有界欠損の先行結果](https://gist.github.com/lania980/9a48976afd8a1b3933863102d2422960) を参照。以下は部分結果である。

- [供給回数と禁止類の篩](heavy.md)
- [外部素因数を排除する構成と上半分の必要条件](closure.md)、[再現コード](check.py)

## 偶数行で上半分を埋められる割合は 0 に向かう

[位数の議論](../changes-20270101/orders.md) を上半分の**個数**に適用すると closure.md の定数を改善できる。$Q=P^+(n)$、$Z=2^b+1$、$b=2^v u$（u 奇数）、$b\le Q$ とする。真の解および上記の両構成で十分大きい Q に対し成立。

$(Q+1)/2<p\le Q$ で $p\mid Z$ なら $\operatorname{ord}_p2=2d$、$d=2^v l,\ l\mid u$。固定 d での個数は
$$
 \le\min\left(\frac{(d+1)\log 2}{\log(Q/2)},\frac Q{2d}\right)
 \ll\sqrt{Q/\log Q}.
$$
実際 $p\mid 2^d+1$ かつ $p\equiv1\bmod 2d$。従って総数は $O(\tau(u)\sqrt{Q/\log Q})=Q^{1/2+o(1)}$ 以下。最後は任意の $\eta>0$ に対し $\tau(u)\ll_\eta u^\eta$ による。これは $p^\eta\ge2$ なら $a+1\le p^{a\eta}$、残り有限個の p では $(a+1)p^{-a\eta}$ が有界なことから従う。

同じことを重複込みで使うには注意を要する。ここでは各上半分の底に必要な**最初の一回**だけを数える。$I$ を上半分にある底の集合とし、奇数成分 $t>Q$ の行に対し
$$
 a(t)=\left\lfloor\frac{\log((t+1)/2)}{\log((Q+1)/2)}\right\rfloor .
$$
真の解なら
$$
 |I|\le O(\tau(u)\sqrt{Q/\log Q})+\sum_{t>Q,\ t\ {\rm odd\ component}}a(t).
$$
各行は高々 $a(t)$ 個の異なる上半分の素数を含むからである。特に上半分のほぼ全素数が底なら奇数巨大成分の対数供給容量は $(1/2-o(1))Q$ 以上必要である。第1構成では $(1/2-o(1))Q/\log Q$ 個以上が供給不足。第2構成でも例外行が一つで $a(r^2)=O(1)$ なので同じ結論になる。

## 上端の個数が少ない場合

篩の結論は下端の多数の受給先を要請するが、その指数が極めて大きいほど上式の右辺も大きくなり得る。必要な大きさの供給が実際に指定された素因数に分解すること、あるいは必ず外部へ漏れることのどちらも導けていない。従って $K=\Omega(n)-2\omega(n)+3$ の絶対上界も、解上での非有界性も未証明。