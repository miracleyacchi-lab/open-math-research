# Erdős 1052　奇数指数の底と第1層への戻り

2027-01-02 JST。**部分結果。原問題の有限性・無限性はいずれも未証明。** このフォルダの検証は Python による有限の不等式確認を含む。独立査読や Lean による形式検証は受けていない。

## 結論

$N$ のユニタリ約数は $d\mid N,\ \gcd(d,N/d)=1$ を満たす正整数。原問題は

$$\sigma^*(N)=\prod_{p^e\parallel N}(p^e+1)=2N$$

を満たす正整数が有限個かを問う。奇数解はない。実際、奇素数冪が2個以上なら左辺は4の倍数になり、1個以下でも等号は成り立たない。$N=2^a\prod_{p\in I}p^{e_p}$、$I$ は奇素因数の集合、$Z=2^a+1$ とする。本稿の記号

$$ D=D(N)=\sum_{\substack{p\in I\\ e_p\ {\rm even}}}\frac1{p-1} $$

は偶数の指数で現れる奇素数だけを数える。指数1の底は「一度」、指数2以上は「反復」と表す。$v_p(N)$ は $p$ の指数であり、不在なら0。$K(N)=\Omega(N)-2\omega(N)+3$ で、$\Omega$ は重複込み、$\omega$ は相異なる素因数の個数である。

**定理1**　$a\ge8,\ v_3(N)\le1,\ D\le1/256$ なら

$$3\parallel N,\qquad 5\mid N,\qquad 7\mid N,\qquad 2\mid a.$$

奇数指数が3以上の底の個数、指数の大きさ、最大素因数、供給鎖の長さに仮定はない。[証明と有限確認](proof.md) では $p+1\mid p^{e_p}+1$ を使い、反復底の積から生じる項を次数別に一度ずつ数える。$a\le7$ では上の仮定を外しても $6,60,90,87360$ に尽きる。

**定理2**　$3\parallel N,\ 5\parallel N,\ D\le1/256$ ならある絶対定数 $\eta>0,\ A_0<\infty$ について

$$ \sum_{p\in I,\ p>X}\frac1p\le64D+A_0X^{-\eta}. $$

従って相異なる解の列で $D\to0$ なら、指数を底ごとに安定させた部分列の有限正指数の部分が必ず無限積で厳密に2を与える。[証明](tail.md) は指数増大中の底と動く底の寄与を区別する。無限積から有限の解に戻れるとは限らない。

**定理3**　$a\ge8,\ 3\parallel N,\ 5\parallel N,\ 5\mid Z,\ D\le2^{-18}$ とする。4096以下の奇素数の配置は次の3通りに限られる。数値1は指数1、反復は奇数指数3以上。表にない4096以下の奇素数は現れない。

| 3, 5, 7, 13, 103, 487, 823, 991, 1951 | 31, 61 | 127 | 3967 |
|---|---|---|---|
| 1 | 反復 | なし | 1 |
| 1 | 反復 | 反復 | 1 |
| 1 | 反復 | 反復 | 反復 |

[12通りまでの証明](tail.md) と [同じ範囲でさらに9通りを除く証明](sharpen.md) を順に用いる。3通りはいずれも必要条件を通過しただけである。

特に $a\ge8,\ 3\parallel N,\ 5\parallel N,\ D=0$ の場合、$Z$ は法3で2であり、5以外の法3で2の底は3の供給超過を招く。従って自動的に $5\mid Z$ で、表を適用できる。さらに

* $a=2m$ で、$m$ の全素因数は法8で1か3であり41以上。従って $a\ge82$。
* $v_{31}(N)$ の全素因数は37以上、$v_{61}(N)$ の全素因数は17以上。特にこの枝では $K(N)\ge79$。
* $A_q=\sum_{p\in I,\ p>4096}v_q(p^{e_p}+1)$ なら $A_{61}\ge15$、$A_{31}+v_{31}(e_{3967})\ge34$。同一の親による両底への供給にも [同時整除条件](sharpen.md) がある。

**定理4**　$a=2m$、$m$ 奇数とする。$D$ の仮定を外す。$G_1=\prod_{q\mid Z}q^{e_q-v_q(Z)}$（積は素数上）は第1層への戻りの積である。
$B(N)=v_3(N)-v_3(5^{e_5}+1)+\omega(G_1/5^{v_5(G_1)})$ とすると、非負整数 $B$ を固定したとき $B(N)\le B$ の解を持ち得るそのような指数 $a\le x$ の個数は

$$ \ll_B x(1+\log\log x)^B/\sqrt{\log x}. $$

[証明](even-index.md) では $4^r+1$ の二因子を使い、$m$ の各素因数 $r\equiv5,7\pmod8$ から別々の供給を強制する。$B$ が対数の対数の規模で増大する場合の評価も含む。

## 原問題との距離

$a$ の絶対上界は有限性と同値。固定した $a$ では奇数成分が高々 $a+1$ 個で、積比の不足から最小の未決定成分を順次有限範囲に制限できるためである。$K$ の有界性との関係は [過去の整理](../overlap-20270101/alternatives.md) を参照。今回得た $K$ の評価は特定の枝での下界である。

* 有限性側では、定理3の3通りのいずれかに大きな親を加えて全付値を満たせるかが未決定。さらに $v_3(N)\ge2$、$D>1/256$、5の反復、$5\nmid Z$ などの枝が残る。定理4の密度評価は極めて疎な無限列を排除しない。
* 無限性側では、定理2が許す極限等式を満たしても、次数ごとに有限の全付値と終端条件を満たす列の存在は従わない。[復元条件](../returns-20270101/README.md) を満たす $a$ が非有界な族は得ていない。
* [以前の $H(V)$ の目標](../chain-stop-20270101/route.md) に必要な独立の上界も未証明。今回の $R$ は局所的な素数集合で、[以前の二乗和](../chain-stop-20270101/root-lower-chains-20270102.md) とは別である。proof.md の $E$ は局所的な重みの上界であり、even-index.md の戻り積とは別である。

## 再現

Python 3.9 以降の標準ライブラリのみ。Python 3.12.16 で確認した。assert を有効にしてこのディレクトリで実行する。

~~~sh
python3 verify.py > check-1.txt && diff -u counts.txt check-1.txt
python3 continuation.py > check-2.txt && diff -u continuation.txt check-2.txt
python3 sharpen.py > check-3.txt && diff -u sharpen.txt check-3.txt
~~~

[基本検証](verify.py)・[出力](counts.txt)、[後続の検証](continuation.py)・[出力](continuation.txt)、[重みの改良](sharpen.py)・[出力](sharpen.txt)。探索上限までの解の不存在を一般化していない。列挙しない範囲は上の不等式で扱う。

## 参照

* [Erdős Problem 1052](https://www.erdosproblems.com/1052)、[Formal Conjectures の原問題](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean)、[MathWorld, Unitary Perfect Number](https://mathworld.wolfram.com/UnitaryPerfectNumber.html)。
* [S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part, Fibonacci Quarterly 27 (1989), 317–322](https://www.fq.math.ca/Scanned/27-4/graham.pdf)。平方自由の場合の整除条件が出発点。
* [Shutong Zhang, Root counts, descent and repeated odd prime powers in unitary perfect numbers](https://aixiv.online/abs/2701.00302)。公開抄録の範囲で参照。論文中の根の定義を第1層の素数と同一視していない。本稿の証明にはこのプレプリントの定理を使用していない。
* 同リポジトリの [固定個数側の先行評価](../forest-20270101/README.md)、[安定積の整理](../rank-tail-20270101/README.md)、[奇数指数側の個数評価](../chains-density-20270101/README.md)。
