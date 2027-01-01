# Erdős #1052　偶数成分が供給しない素数と指数の奇数部分

2027-01-01 JST。[定式化](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean) と [有界欠損の先行研究](https://gist.github.com/lania980/9a48976afd8a1b3933863102d2422960)。本稿は部分結果であり、K の絶対上界と無限解族のいずれも未達。独立査読・Lean 検証は未実施。

$n=2^b\prod_{p\in P}p^{e_p}$、$b=2^v u$、u は奇数。$P_0=\{p\in P:p\nmid2^b+1\}$、$f=|P_0|$。$\Omega$ は重複込みの素因数数。前稿の [二変数有界なら有限](../changes-20270101/effective.md) の外を調べる。

## 結果

1. [分類](classification.md)。$f\le2$ かつ $b\le2\,000\,000\,000$ なら 6, 60, 90, 87360 のみ。従ってこの範囲では $K\le3$。$4\mid b$ で $f=1$ は b の上限なしに不可能。既知の第 5 解は $b=18$、奇数底 11 個のうち $2^{18}+1=5\cdot13\cdot37\cdot109$ の外に 7 個を持つので分類の対象外。
2. [一様な篩](sieve.md)。$v\to\infty$ なら u を制限せず $f\ge(1-o(1))\log_2 v$。f が有界な無限解列なら v 有界、部分列上で u にいくらでも大きい固定奇数約数が残る。$\Omega(u)$ 有界で f が増える場合も、禁止類の逆数和が有界なら、固定した無限個の奇数成分が偶数行から供給されずに残る必要がある。
3. [局所化](local.md)。両変数が発散しても、積の寄与が特定範囲に残るなら小さい底の特定の剰余類で多項式個数が必要。
4. [無限性側の近似構成](near.md)。b を任意に指定し、f を任意に遅く発散させ、偶数行の素因数を全て含め、最大素因数以外の内部付値を全て合わせて比を 2 に近づけられる。最大素因数の不足と外部素因数が残るため実際の解は生じない。

## 再現

同じリポジトリの隣接フォルダ extensions-20270101 と general-cut-20270101 を保つ。Python 3 と SymPy、GCC の 128 ビット整数を使う。assert は有効のままにする。

```sh
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all small.cpp -o checked
./checked >checked.log
cmp checked.log small.log
python check.py >replay.log
cmp replay.log check.log
```

[small.cpp](small.cpp) と [small.log](small.log)、[check.py](check.py) と [check.log](check.log)。指数 1 の例外底は他の一行から供給を受けられる。最初の試行ではこの一行を落としていたので、保存版でその分を加え、成分 3 が偶数行から供給されない場合を別扱いにして再計算した。修正後の出力と未定義動作検査を有効にした再実行の出力が一致した。

前回の追加実行では [奇数成分追加の結果](../extensions-20270101/results.txt) の指数差 4 の上端を 9 から 11、指数差 6 の上端を 6 から 8 に伸ばしても候補は増えなかった。この確認を今回の証明には使用していない。
