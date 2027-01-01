# Erdős 1052　ランクと尾の寄与（2027-01-01 JST）

[原問題の定式化](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean) はユニタリ完全数の有限性。[背景](https://mathworld.wolfram.com/UnitaryPerfectNumber.html)。本稿は部分結果。素数冪ごとに $(1+1/t)$ を掛けた値が 2 の場合を考える。C は奇数成分から奇数の底への付値行列で、ランクは有理数体上。非零位置数 F と付値の総和は区別する。

1. [ランク 2 以下](rank2.md) と [ランク 3 以下](rank3.md) はともに 6, 60, 90, 87360 で尽きる。特に $F\le3$ ならこのリストに含まれる。逆方向の F 条件は主張しない。
2. [尾が残る場合](escape.md) は大きな単位小行列と、多数の列に同時に重複供給する別の単位小行列群が必須。
3. [安定無限積](stable-rank.md) では固定行の供給先が無限なら任意サイズの三角小行列が必要。有限でも固定部分のランク d に加えて少なくとも一つの次元が必要。末尾のランク 3 に関する仮定はその後の rank3.md によって排除された。

相異なる解の無限列があるなら、尾が一様に消えない部分列を使うか、消える場合に対角部分列を使える。固定部分が有限ランクでも全体のランクが発散する可能性は残る。固定ランク 4 以上の無限列も未排除。したがって F、ランク、次元の絶対上界も原問題の結論も得ていない。

## 再現

このディレクトリで Python 3、assert 有効で実行。最後の既存検査のみ SymPy を使う。

```sh
python rank2.py
python triples.py
python shortrows.py
python ../general-cut-20270101/search.py 10 11 12 13 14 15
```

二つの追加検査は rank2.py を import する。通過時の表示と各除外の根拠は rank3.md に収録。これは独立査読や Lean による検証を経たとの主張ではない。