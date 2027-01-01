# Erdős #1052　成分の同時変更と乗法位数

2027-01-01 JST。[原問題](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean) はユニタリ完全数の有限性。本フォルダは部分結果である。絶対上界、無限解族、独立査読、Lean 検証は未達。

## 解を作る方向

[三成分の全検査](three.md)。既知の五解の一つから奇数成分を任意個残し、残りをすべて除き、2 の指数を自由に取り、奇数成分を最大三つ加える。指数を変えた奇数成分も一つの追加に数える。候補全体を解の等式から有限化した。2,058 種類の残し方（同じ成分集合は統合）、365,360 組の偶数指数との組合せを検査し、得られた解は既知の五解だけであった。

同じリポジトリ内で隣の extensions-20270101 ディレクトリを保ち、Python 3 と SymPy で assert を有効にして実行する。

| コマンド | ログ | 二項検査に進んだ三項の先頭候補 |
|---|---|---:|
| python [replace.py](replace.py) | [run.log](run.log) | 212368 |
| python [quick.py](quick.py) | [quick.log](quick.log) | 116061 |
| python [cert.py](cert.py) | [cert.log](cert.log) | 21328 |

quick.py は基本版に二素因数を検出する gcd 検査を追加した中間版。cert.py は三項の生成法も変更し、既知解の期待される 257 件の分解と検査結果を比較する。三版には共通実装がある。

## 有限性の方向

[orders.md](orders.md) は新しい素数冪の個数に制限を課さず、偶数成分が供給する素数を 2 の乗法位数で分類し、積に残る不足分を評価する。[effective.md](effective.md) は $n=2^b\prod p^{e_p}$ で $f=\#\{p>2:p\mid n,\ p\nmid 2^b+1\}$ とし、$f$ と b の奇数部分の重複込み素因数数を同時に制限すると、K の上界を整数の再帰式で与えられることを示す。特に相異なる任意の無限解列で
$$
 f+\Omega(b/2^{v_2(b)})\longrightarrow\infty
$$
が必要。両変数が増える場合を含め、この必要条件が実現できないという証明はない。有限探索で残した成分数の制限を無限解列一般に適用していない。
