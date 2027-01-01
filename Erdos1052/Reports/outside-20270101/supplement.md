# 補足　外側の整数の大きささえ不要な条件

[主定理](README.md) の C=1。$Z=2^a+1$、$V$ は N のうち $2Z$ と互いに素な最大約数、$H(V)=v_2(\sigma^*(V))$。Z の全素因数は N に入り、それ以外の奇素数冪は V に正確に入る。従って
$$
 a+1=H(V)+\sum_{q\mid Z,\ q\ {\rm prime}} v_2(q^{v_q(N)}+1).
$$
a 偶数では $a+1-H(V)=\omega(Z)$。a 奇数なら
$$
 a+1-H(V)=\omega(Z)+\#\{q\mid Z:q\ {\rm prime},\ q\equiv3\bmod8,\ v_q(N)\ {\rm odd}\}.
$$
これは前稿の剰余類を使った等式である。従って全ての場合で $H(V)=a-O(a/\log a)$。ここで $\omega(Z)!\le Z$ から $\omega(Z)=O(a/\log a)$ を用いた。小さい a は個別に扱う。

**有限判定。** $H(V)\le T$ だけを仮定すれば、V の大きさを指定せず全解を有限探索できる。実際 $m=\omega(Z)$ として $m!\le2^a+1\le2^{T+2m}$。$m!/4^m$ は $m\ge4$ で狭義増加し無限に発散するので $m!\gt2^T4^m$ となる最初の $m\ge4$ を M とすれば $a\le T+2(M-1)-1$。あとは [主定理](README.md) の第1節でよい。よって真の解全体の有限性と H(V) の一様有界性は同値。H(V) の絶対上界はまだない。

**計算監査。** [cuts.py](cuts.py) の出力は N,a,Z,v,V,尺度因子,検査した核数（v,V は C=1 の値）。既知の5解で奇数核の全選択を検査。探索用ソースは [search_sources.json](search_sources.json) に各ファイル名をキーとして収録。[実行ログ](runs.txt) を参照。空のディレクトリで Python 3 と SymPy を使い、次を実行する。

~~~python
import json,pathlib
for p,s in json.load(open('search_sources.json')).items():
    pathlib.Path(p).write_text(s)
~~~

python all_a.py 1 25 が基本探索。出力は a、節点数、解のリスト、終了条件。complete のみ全探索。既知解を入力せず $2^{a+1}/(2^a+1)$ から奇素数冪を昇順に選ぶ。各段階の残比 A/B は既約。h はその分子の2進付値である。B の各素因数は必須で、未使用の自由枠は $h-\omega(B)$ 以下。次の成分が t 以上なら各必須底の許される最小冪を使い、残る自由枠はすべて $1+1/t$ 倍で上から抑える。上界は t に関し非増加。探索上下限は [前稿](../repair-distance-20270101/README.md) 第1節。width と nodes は未完了を表す。解候補では積を再計算して確認。

exact, final, quick は高速化試行。自由枠が1のとき非必須の底の行 x を選べば $v_2(x+1)=1$ であり、$(x+1)/2$ のうち B の底以外は A の奇数部を割る必要がある。そのためこの約数を列挙する。quick では B の素因数を差分更新して各回で積を検査する。自由枠ゼロでは必須行の2進消費がすべて1なので3 mod 4の冪を次の冪へ送る。探索の途中で中断した結果は結論に使わない。