# C3 packet と free C3 block の AOP による完全な還元

2026-12-08 JST。literature agent の独立導出・レビュー。係数体は C。既知の小基底に対する明示的適用であり、次元公式の文献上の新規性は主張しない。

## 1. 記号と一次出典

`dim A=3, dim B=b, dim C=3`。full mark `(x,y,z)` は三つの実際の接空間 arm を、C-only pair `(x,y)` は `x⊗y⊗C` を、A-only probe `(y,z)` は `A⊗y⊗z` を与える。AOP の `T` の dimensions は projective、arm counts は `(A,B,C)` の順。

出典は H. Abo, G. Ottaviani, C. Peterson, *Induction for secant varieties of Segre varieties*, Trans. Amer. Math. Soc. 361 (2009), 767–792, DOI https://doi.org/10.1090/S0002-9947-08-04725-9 。確認版 arXiv:math/0607191v3、2006-08-02。

https://arxiv.org/html/math/0607191v3

使用する結果は Definition 3.2、Theorems 3.4–3.5 / Corollary 3.6 の分割、Proposition 3.17 の小次元完全分類。以下の parameter bookkeeping と fixed-Q の説明は本記録の導出である。

## 2. 三つの full marks を持つ C3 packet

**命題 T。** `s∈{1,2}, n≥1, b≥2n+3` とし、`t=3n+s` とする。C3 内に三つの full marks を置き、その第三因子を順序付き基底に固定する。さらに `t−3` 個の generic actual C-only pairs を加える。この fixed-third family の generic conormal dimension は、任意の `E≥0` に対して

\[
\left[3(2b-3n-s-1)-3E\right]_+.
\]

### 分割と各葉

`H=b−(2n+3)≥0` とおく。

\[
B=B_0\oplus U_1\oplus\cdots\oplus U_{n-1}
\oplus U_*\oplus L_1\oplus\cdots\oplus L_H,
\]

ここで `dim B0=3`, `dim Uj=dim U*=2`, `dim Lh=1`。三 full marks の B 因子は B0 に置く。各通常 Uj へ三 C-only pairs、U* へ s C-only pairs を置く。したがって追加 pair 数は `3(n−1)+s=t−3`。

| B summand | 個数 | own full | C-only | inherited B-only | A-only probes |
|---|---:|---:|---:|---:|---:|
| B0 of dimension 3 | 1 | 3 | 0 | 0 | 2 |
| Uj of dimension 2 | n−1 | 0 | 3 | 3 | 1 |
| U* of dimension 2 | 1 | 0 | s | 3 | 4−s |
| Lh of dimension 1 | H | 0 | 0 | 3 | 2 |

B0 は `T(2,2,2;3;2,0,0)`、通常 Uj は `T(2,1,2;0;1,3,3)` で、既知の true perfect leaves。

U* の二つの命題は

\[
T(2,1,2;0;3,3,1),\qquad T(2,1,2;0;2,3,2).
\]

B を第一因子へ移した標準順ではそれぞれ

\[
T(1,2,2;0;3,3,1),\qquad T(1,2,2;0;3,2,2).
\]

双方 Proposition 3.17(iii) の defective list に含まれず true。条件数は `3(4−s)+2·3+3s=18` である。dimensions と arm counts は同時に置換している。

### 同じ三つの own pairs Q を共有する根拠

各新しい B summand の inherited pairs は同じ `Q_i=(x_i,z_i)` である。`x_1,x_2,x_3` と `z_1,z_2,z_3` が各々独立な条件は非空開集合。三組の ordered bases に対し GL(A)×GL(C) は推移的であり、任意の generic true leaf を `Q_i=(e_i,c_i)` に移せる。葉の maximal-rank open と二つの独立性の open は同じ irreducible parameter space 上で交わるため、この正規化で非零 minor は失われない。

従って、同じ固定 Q に対して各葉の private pair/probe variables 上で非零 polynomial minor が存在する。有限個の葉のそれらの積も非零。共有 Q を各葉ごとの独立な自由行列へ置換していない。

### 一次元 summand の直接証明

`Q_i=(e_i,c_i)` とすれば、Lh 上の conormal は対角成分が零の 3×3 matrix。A probes の C 因子を `(1,1,1)` と `(1,2,3)` に取る。各 row の二つの off-diagonal entries に対する 2×2 determinants は順に `1,2,1` で、全六変数が消える。これは二本の actual A-only arms による full span を直接証明する。

### 総数と全 prefix

総 probe 数は

\[
E_0=2+(n-1)+(4-s)+2H=2b-3n-s-1.
\]

probe 前の dimension-count 下界は

\[
9b-3(b+4)-3(3n+s-3)=3E_0.
\]

B の直和に支持を分けた実列が E0 probes で ambient を埋める。よって初期 conormal は厳密に 3E0 次元であり、E0 個の各三条件が独立である。全 prefix は三ずつ rank を増やし、飽和後は任意の追加 probes を加えられる。これで命題 T が従う。

## 3. Free C3 block の自足する AOP 還元

**命題 F。** `s∈{1,2}, n≥1, b≥n+2` とし、`t=3n+s`。full marks を持たない C3 block に、t 個の actual C-only pairs と E 個の actual A-only probes を置く。generic conormal dimension は全 `E≥0` で

\[
\left[3(3b-t)-3E\right]_+.
\]

これは今回の用途では F061 の一般 two-arm theorem を使わずに証明できる。

### 分割

B を次の summands に分ける。

- 一つの B3。
- `n−1` 本の一次元 summands。
- `b−n−2` 本の一次元 summands。

B3 には `3+s` 個の C-only pairs と `6−s` 個の A-only probes を置く。必要な predicate は

\[
T(2,2,2;0;6-s,0,3+s).
\]

s=1 では arm counts `(5,0,4)`、s=2 では `(4,0,5)`。どちらも `(0,4,5)` の permutation であり、Proposition 3.17(iv) による true perfect case。条件数は27。

次の n−1 本の各 line には三 C-only pairs を置き、その A factors を基底にする。各 line 上の A⊗C を完全に埋める。残る b−n−2 本の各 line には三 A-only probes を置き、その C factors を基底にして同様に埋める。

総 pair/probe counts は

\[
(3+s)+3(n-1)=3n+s=t,
\]

\[
E_0=(6-s)+3(b-n-2)=3b-t.
\]

この数は仮定下で正で、各葉は perfect。直和の実際の full witness は初期 conormal の下界 `9b−3t=3E0` に等しい三条件×E0 probes で飽和する。したがって命題 T と同じ prefix 論法で全 E の式が従う。

### 他の packet との simultaneous genericity

上の支持による特殊化は、任意の prescribed nongeneric pair list について成立を主張するものではない。実際の t 個の pair と probe factors の全 affine parameter space 上の一つの非零 minor を与える。その rank-open は同じ marked-pair list を使う他の packet の rank-open と交わる。共有 pair を保った global assembly で使用できる。

最終 residue theorem の `b≥2n+s+2, n≥2` は命題 F の仮定を満たす。この補足により free C3 input は本記録と AOP の小基底だけで確認でき、F061 の証明全体の再検証を今回の依存条件に追加する必要はない。
