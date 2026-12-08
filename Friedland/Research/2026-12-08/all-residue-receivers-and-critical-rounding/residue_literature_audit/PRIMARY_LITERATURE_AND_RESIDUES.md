# Residue 1/2 の partial-secant 文献・適用監査

2026-12-08 JST。担当: literature agent。今回の限定照合の記録であり、全世界の先行研究を網羅したとの主張ではない。既存の原稿と既存のレビューは変更していない。

## 1. 対象の定義と検索の結論

複素ベクトル空間の次元を `dim A=3, dim B=b, dim C=c` とする。`t` 個の実際の rank-one points における full tangent と、別の `E` 個の rank-one pairs `(y,z)` における `A⊗y⊗z` を合わせた span の conormal dimension を `f3(b,c,t,E)` とする。Abo–Ottaviani–Peterson の記号では、期待次元を持つという主張は文字通り

\[
T(2,b-1,c-1;t;E,0,0)
\]

である。期待 conormal は `[D-3E]_+`, `D=3bc-t(b+c+1)`。

今回の調査範囲は `t=3n+1,3n+2`、おもに `b,c≥2n+2` の高密度帯である。この全範囲・全 `E` の exact formula をそのまま明記した既存の parameter theorem は、今回確認した一次資料では同定できなかった。この文言は「世界的に未解決」の意味ではない。旧文献の induction の適用で得られる部分族と、追加の actual construction を要する残りを区別する。

## 2. 確認した一次資料と使える範囲

### Abo–Ottaviani–Peterson

H. Abo, G. Ottaviani, C. Peterson, *Induction for secant varieties of Segre varieties*, Trans. Amer. Math. Soc. 361 (2009), 767–792. DOI: https://doi.org/10.1090/S0002-9947-08-04725-9 。今回本文を開いて確認した版は arXiv:math/0607191v3、2006-08-02。

- Versioned text: https://arxiv.org/html/math/0607191v3
- Publisher PDF: https://www.ams.org/tran/2009-361-02/S0002-9947-08-04725-9/S0002-9947-08-04725-9.pdf
- 確認箇所: Definition 3.2、Theorems 3.4–3.5、Corollary 3.6、Proposition 3.17、Examples 3.19–3.20、Proposition 4.10。

既知の小基底と同じ abundance 側での分割を使える。異なる葉の actual factors を根拠なく独立な自由行列に置き換えることは、この theorem の適用には含まれない。

今回、own 4/5 の anchor 構成に必要な次の二つを Proposition 3.17(iv) の complete defective list と照合した。どちらも list に入らず true である。

| Predicate | Ambient | 条件数 |
|---|---:|---:|
| `T(2,2,2;0;1,4,4)` | 27 | `3+12+12=27` |
| `T(2,2,2;0;0,4,5)` | 27 | `12+15=27` |

これは AOP の既知の小基底であって、今回発見した rank theorem とは数えない。同一 leaf 内で点の追加の同定を課す場合には、その追加条件は別途確認が必要である。

### Grassmann secants との区別

E. Ballico, A. Bernardi, M. V. Catalisano, L. Chiantini, *Grassmann secants, identifiability, and linear systems of tensors*, Linear Algebra Appl. 438 (2013), 121–135, DOI https://doi.org/10.1016/j.laa.2012.07.045 。前段で確認済みの版 arXiv:1110.6367v3、2012-07-12、https://arxiv.org/pdf/1110.6367 。Theorem 5.1 / Corollary 5.2 の ordinary Segre secants との対応だけでは、追加した `E` 本の first-only arms の rank が期待値であることは出ない。

今回さらに E. Ballico, *Joins, Secant Varieties and Their Associated Grassmannians*, Mathematics 12(9) (2024), 1274、公開日 2024-04-23、DOI https://doi.org/10.3390/math12091274 、https://www.mdpi.com/2227-7390/12/9/1274 を確認した。Theorems 1–2 は不変な irreducible family に対する rank growth の不等式で、今回の二種類の counts `(t,E)` を持つ exact predicate を一律に評価する statement ではない。Propositions 1–2 の一般 ambient projective automorphisms による join の結論も、actual tensor-factor group と generic rank-one pairs にそのまま置き換えられない。従って本作業では残りを埋める theorem として採用していない。

## 3. 本監査で再構成した C3 packet の還元

以下は AOP の既知 induction を具体的な parameter に適用した本監査の導出であり、同じ family が原論文に明記されているという意味ではない。

`b=2n+2`、C-width `d=3`、own count 3 とする。global pair count が `t` のとき、残る `t-3` 個はこの packet の C-only arms になる。first-only probes を加える前の signed corank は

\[
d(3b-t)-3(b+1).
\]

### t=3n+1、n≥2

対象 `T(2,2n+1,2;3;n+2,0,3n−2)` は perfect である。B を `3+(n−1)·2+1` に分け、三 own labels は B3 へ置く。

| B block | 個数 | own | `(A,B,C)` arm counts |
|---|---:|---:|---|
| B3 | 1 | 3 | `(2,0,0)` |
| 通常 B2 | n−2 | 0 | `(1,3,3)` |
| 特別 B2 | 1 | 0 | `(2,3,2)` |
| B1 | 1 | 0 | `(0,3,2)` |

各葉は perfect。B3、B2 の葉は AOP Proposition 3.17 の true cases。B1 は次の直接説明で true：二本の C-only arms が二次元 A-subspace と C の tensor product を埋め、残る一次元 A-quotient と C の三次元空間を三本の generic B-only point conditions が埋める。総 A-arm count は `2+(n−2)+2=n+2`、総 C-arm count は `3(n−2)+2+2=3n−2`。

### t=3n+2、n≥1

対象 `T(2,2n+1,2;3;n+1,0,3n−1)` も perfect。上と同じ B split において特別 B2 を通常 B2 に変え、通常 B2 を `n−1` 個置く。B3 と B1 は同じ。総 A-arm count は `2+(n−1)=n+1`、総 C-arm count は `3(n−1)+2=3n−1`。

両者とも AOP の equiabundant induction によって成立し、uniform proof 担当へ共有した。ただし、これは C3 packet の statement であり、元の全 C-width・全 E を証明したことにはならない。

## 4. 端数と既知の反例

同じ最小幅 `b=2n+2` で C-width を2にすると、own 3 packet の signed corank は residue 1 で `+1`、residue 2 で `−1` となる。一つずつ独立に飽和する構成では、前者は三条件の probe を使う際の端数、後者は過剰条件が発生する。従ってこれらを単純に足して global expected rank と等号になるとは結論できない。複数 packet の実際の共有変数を保った pooling、または別の anchor が必要となる。

また `D≡1,2 mod3` の場合、`ceil(D/3)` 本の probes で full span という一点だけでは、`floor(D/3)` 本で三条件ずつ独立という主張は導けない。subabundant endpoint と superabundant endpoint の双方、または全 prefix を含む実際の witness が必要である。

除外・対照例を保持する。

- `b=c=2n+1,t=3n+1,E=0` は odd-square Strassen exception の位置。Friedland の arXiv:0805.3777v5、2011-01-21、§5 Eq. (5.4)、https://arxiv.org/html/0805.3777v5 で generic-rank のずれを確認済み。
- `b=c=4,t=5,E=0` は AOP Proposition 4.10。projective secant dimension は43、affine span は44、従って conormal は4で、期待値3と異なる。
- 低い own count も含む無条件の全 E 公式は `T(2,2,2;2;4,0,0)` 等で偽になる。今回の高密度帯の議論と混同しない。
- AOP Example 3.19 は `T(2,5,5;7;7,0,0)` を明示的に扱っている。従って residue 1 や `t>min(b,c)` の partial-secant case が全て今回初めて研究されたとの主張も避ける。

## 5. 調査範囲と次の監査

exact phrase を用いた限定検索の結果、AOP の一次本文と既存の Grassmann-secants 資料が主要な適用源だった。検索結果に現れた ordinary secants の一般論・二次資料・Segre–Veronese の別 multidegree の結果を今回の partial predicate の根拠には用いていない。

root の three-C2 pooling と uniform 担当の own4/5 anchor により新たな原稿が凍結されたら、その final hash と actual factor-sharing、共通非空開集合、全 E の端数 endpoint を別ファイルで独立レビューする。これは今回まだ証明済みと記録していない。
