# AOP の明示的帰結としての odd-width receiver と限定文献照合

2026-12-08 JST。担当: literature agent。新稿の最終 hash review を優先して中断・再開した限定的な一次文献調査である。全公開文献の優先性調査ではない。

## 1. 結論と帰属

今回の

\[
T(2,2s+2,2s+2;3s+3;s+2,0,0)\quad(s\ge0)
\]

は、Abo–Ottaviani–Peterson の既知の induction と既知の四つの perfect cases から、下記の明示的な還元で証明できる。**論文にこの parameter family が一つの定理として明記されていることを確認した、という報告ではない。既知定理の仮定を満たす還元を今回再構成した、という意味での既知結果からの帰結である。**

したがって `dependent_marked_continuation/PROOF.md` の actual relation-space / normal-span / cyclic-block 証明の正しさは変わらないが、その generic dimension conclusion 自体を新しい未公開定理として扱うべきではない。直接の構造証明、exact predicate の明示、source を用いた再構成を研究継続の内容として区別する。

### 一次出典

Hirotachi Abo, Giorgio Ottaviani, Chris Peterson, **Induction for secant varieties of Segre varieties**, *Transactions of the American Mathematical Society* 361 (2009), 767–792, DOI https://doi.org/10.1090/S0002-9947-08-04725-9 。読取版は arXiv:math/0607191v3、2006-08-02。

- Versioned text: https://arxiv.org/html/math/0607191v3
- arXiv: https://arxiv.org/abs/math/0607191
- Publisher PDF: https://www.ams.org/tran/2009-361-02/S0002-9947-08-04725-9/S0002-9947-08-04725-9.pdf
- 使用箇所: §2 の Gⁱ、Definition 3.2、Theorems 3.4–3.5、Corollary 3.6、Proposition 3.17。

以下の parameter substitution と reduction tree は本監査の導出であり、同じ表が原論文に掲載されているとの主張ではない。

## 2. Exact predicate と induction rule

AOP の T(n₁,n₂,n₃;t;a₁,a₂,a₃) は、t full tangents と aᵢ 個の i-th factor-only arms が expected affine span dimension に達するという命題である。従って今回の f₃ は文字通り T(2,m−1,m−1;t;E,0,0) に対応する。

一つの affine factor dimension を複数の summands へ分ける。子 summand ℓ に tₗ 個の own points と、分割軸以外の各 arm counts aᵢ,ₗ を割り当てると、その子の分割軸方向の arm count は

\[
a_j+t-t_\ell
\]

になる。各子が true かつ同じ abundance 側にあると親が true。特に子が全て equiabundant なら親も equiabundant。これは AOP の二分割規則を繰り返したもので、shared actual factors の genericity は同定済みの induction theorem の範囲内で処理される。

## 3. 必要な四つの perfect leaves

以下は全て Proposition 3.17 の complete defective list に含まれず、従って true である。各式の dimensions は projective、counted span は affine とする。

| Leaf | Affine ambient | 条件数 |
|---|---:|---:|
| \(L_{33}=T(2,2,2;3;2,0,0)\) | 27 | \(3\cdot7+2\cdot3=27\) |
| \(L_{23}=T(2,1,2;0;1,3,3)\) | 18 | \(3+3\cdot2+3\cdot3=18\) |
| \(L_{32}=T(2,2,1;3;0,0,0)\) | 18 | \(3\cdot6=18\) |
| \(L_{22}=T(2,1,1;0;0,3,3)\) | 12 | \(3\cdot2+3\cdot2=12\) |

Prop. 3.17 の標準順への置換は、L₂₃ が T(1,2,2;0;3,1,3)、L₃₂ が T(1,2,2;3;0,0,0)、L₂₂ が T(1,1,2;0;3,3,0)。factor dimensions と arm counts を一緒に置換するので、arm direction を取り違えていない。

## 4. Odd square の完全な還元

m=2s+3 とし、第三因子を affine dimensions 3,2,…,2 の s+1 blocks に分け、各 block に三 own labels を置く。first-only arms は全 s+2 本を三次元 block へ置く。対象命題は次の子へ還元される。

\[
B_s=T(2,2s+2,2;3;s+2,0,3s),
\]

\[
s\text{ copies of }D_s=T(2,2s+2,1;3;0,0,3s).
\]

Bₛ の affine ambient は 9m、条件数は 3(m+4)+3(s+2)+9s=9m。Dₛ の ambient は 6m、条件数は 3(m+3)+6s=6m。双方 equiabundant である。

次に第二因子を affine dimensions 3,2,…,2 へ分ける。

- Bₛ では三 own labels を base B³ へ、first-only arms を base へ二本、各 B² へ一本、third-only arms を各 B² へ三本ずつ配る。子は L₃₃ 一つと L₂₃ が s 個。
- Dₛ では三 own labels を base B³ へ、third-only arms を各 B² へ三本ずつ配る。子は L₃₂ 一つと L₂₂ が s 個。

全 leaves が true かつ equiabundant なので、AOP Cor. 3.6 を上へ適用して対象命題が true となる。s=0 では L₃₃ そのもの。最終 leaves の総数と ambient dimension は

\[
L_{33}+sL_{23}+sL_{32}+s^2L_{22},
\qquad27+18s+18s+12s^2=3(2s+3)^2
\]

で整合する。

perfect probe count s+2 で full span となるため、full tangent columns の最大 dimension と probe rows の総数も同時に達成される。各 probe の三 scalar conditions は dual conormal の basis の blocks を成し、任意 prefix を取れる。これにより

\[
f_3(m,m,3s+3,E)=[3(s+2)-3E]_+
\]

が全 E≥0 で従う。これは unmarked secant theorem だけからの推論ではなく、上記の mixed-arm predicates そのものへの帰納である。

## 5. Rectangular extension との対応

b=2s+3、t=3s+3、h=s+2 を固定する。b−1≤c≤t では r₀=t−c、k₀=c−b+1 に対して、第三因子を r₀ 個の二次元 blocks と k₀ 個の三次元 blocks に分ける。各 block に三 own labels を置き、first-only arms を三次元 block に h 本、二次元 block に零本とすれば、子はそれぞれ Dₛ と Bₛ である。

従って、この範囲の E₀=h(c−b+1) における full span も同じ四 leaves から導ける。c≥t の additional one-dimensional columns は、L=P⊥ と actual Y-evaluations に関する原稿の elementary quotient argument で扱える。c<b−1 の射影も AOP Proposition 3.11(ii) の方向と整合する。この矩形族も次元公式の初出との主張を避ける。

## 6. 確認した他の文献事項と限界

### t>m の既出個別例

AOP Example 3.19 は T(2,5,5;7;7,0,0) を明示的に還元し true とする。これは m=6、t=7>m の square partial-secant assertion そのものである。従って t>m の actual marked-column case 全般が初めて扱われた、とは言えない。

### Grassmann secant の関係

Ballico–Bernardi–Catalisano–Chiantini, **Grassmann secants, identifiability, and linear systems of tensors**, *Linear Algebra and its Applications* 438 (2013), 121–135, DOI https://doi.org/10.1016/j.laa.2012.07.045 。確認版 arXiv:1110.6367v3、2012-07-12、https://arxiv.org/pdf/1110.6367 。Theorem 5.1 / Corollary 5.2 は Grassmann secants と ordinary Segre secants の dimension / defect の対応を与えるが、その statement は additional first-only arms E を含む今回の predicate ではない。独立した補足証明なしに exact f₃ へ転用していない。

### 全 t への無条件拡張はしない

低い t も含めて全 E の expected formula を主張すると、AOP Prop. 3.17 の T(2,2,2;2;4,0,0) が反例となる。これは factor permutation 後の同じ list の (2;0,0,4) で、expected conormal 1 に対して defective である。t=1 にも例外がある。

今回必要な high-density 帯 m≥5、m≤t≤floor(3(m−1)/2) へ制限しても、AOP の通常の monotonicity だけでは t を一つ減らし、その代わりに E を増やして exactness を保つことは従わない。t≡1,2 mod 3 の未確認域を、今回の t≡0 mod 3 の構成で埋めたとはしない。これはこの限定調査・今回の還元での未確認範囲という意味で、世界の文献で未解決との断定ではない。

### Odd unmarked Strassen exception は別の点

Friedland, arXiv:0805.3777v5（2011-01-21）, §5, Eq. (5.4), https://arxiv.org/html/0805.3777v5 は grank(3,2p+1,2p+1)=ceil(3(2p+1)²/(4p+3))+1 を記録する。m=2s+3 なら p=s+1 で、generic rank は 3s+5。一方、今回の own count は 3s+3、その次の unmarked count 3s+4 は expected filling count だが実際には full span ではない。first-only probes を付した今回の assertion と混同しない。

## 7. 監査上の更新

`DEPENDENT_MARKED_FINAL_HASH_REVIEW.md` と `RECTANGULAR_FINAL_HASH_REVIEW.md` は数学的正当性の判定として維持する。本メモはそれらに先行結果との関係を補足するもので、凍結された原稿 bytes は変更していない。一般記号による有限の reduction を検証したのであり、numerical scan や unmarked results の名前だけで結論を代用していない。
