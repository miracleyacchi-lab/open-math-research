# UPPER47：MARKED nonself 固定ゲートと実配置の残差

本資料は長方形H3・第4版の非圧縮単体引継ぎです。

## 固定ゲートは検証済み
`RectangularH3.External.Upper47.upper47_marked_25_nonself12_full : LinearMap.ker upper47Marked25Nonself12.mulVecLin = ⊥` は strict および独立カーネル合格。29×8の上8行に左逆を掛け、全列の核を排除。再実装不要。次の単位はこの具体行列の転置・添字・符号と、同一実配置における実MARKED gate の一致を示すこと。固定配置での角括弧の外側条件、他のゲート、物理費用をこの finite gate の結論と混同しない。
```lean
import Upper47Nonself12Rank
#check @RectangularH3.External.Upper47.upper47_marked_25_nonself12_full
```
原寛容域の全 MARKED、UPPER47 の GridSpan、公式提出は未完。支給されていない同一基点の実行列を仮定して全域を主張しない。

## 数学・前提の供給元

### UPPER47-FINITE/math/UPPER47-COMMON.ja.md

```markdown
# UPPER47 の同一配置監査：標識付き射影記録から実欠損旗まで

**範囲。** 25≤a≤47、a≤b<4a、2L−5≤c<(a−1)(b−1)。積の個数は
R=ceil(abc/(L+c))、E=ab−R。統合原稿の UPPER47、Main §5 第12行。
ここでは標識枝の局所証明書と大域的同時性、ならびに射影・欠損との接続を
示す。既存の接触恒等式・HIGHER の数値定理・CONCENTRATION・INTEGER_CONTACT
の幾何本体は指定版を入力とする。公式 Lean 検証は対象外。

## 1. 臨界数を変えない区間

THIRD の定理で E≤3b は処理済みとし、残る E ごとに R=ab−E を固定する。
E=floor(abL/(L+c)) の同値条件は
 (R−1)L < (E+1)c かつ Ec≤RL。
したがって UPPER47 §1 の lo と hi は、整数除算と厳密上端を含めて正しい。
既知の正予算・整除枝を扱った後、c/gcd(R,c)≤4 の**終端連続区間だけ**取り除く。
残る区間の最上端 x で実接空間を張れば、同じ R の任意の c≤x で第三因子の
全射によって張る。各第三ベクトルに零が出ない全射を有限個の開条件で選べばよい。
この操作で整数格子の座標範囲が自動的に小さくなるとは主張しない。
射影後の整数係数 Jacobian 小行列式を、新しい寸法の格子に再補間する。
HIGHER の代数的単調評価はこの射影と区別する。両者とも別の R にまたがらない。

## 2. MARKED_FAN の一般群版：一つの実記録写像

k 個の選択マークの両因子を独立にし、異なる行・異なる群の第1列に固定する。
U は最初の k 行／選択 k 列の物理セルの和（選択した対角を除く）、
U_i は各十字、共通セルは同じ座標を一度だけ含める。
各群の幅 n と商次元 H'、マーク数 s'∈{0,1} に対し
an−H'−s' 個の非標識積をその列群内に置く。
群内の全積（選択マーク込み）を独立にできる非空開上で、商の基底を選ぶ。
生の群内因子の積空間は既約で、その商枠を選んだ非空有理開も既約となる。
特別化した配置で微分するとき、非標識積の速度を群内に制限しない。
微分対象は MARKED §2 の**元の全配置**・商の基底・共通セル固定ゲージの写像
ρ: Record → Hom(U,V) である。

微分の余核を T:V→U と書く。商枠の変動から ΦT=0。
独立な放射を用いて T を積×共変数に展開すると、選択マークの係数は
対角キャンセルにより一意に決まる。非標識積 ν の係数を受信群ごとの β_ν に分ける。
固定順序群対（送信 n、受信 m）に対し、送信積行列 A と受信商 F を用いて

    T_{iu}=Σ_ν A_{ν,(i,u)} β_ν ,
    V_v=F(e_v⊗Y_target) + [受信群が v を含む場合のみ F(X⊗y_mark)]

とする。送信の非標識列は i>k で T_{iu}=0、i≤k で T_{iu}|_{V_i}=0。
送信の標識列は i>k で T_{iu}|_{V_v}=0。交差セルは一方的に独立に動かさない。
各非標識積の第2速度は全受信群に及び β_ν∘F(x_ν⊗Y_target)=0。
第1速度は送信群の第2因子を保つため、β_ν∘F(X⊗y_ν)=0 は自己群だけである。
これが `upper47.mjs` の `pair` の方程式と一致する。

ベクトル方程式の列数は (a−k)(n−s')、未知の行数は an−H'−s'。
その行列の転置の核の行次元は、ベクトル方程式部分が最大階数なら
d=kn−H'+s'(a−k−1)。証明書の次元等式はまさにこの最大階数を確認する。
X の未選択座標の鋳型を使い β=JᵀZ と置く。残りの同じ方程式を厳密な
F_1009 上で列階数 dG（受信商次元 G）まで取る。元の積行列の独立性、
J, F を選ぶ消去ピボット、およびこの列階数に必要な小行列式を同じ
局所環 Z_(1009) 上で持ち上げれば、同じ整数生データにおいて標数 0 でも成立する。
縮約した核の次元が変わらないので、縮約後だけを根拠に元の微分の未知数を
見落とさない。

非自己群対の各証明書は、その二因子の独立な変数の上の非空開を与える。
自己群対では S=W として**同じ因子を一度だけ取る**ので、一因子への非空開になる。
非自己群であって同じ型のものに自己テストを流用しない。型の重複時は別に
非自己テストを行う。二つの標識行が異なる場合には最初の k 行の置換により
第1行／第2行のテスト、自己群は同じ第1行のテストと同値である。
各対の各開を全群の既約なアフィン積に引き戻すと非空で、有限交差も非空である。
その共通実群配置で**全て**の β が消え、したがって全領域写像 ρ の
微分が全射、複素化した ρ は支配的になる。局所階数の個数を足して
そのまま三因子接空間が張るとは言っていない。

## 3. 同じ記録に上がる実欠損のファイバー

仮に x の実接空間が一般に欠損するとする。HIGHER-actual-fibre
§§1–2 の実右核束の構成を用いる。選択した順序付き独立ペアは
GL(A)×GL(B) で固定マークに正規化できる。従って一般の実欠損束の開条件を
持つペアの像は固定標識スライスにおいても非空開である。一方 §2 はその
同じスライスの無制限の ρ の支配性である。商の枠・許可ゲージの自由度を
含む既約定義域をペア開に制限しても ρ の支配性は保たれる。特別化した群の
一配置が一般欠損束の点でもあるとは仮定しない。

実際の同じペアと商枠・ゲージを固定すると、実の第三関係行列 Γ と
その実コノーマル F の運動は記録 ρ を変えない。実接触恒等式の下で
p=p_Z=dim Z、w=p−g、g=dim(Z∩K_i)、B=L−w、H=E−p とすれば、
同じ固定ファイバーの上下界を比較する。下界は
C*=max(0,1+Rw−xp)（HIGHER-actual-fibre §2 の同一実点での dZ）。
一方 CROSS_COST §1 の双対セル計算と部分直和計算は、同じ記録の上の
Z,S と真正リフトに対する別々の上界であり、損失を足し合わせない。
両方を取ると

    kBg+C* ≤ pH+min(Δ_D,Δ_P).

φ の像だけを別の一般商に取り換えたり、接触面の一般位置を追加仮定したりしない。
ここでの p は Gale 支持次元ではない。r=R>ab/2>2L、
3≤k<a、b>2k−2 を満たすため、CROSS_COST §1 のこの適用の閾値を満たす。
THIRD §3 の二必要条件との同時整数総当たりで、標識枝の全候補 (w,g) が矛盾する。
HIGHER の通常枝では、同じ実ファイバー補証を使い、代わりに
HIGHER §3 による支配的記録と §§1–2 の数値矛盾を適用する。

既存の `HIGHER-actual-fibre` が PROJECTIVE_RECORD の特化で述べた
同時性の移植に必要なのは、固定独立標識スライスの同じ商写像への支配性、
座標変換不変の実ペア開、実右核束の動きだけである。§2 が第一条件を与え、
他の二つは標識数や群割りに依存しない。この移植では PROJECTIVE_COVER の
数値領域、E+k の先行補助商、あるいは別の支配写像を使わない。

## 4. 残る依存関係と検証区分

- 固定統合原稿 `406860f29b06ae98dba887dbedf753496ea0803d`。
  UPPER47, `upper47.mjs`, 固定ログ, CROSS_COST, CROSS_LIFTS, INTEGER_CONTACT,
  CONCENTRATION は `fc29f194675232a073a87817aef5ecbf99bffc40`。
- THIRD §1・§3、MARKED §1–2、HIGHER §§1–3 は
  `e4a9da0519249347ba7059daf27d2121e06b2634`。
  MARKED_FAN の §1 の**座標微分計算**のみ
  `1660eff1a996e3ec08a68beabc19a621409667b0`。
  10行・k=6 の数値的定理は一般次元に使わない。
- HIGHER-actual-fibre と、必要な実接触恒等式への入力は
  `6c6971e637e7ccc61339e0b47ff33a7be96c4865` の PaperProofFromH3 研究資料。
- 固定 C：1,699,694 個の一定 R 区間、3,108,036 寸法組、終端除去幅 5,448。
  標識 47 区間・157 幅、その数学的枝の入力は117有限体順序系（最大432列・4179行）。
  算術 manifest `049b3ab534b9de87e917f76b491fe0fe3a942ea320ff11fe0b98e4f02259db6d`、
  rank 証明書 `d50a56c25f549a59e26882e01ac857b1a0ac072f60b9aa572d3646bfbe15550e`。
- **M**：区間射影、同一配置の記録微分の全射、CROSS_COST に同じ実旗を
  用いる接続。**C**：上記の固定数値・階数証明書。**O**：接触恒等式・
  CONCENTRATION・INTEGER_CONTACT・THIRD などの幾何本体の独立再証明、
  H3 全枝の一括監査、Lean/公式認証。本稿はこれらを得たとはしない。
```

### UPPER47-FINITE/evidence/UPPER47.md

```markdown
# The upper complement at intermediate heights and aspect below four

**M+C.** For every
\[
25\le a\le47,\qquad a\le b<4a,\qquad
   2L-5\le c<(a-1)(b-1),\qquad L=a+b-2,
\]
the actual critical rank-one tangent sum has dimension \(abc\), and there is a bounded integer-grid witness. Write \(r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ \sigma=rL-cE\).

The inputs under Friedland/Workstreams/RECT-H3/2026-12-16 are first-gap-and-widthfree-third/{THIRD,MARKED}.md and five-rows-and-third-width/HIGHER.md at e4a9da0519249347ba7059daf27d2121e06b2634, twelve-sixtyfive-and-seam-atlas/MARKED_FAN.md §1 at 1660eff1a996e3ec08a68beabc19a621409667b0, and their cited inputs. Also used are CROSS_COST §1 with CROSS_LIFTS, INTEGER_CONTACT with BALANCED_HESSIAN §§3–4 and SIXTYFIVE §1, and CONCENTRATION. Only the geometric criteria of those papers are needed here, not an extrapolation of their numerical thresholds.

## 1. Exact intervals

By THIRD take \(E>3b\). The intervals checked by upper47.mjs are
\[
 3b<E\le\left\lfloor\frac{abL}{3L-5}\right\rfloor,\quad
 l=\max\left(2L-5,\left\lfloor\frac{(r-1)L}{E+1}\right\rfloor+1\right),
 \qquad h=\min\left((a-1)(b-1)-1,\left\lfloor\frac{rL}E\right\rfloor\right).
\]
Retain \(l\le h\). These are equivalent to \(E=\lfloor abL/(L+c)\rfloor,\ l\le c\le h\) in this range. The code checks the total against the independent count up to
\(\min((a-1)(b-1)-1,\lfloor abL/(3b+1)\rfloor-L)\) for each \(a,b\), summed over those pairs.

Use the positive, divisible and reduced-denominator predicates exactly as justified in THIRD §1, including square widths. For clarity if \(s=\lfloor E/L\rfloor\), the positive test is
\(E=sL\) or \(E\ge(s+1)(L-s)\): the canonical index then reaches \(s\) or \(s+1\) respectively, and \(s+1\le a\) since \(c>L\) implies \(E<ab/2\le aL/2\). Divisible means \(a\mid r\) or \(2\mid a,\ (a/2)\mid r\). Otherwise strip only a terminal consecutive run with \(c/\gcd(r,c)\le4\), and let \(x\) be the upper endpoint remaining, possibly \(l-1\). A genuine full rank at \(x\ge l\) suffices for the remaining interval: project the third factor surjectively to any smaller dimension there, taking the image of the literal tangent sum. The critical \(r\) stays fixed and the factors can be taken general so the images are nonzero. This is not a monotonicity assumption on contact inequalities.

## 2. Sufficient tests on a remaining interval

* **concentration:** use CONCENTRATION (C) at \(c=x\), trying \(m=1,\ldots,s+1\) for \(s\ge4\). The guard \(sL<E<(s+1)(L-s)\) is explicit. The parameter \(m\) counts exceptional marks, not contact dimension.
* **higher:** choose \(3\le k\le\min(a-1,16)\) with \(b>2k-2\). The core loop tries \(0\le t\le a+k-2\) and takes \(B=b-k,\ d=\lceil(E-t)/B\rceil\ge2,\ T=\lfloor B/d\rfloor\ge k\). It checks the HIGHER §3 base-row requirements with \(p=a-\lceil((a-1)k-t)/T\rceil<a\), namely
\[
 p\ge\max(k,d+(d-1)(k-d)_+,t-k+1),\qquad k(p-1)\ge t .
\]
This is an admissible choice since any unused base rows are allowed in that construction. In the scalar loop write \(f=E-L,\ D=l-L\). Require
\[
 f\ge L,\quad E\le(k+1)(b-1),\quad ((k-1)L-E)D\ge L^2,
\]
\[
 k(b-2k+2)Lf\ge(b-k+1)E^2,\quad
 fDL-L^3\ge(a+k-3)(f^2-L^2).
\]
These are the refined HIGHER §2 bounds at \(l\). In particular for \(Q=E/L,\ u=Q-1\) the discounted bound implies \(k\ge Q^2/u=Q+1+1/u\). Thus both contact sizes are excluded; increasing \(c\) in this interval preserves these tests.
* **contact:** use INTEGER_CONTACT at \(c=x\), trying both selected-count and compressed Hessian exits separately for every \(1\le m<L\), now a contact dimension. In this box \(r>ab/2>2L\). Each integer root suggested by the square root is checked in the quadratic and at its predecessor.
* **marked:** use the full-domain record of §3 below at \(c=x\) and the following integer test. For \(1\le w<L,\ 1\le g\le E-L\), put \(B=L-w,\ p=w+g,\ D=x-L,\ K=\lceil E/(b-1)\rceil\). Require the two necessary conditions of THIRD §3,
\[
 (x-w)g\ge(r-E-D)w+1,\qquad
 B\le b+1-K\ \Longrightarrow\ Dp\ge (r-E-B)w+1.
\]
Let \(t_0\) be the first index satisfying \(t_0(L-t_0+1)\ge E\), and \(\ell=\min(k,1+\lfloor w/2\rfloor)\). By CROSS_COST §1 an actual defect must also satisfy
\[
 kBg+\max(0,1+rw-xp)\le p(E-p)+
 \min\left\{
 k(k-1)\min(g-\lceil g/(t_0-1)\rceil,(E-2(L-1))_+),
 p[k(k-1)-\ell(\ell-1)]
 \right\}.
\]
The test succeeds if no integer pair survives. Dropping the extra restrictions \(g\le(t_0-1)w\) and the no-loss case for \(B\le b-k\) only weakens this exclusion. Here \(r\ge2L,\ 3\le k<a,\ b>2k-2\) as required.

## 3. Marked group certificates

The last branch uses \(k=5\) for \(s=1\) and \(k=6\) otherwise. In each surviving instance put \(u=b-4k>0\). For the integer \(H\) in the log let \(q=\lfloor(E-kH)/u\rfloor,\ v=E-kH-qu\). Take
\[
 k\text{ groups }(4,H,1),\qquad u-v\text{ groups }(1,q,0),
 \qquad v\text{ groups }(1,q+1,0).
\]
These are width, quotient dimension and mark count; the total width is \(b\), quotient dimension \(E\), and exactly \(k\) marks are in different groups and different rows. We require \(1\le H\le4k+a-k-1,\ 1\le q\le\lceil(E-kH)/u\rceil\le k\).

Apply the general ordered-pair differential test proved in MARKED_FAN §1 from MARKED §2, not the ten-row numerical conclusion. In every group of type \((n,H',s')\) take \(an-H'-s'\) unmarked radial products and the indicated coordinate mark if present. Their independence including the mark and the private-cell kernel dimension \(kn-H'+s'(a-k-1)\) are verified. On each ordered pair of groups the script tests zero nullity of precisely the remaining dual differential equations of MARKED_FAN §1, using the same products for a self pair. It checks every distinct pair of present types, the self test for each type, and also two distinct groups of the same type whenever that type has multiplicity at least two. Marked rows can be permuted to rows zero and one, or both zero in a self test. This relabeling and permutation of equal-type groups make the finite certificates sufficient for every required actual pair.

The certificate rows use seeds \(1,\ldots,4\) with the first success retained. All ranks are exact modulo 1009. Nonzero pivot minors lift to characteristic zero, including the charts used for taking kernels. The nonempty opens for all required ordered group pairs pull back by coordinate projections to nonempty opens of a common irreducible product of group data, hence intersect. This is the simultaneous differential statement of MARKED_FAN, not a claim that independently chosen local ranks automatically produce a critical tangent sum. The dominant record together with the incidence exclusion of §2 is what proves that sum has full rank.

## 4. Reproduction and scope

Run with Node.js (no packages):
~~~sh
node upper47.mjs > out
cmp upper47.log out
node upper47.mjs --manifest | sha256sum
node upper47.mjs --certificates | sha256sum
~~~
Both digests are in the log. The manifest consists of comma-separated \(a,b,E,l,h,x,\mathrm{method},k',p'\), one LF-terminated row per nonempty interval in increasing \(a,b,E\) order. Here \(k'\) records \(m\) for concentration, \(k\) for higher and marked, and \(p'\) records \(H\) for marked; unused fields are zero. The first passing \(t\) in the core loop is determined by these data. The marked log additionally gives \(a,b,E,x,k,H,q,v\). The certificates list source and target types after \(a,k\), then same-group flag, seed, columns, rows, nullity, ordered numerically by the first nine entries. The expressions in pair() reconstruct all entries; the seed is reset for each test.

All the scalar integer operations in this finite box are exact in binary64. For example \(a\le47,\ b\le187,\ L\le232,\ r,c,E<9000\); the displayed cleared products, quadratic tests and all integer division numerators are below \(2^{50}\) in absolute value (in the selected test \(H_*<E,\ e\le E L+1\), and the product test is evaluated only for \(e<a\)). Nonintegral rational quotients cannot round across an integer: their distance from one is at least the reciprocal of the positive divisor, larger than the rounding error. In pair() the generator product is below \(2^{47}\); each elimination row gets at most 1050 additions of products of residues before a normalized pivot, so even the multiplication by a pivot inverse stays below \(2^{41}\). Dot products use reduced entries and fewer than 5000 terms. No approximate matrix rank is used.

**C.** Exactly 1,699,694 intervals account for 3,108,036 triples with \(E>3b\). The gates count 347,691 positive, 53,126 divisible, 2,908 entirely reduced, 766,540 concentration, 491,688 higher, 37,694 contact and 47 marked intervals. There are 5,448 triples in stripped tails, accounted for separately from the prefix counts. The 47 marked intervals use 117 distinct ordered systems, at most 432 columns, all of nullity zero.

Every branch thus establishes actual critical tangent rank. A nonzero maximal minor is an integer polynomial of degree at most \(2abc\); successive coordinate interpolation gives a nonzero value on \(\{0,\ldots,2abc\}\). **O.** This finite upper-complement theorem alone makes no assertion on other dimensions or official proof-checker acceptance.
```

### UPPER47-FINITE/math/MARKED.md

```markdown
# A marked interpolation block and arbitrary ordinary heights

**M.** This is a full-record dominance theorem, not a count of abstract tangent planes. It replaces the private-slot budget of HIGHER by two explicit packing inequalities in a different specialization. Work over $\mathbb C$.

## 1. Statement

Let $3\le k<a\le b$, $L=a+b-2$, $L<E<ab$, $f=E-L$. Pick $k\le M<b$ and set
$$
 B=b-M,\quad t=a+M-2,\quad s=a-k,\quad
 q_0=1+\lfloor f/B\rfloor,\qquad h=1+\lceil f/B\rceil.
$$
Suppose $h-1\le k$ and
$$
 \begin{split}
  (k-q_0)(h-1)&\le a-1,\\
  aM-t-k&\le \left\lfloor\frac{ks}{h-1}\right\rfloor+
       (M-k)\left(s+\left\lfloor\frac{a-1}{h-1}\right\rfloor\right).       \tag{1}
 \end{split}
$$
Then the joint $k$-mark record of SECOND §1 is dominant, with all crossed cells fixed by domain reparametrization. In particular the scalar defect tests of HIGHER §§1–2 apply without needing the reserve hypothesis of HIGHER §3. When $h=2$, (1) reduces simply to
$$
                   (a-k)M\ \ge\ (k-1)(a-2).
$$
There is no integrality, equal-height or slot-allocation hypothesis on the remaining $B$ columns.

Recall the setup. Fix the $k$ products $e_i\otimes e_i$ of the ordered bases of $X=\mathbb C^a$ and $Y=\mathbb C^b$. The domain $\mathcal D$ is the span of the coordinate cells in the first $k$ rows or columns, excluding the $k$ marked diagonals. Its subdomain $\mathcal D_i$ is the $i$th row and column without their common diagonal. Cells $(i,u)$ with $i,u\le k,\ i\ne u$ are crossed, and the others are private to their respective $\mathcal D_i$ or $\mathcal D_u$. The claim concerns the restrictions to $\mathcal D$ of actual quotients $\Phi:X\otimes Y\to V$ of dimension $E$ by independent lists of $ab-E$ rank-one products including the marks. We allow all quotient bases and all invertible changes on $\mathcal D$ preserving each $\mathcal D_i$ and fixing the crossed cells. The resulting maps are dense in $\operatorname{Hom}(\mathcal D,V)$.

## 2. A differential test

The following is the joint-domain form of the argument of POLES §1; fixed marks are not varied. Vary the remaining ordered products freely, the quotient basis and the allowed domain changes, at a point with independent products. If the differential is not onto, there is a nonzero cotangent annihilator $T:V\to\mathcal D$. Extend the codomain by the coordinate inclusion $\mathcal D\hookrightarrow X\otimes Y$, and write $T_{iu}$ for each coefficient covector. The quotient basis variations give $\Phi T=0$. Thus $T$ is the sum of rank-one products tensored with unique covectors. The $k$ mark coefficients merely cancel the marked diagonal entries and are determined by the other coefficients. Write these other terms as $R_\nu\otimes\beta_\nu$, where $R_\nu=x_\nu\otimes y_\nu$ is a non-marked product.

Infinitesimal motion of one non-marked product, using $\dot\Phi R_\nu=-\Phi\dot R_\nu$, gives
$$
 \beta_\nu\Phi(X\otimes y_\nu)=0,\qquad
 \beta_\nu\Phi(x_\nu\otimes Y)=0.                           \tag{2}
$$
The domain restriction and the allowed change at any single private cell give
$$
 \begin{array}{ll}
 T_{iu}=0 &i,u>k,\\
 T_{iu}\Phi(\mathcal D_i)=0&i\le k<u,\\
 T_{iu}\Phi(\mathcal D_u)=0&u\le k<i.
 \end{array}                                               \tag{3}
$$
Indeed we may add to that private cell any vector of its subdomain, leaving all others fixed. At every cell in (3) the value is $\sum_\nu x_{\nu i}y_{\nu u}\beta_\nu$. There is no constraint of this type at a crossed cell. If (2)–(3) force all non-marked $\beta_\nu$ to vanish, the mark coefficients vanish as well. The differential is then surjective and the map dominant. All variations are in the original product and quotient bundle, not just within the specialization used next.

## 3. Block specialization and targets in the marked block

Use one marked group of $M$ columns containing the first $k$ and $B$ further singleton columns. Its quotient has dimension $t$, and a singleton has height $q_0$ or $h$ with sum of all singleton heights $B+f$. These integers exist by division with remainder; if $q_0=h$ all heights are equal. They lie between $1$ and $a$. The total dimension is $t+B+f=E$.

On the marked group take the marks and $aM-t-k$ general additional products supported in this group. For a general such list the kernel products are independent; the quotient sends the affine tangent of each of these products onto the full marked quotient. Indeed, for any one of the products, all the other product projections generically span the quotient by its tangent, of dimension $(a-1)(M-1)=aM-t-1$. To see this first with no fixed marks, take the chosen product at a coordinate cell and take all products on the opposite rectangle. This is an open rank test, and independence of the full list follows there as well. Intersect these nonempty opens over the list and the open of independent first and second factors of the first $k$ marks. A change of the two bases normalizes these marks without changing the tests. Thus they hold generically also with the specified marks. This argument includes the marked products themselves, so $\Phi(\mathcal D_i)$ contains the full marked quotient for every $i\le k$.

On each singleton take $a-q$ products with general first vectors and second vector that column, so its quotient is a general surjection $F:X\to\mathbb C^q$. Use the direct sum of all these quotient maps. The tests (2)–(3) split over ordered source and target groups, by the support of $y_\nu$ and the target component of $\beta_\nu$. In fact the second equation of (2) splits by test column, the first affects only the source group as target, and all subdomains are spanned by individual cells.

When source and target are both the marked group, (2) kills the covectors by the tangent property above. When the source is a singleton and target the marked group, the entire contribution to $T$ vanishes by (3): there are only unselected or private cells in this source column, and each private subdomain covers the marked quotient. Independence of the singleton products kills their covectors in this target. When both groups are the same singleton, the first equation of (2) gives the result since $F$ is onto.

## 4. A singleton target and separate source columns

Take a singleton target with map $F$, of height $q$. If $q=1$, the second equation of (2) already kills each covector from a different source, since $F x_\nu\ne0$ generally. Assume $q\ge2$. It suffices to establish each ordered-pair test on some specialization of its sources and target. These tests concern the rank of the linear system on the component covectors, a nonempty open once witnessed. The factors in different groups are independent parameters, and the product of the parameter spaces is irreducible. Thus the tests can be witnessed separately and all their opens, together with the independence and rank conditions of §3, intersect. In particular specializations for a rank test need not on their own obey the other opens.

For any source column $u>k$, use up to
$$
                 s+\left\lfloor\frac{a-1}{q-1}\right\rfloor                  \tag{4}
$$
products whose second vector is $e_u$. For each one the unknown $\beta_\nu$ kills $F x_\nu$. With no other products using this column the conditions (3) include
$$
 \sum_\nu x_{\nu i}\beta_\nu=0\quad(i>k),\qquad
 \sum_\nu x_{\nu i}\beta_\nu F e_i=0\quad(i\le k).              \tag{5}
$$
These force zero for general data. For the first $s$ products use the unselected coordinate vectors $e_i,\ i>k$. For the remaining products choose disjoint sets of $q-1$ indices from $2,\ldots,a$ and take as first vector the sum of the corresponding vectors plus $e_1$. For a selected index of the set, the scalar equation in (5) forces the associated extra covector to kill $F e_i$. For an unselected index use the vector equation in (5) paired with $F e_i$; the coordinate covector kills this by (2). Therefore the extra covector kills the $q-1$ images of its set and also $F e_1$ by (2). These $q$ vectors are independent for general $F$. The vector equations finish the coordinate covectors. Any shorter list follows by deleting products, i.e. restricting a full-column-rank system to fewer unknowns.

This suffices for any different singleton as source, since its count is at most $a-q_0$, which fits (4) by the first inequality of (1). Even if particular source vectors in the displayed test are dependent, the full-rank test is open in all the source vectors, and genuine independence is a simultaneous open since the actual singleton count is at most $a-1$.

## 5. Packing the marked source

The last case is a marked source and a singleton target. In each of its $M-k$ unselected columns we may use (4) exactly as before. For the selected columns jointly we can accommodate a further
$$
                      \left\lfloor\frac{ks}{q-1}\right\rfloor               \tag{6}
$$
products. Assign each of these products $q-1$ distinct selected columns, using consecutive entries of the cyclic list $1,\ldots,k,1,\ldots,k,\ldots$, never restarting the list between products. Each selected column occurs at most $s$ times, and within a product the assigned columns are distinct since $q-1\le k$. Let the second vector be the sum of the assigned column vectors and the first vector be general. For a selected column $u$ the private test in (3), using its row $u$ in the target, gives
$$
           \sum_{\nu:\,u\ \text{assigned}} x_{\nu i}\beta_\nu F e_u=0
                           \qquad(i>k).
$$
The unselected portions of these at most $s$ general first vectors are independent, so each corresponding $\beta_\nu$ kills $F e_u$. Together with $F x_\nu$ this yields $q$ independent vectors annihilated by the covector. Thus all covectors vanish. This packing does not interact with the separate unselected source columns because their second vectors are disjointly supported.

The second inequality of (1) guarantees enough total capacity even at $q=h$, and decreasing $q$ only increases the capacities. We may delete unused positions. Hence every ordered component test passes on a nonempty open, giving the claimed joint differential and dominance. The specialization has supplied only actual rank-one products. No inference from an abstract matching to genuine tangents is required.

**O.** Dominance here is an input to the charged incidence test. By itself it is not a proof for all critical dimensions.

```

### UPPER47-FINITE/math/MARKED_FAN.md

```markdown
# Separately marked groups: a direct upper-flank proof in ten rows

**M+C.** Let $a=10$, $b\ge65$, $L=b+8$, $b<c<(a-1)(b-1)$ and $c\ge2L-5$. The actual critical tangent rank is $abc$ and the bounded integer witness exists. This is an alternative proof if the ten-row projection argument is used elsewhere. Its record lemma is independent of any projection to a smaller quotient.

Inputs under Friedland/Workstreams/RECT-H3/2026-12-16 at e4a9da0519249347ba7059daf27d2121e06b2634: first-gap-and-widthfree-third/{MARKED,THIRD}.md and five-rows-and-third-width/HIGHER.md, with their dependencies. Use their notation $E=ab-\lceil abc/(L+c)\rceil,\ Q=E/L,\ u=Q-1,\ U=L/(c-L)$.

## 1. Record lemma

For $a=10$, $k=6$, $b\ge24$ and
$$
                  3b+18\le E\le 7b/2+6
$$
the full-domain joint record of MARKED §1 is dominant.

Use disjoint groups of columns, of types $(n,H,s)$ (width, quotient dimension, number of marks). Take six copies of $(4,15,1)$ and $E-3b-18$ copies of $(2,7,0)$, filling remaining columns with $(1,3,0)$. These counts are nonnegative by the stated conditions and have total quotient dimension $E$. Each mark is on its own first-axis coordinate among the first six and the first column of its group. Take $an-H-s$ generic additional radial products independently inside each group. Their group quotients, including the marks in their kernels, are in direct sum. Vary the unmarked products in the entire ambient space, along with the quotient basis and the permitted domain changes fixing the crosses.

For clarity the exact test for this more general grouping is given here. Use MARKED §2, its equations (2)–(3). They split into ordered group pairs because the source second factors have disjoint supports and the target is a direct sum of quotient spaces, with each marked domain spanned by coordinate cells. A source of type $(n,H,s)$ has matrix $A$ with rows its non-mark products, and a target of type $(m,G,t)$ has quotient matrix $F$ (rows forming a basis of the nullspace of all its product rows including its mark if present). Write $\beta_\nu$ for the $G$-coordinate covector of source product $x_\nu\otimes y_\nu$ in this target. Define
$$
 T_{iu}=\sum_\nu A_{\nu,(i,u)}\beta_\nu,\qquad
 V_v=F(e_v\otimes Y_{\rm target})+
    \begin{cases}
     F(X\otimes y_{\rm mark})&\text{if the target contains mark }v,\\
     0&\text{otherwise}.
    \end{cases}
$$
For each unmarked source column $u$, impose $T_{iu}=0$ for $i>k$ and $T_{iu}V_i=0$ for $i\le k$. For a marked source column $u$ with mark $v$, impose $T_{iu}V_v=0$ for $i>k$; there is no condition on a crossed cell. The marked diagonal covectors are determined by cancellation, as in MARKED. Also impose $\beta_\nu F(x_\nu\otimes Y_{\rm target})=0$ for each $\nu$, and $\beta_\nu F(X\otimes y_\nu)=0$ only if source and target are the same group. Distinct marked groups use different mark rows, equivalent to rows 1 and 2 by relabeling.

**C.** The companion marked_fan.mjs uses arithmetic modulo 1009. It checks independence of products in each source and target including marks, writes $J$ for a row basis of the kernel of the transpose of $A$ restricted to the cells with vector equations, and checks its row count $kn-H+s(a-k-1)$. Thus $\beta=J^\mathsf{T}Z$. The remaining equations have full column rank in $Z$ in all twelve systems (nine ordered pairs of distinct groups, three self tests). Run `node marked_fan.mjs > out; cmp out marked_fan.log`. Output columns are $a,k,n,H,s,m,G,t$, same-group flag, seed, column and row counts, nullity. Every seed is 1; the script gives all products explicitly by a linear congruence. Its largest generator product is below $2^{47}$; other arithmetic uses reduced entries with fewer than 2000 summands per dot product, all exact in binary64. The peak system has 180 columns.

Nonsingular pivot charts and minors lift from these integer data to characteristic zero. For every fixed finite number of groups the individual nonempty opens intersect in the irreducible product of their parameter spaces. The self test uses the same data in the source and target, not two samples. This gives a surjective differential of the full-domain map by MARKED §2 and proves the lemma.

## 2. Application

Take $E>3b$ by THIRD. We have $1.67<u\le7/3,\ U\le1+5/(L-5)<1.074$ and $E\le10bL/(3L-5)<7b/2+6$. For $E\ge3b+18$ use the lemma with $k=6$. For $E\le3b+17$ use $k=5$ and HIGHER §3 with reserve zero: $h=4,\ p_0=7,\ T=\lfloor(b-5)/4\rfloor\ge15$, so $(a-p_0)T\ge45$. In this latter case $Q\le3-7/L$ and $U\le1+6/L$.

Now $E\le(k+1)(b-1)$ and $k\ge Q+1+\max(U,1/u)$ in both cases. For large contacts $u/U-1\ge .8(u-1)>(a+k-3)(u^2-1)/L$ using $13(10/3)/73<.8$. For $k=5$ the discounted count is at least $5\cdot57/61>4.5\ge Q^2/u$, using $2<Q<3$; for $k=6$ it is at least $5.5>10/3+1+1/1.67\ge Q^2/u$. Thus HIGHER §2 excludes both kinds of defect. This is the actual tangent-rank conclusion; interpolation on $\{0,\ldots,2abc\}$ of a nonzero integer maximal tangent minor of degree at most $2abc$ gives the bounded witness.
```

## 入力・検証の資料

### UPPER47-FINITE/evidence/nonself25.json

```json
{"S":[[[848,1,2,868,898,185,828,677,741,889,88,970,163,942,740,511,84,1000,270,701,393,201,746,932,288],[506]],[[263,69,308,291,107,961,314,345,500,78,405,422,494,230,615,352,5,310,802,304,91,926,262,976,836],[903]],[[848,472,262,969,97,661,36,189,982,769,508,965,942,388,1000,163,538,482,251,296,46,370,387,450,955],[271]],[[980,712,700,183,529,276,422,851,543,304,911,416,174,639,431,557,819,833,101,59,442,724,638,221,114],[234]],[[210,865,810,160,758,695,756,292,312,273,182,430,115,220,132,558,797,990,508,412,11,298,92,633,716],[771]],[[448,61,962,691,103,189,327,903,622,174,171,171,1008,122,260,466,841,547,504,834,270,442,260,761,757],[911]],[[521,797,921,254,544,974,876,407,270,399,881,954,576,564,138,937,987,484,382,388,354,829,507,219,365],[101]],[[110,763,539,898,841,602,782,51,165,25,3,215,864,537,460,624,508,866,999,981,415,859,750,979,464],[490]],[[843,782,827,953,135,264,517,178,703,820,872,23,434,333,198,286,235,4,259,320,294,666,459,98,748],[229]],[[1004,129,385,592,315,732,856,788,713,311,720,926,688,387,927,211,543,854,508,708,333,179,714,882,997],[727]],[[736,866,549,405,95,634,679,17,617,941,474,442,779,668,219,637,741,970,80,971,607,791,143,845,888],[425]],[[331,268,535,701,616,828,510,339,534,44,101,96,849,553,482,371,250,318,581,605,520,337,105,168,286],[958]],[[192,179,677,776,927,224,227,886,393,671,273,885,800,222,404,314,412,545,512,299,798,116,1006,951,176],[873]],[[966,868,598,51,122,785,414,482,791,422,99,153,453,251,184,285,849,241,626,581,328,289,553,2,762],[463]],[[998,366,859,838,633,390,943,795,242,324,919,486,890,112,630,57,225,433,968,573,810,137,271,347,745],[121]],[[384,681,761,770,487,448,337,1006,828,968,979,539,814,987,123,597,790,331,485,587,797,515,374,592,35],[811]],[[53,343,770,625,644,62,296,96,298,268,74,32,845,325,281,90,389,41,140,456,718,429,763,493,369],[482]],[[745,328,986,321,684,160,121,482,1008,614,892,142,755,442,915,151,257,267,789,248,984,958,956,532,493],[626]],[[306,350,931,878,154,34,425,82,475,857,642,631,335,309,92,986,320,241,917,585,1005,96,906,45,597],[455]],[[618,375,817,924,390,710,86,666,657,144,224,68,344,845,809,653,26,951,747,540,720,965,343,649,104],[285]],[[270,298,520,237,724,57,96,585,193,867,870,82,156,160,82,672,455,986,858,426,978,17,260,450,519],[831]],[[661,809,944,261,599,48,253,415,587,815,15,145,224,601,345,226,19,209,582,247,626,475,244,518,647],[871]],[[893,838,31,616,348,340,196,472,402,88,482,538,74,151,699,800,798,793,701,80,778,852,170,195,62],[839]],[[349,810,919,708,788,773,177,493,990,901,483,957,983,722,425,168,858,863,538,961,479,685,427,664,708],[808]]],"W":[[[817,866,655,298,549,275,26,550,378,796,679,914,146,58,754,188,713,69,262,414,788,975,315,445,776],[481]],[[813,592,81,452,698,695,944,932,813,309,797,645,104,724,670,893,470,27,647,678,294,590,477,589,653],[124]],[[403,432,493,140,407,845,132,481,382,7,914,749,442,214,719,8,829,59,242,703,365,964,727,491,243],[708]],[[321,236,16,494,284,811,156,432,373,856,935,377,64,480,323,833,145,653,592,444,367,293,902,808,687],[373]],[[567,330,446,116,229,799,389,702,69,830,83,772,133,734,718,976,862,356,129,333,590,821,527,32,634],[478]],[[964,216,434,688,248,279,341,876,172,336,522,115,362,506,679,409,486,679,658,465,73,380,411,670,500],[116]],[[969,338,266,429,378,209,87,709,63,378,275,19,766,651,691,704,927,840,652,501,480,691,561,460,674],[390]],[[126,902,867,1008,134,1007,263,45,1004,646,334,898,74,679,515,257,842,306,30,770,97,225,378,414,20],[128]],[[276,808,200,563,60,256,672,343,308,752,700,270,726,768,408,28,77,919,188,944,894,349,499,353,338],[715]],[[43,31,843,811,181,364,254,365,586,695,449,420,698,84,733,665,244,638,287,265,945,264,922,661,956],[197]],[[508,619,956,812,495,151,905,347,821,629,268,349,261,440,534,751,288,754,144,574,667,89,792,912,860],[76]],[[971,301,476,690,333,483,424,167,146,333,982,92,415,163,229,51,747,180,737,91,512,88,968,994,933],[809]],[[771,831,304,343,888,553,412,641,24,225,186,932,521,736,637,84,791,199,226,791,823,610,677,138,545],[854]],[[713,483,924,168,753,521,230,468,263,975,941,290,101,425,898,39,97,891,188,535,646,241,752,499,651],[382]],[[476,201,465,124,370,394,904,28,973,888,642,303,798,931,47,335,367,968,109,145,12,835,620,522,440],[459]],[[181,357,328,97,194,918,335,204,570,75,861,58,742,746,1002,756,216,929,875,422,970,946,195,245,134],[538]],[[197,50,504,305,380,727,444,96,19,350,309,868,799,178,181,748,187,845,760,753,286,19,498,273,170],[638]],[[243,29,149,433,359,300,526,775,493,815,588,254,383,814,705,905,282,103,796,29,240,792,310,615,300],[48]],[[928,475,352,808,30,90,823,883,155,789,96,1006,974,647,93,6,360,321,527,704,677,819,636,515,544],[829]],[[983,577,131,130,424,163,134,226,435,590,442,1,808,432,26,728,164,568,611,183,734,835,636,974,574],[367]],[[981,954,950,690,736,44,104,361,605,497,740,278,528,85,264,859,450,27,604,966,76,814,798,711,464],[812]],[[188,941,851,273,5,113,751,195,910,977,915,625,1007,191,453,690,510,231,699,33,352,56,922,119,379],[27]],[[604,301,638,701,455,787,371,518,322,927,7,50,696,451,896,971,147,435,523,913,208,213,444,6,641],[461]]],"A":[[263,506,3,293,338,782,233,511,607,829,132,446,749,404,101,262,126,491,405,547,85,806,110,389,432],[374,758,649,433,766,43,13,763,477,813,457,673,104,845,395,21,479,437,753,64,444,726,480,471,176],[765,778,372,259,53,538,675,769,755,545,444,184,5,212,588,786,502,461,418,505,358,379,950,870,501],[277,123,342,444,688,8,875,361,937,506,275,480,356,194,963,177,945,185,427,689,510,913,969,255,442],[470,975,948,262,207,66,683,125,410,611,71,578,882,108,872,384,6,486,176,826,409,715,302,696,113],[492,76,570,894,1005,649,242,298,593,101,395,395,98,152,754,746,320,880,49,1006,783,71,754,88,480],[153,786,193,429,458,501,693,747,27,948,189,499,663,460,821,800,805,452,240,846,439,991,757,930,541],[423,540,761,96,418,352,769,774,130,142,461,414,589,790,393,33,706,560,145,406,541,157,224,435,335],[328,485,700,293,645,925,340,402,556,106,915,222,504,582,946,918,338,916,789,632,732,155,175,244,771],[401,955,402,550,971,421,768,773,734,81,778,199,721,847,926,29,242,323,22,126,940,981,452,499,357],[10,774,246,595,15,47,1,162,894,361,659,176,123,371,247,313,117,578,703,1003,680,178,235,930,34],[272,458,967,573,872,150,224,873,9,783,903,149,88,49,643,250,367,935,639,424,723,975,699,513,549],[122,881,756,409,53,815,407,584,29,563,205,720,172,78,551,683,472,546,998,705,444,368,408,825,280],[271,302,408,406,991,215,981,177,975,649,432,209,876,178,436,785,586,593,255,609,514,619,762,926,665],[687,899,12,498,918,776,86,340,21,862,209,284,736,435,555,843,991,934,84,721,137,433,503,618,344],[652,368,672,908,438,88,877,594,523,46,895,232,268,320,871,856,984,47,834,818,607,948,614,837,133],[321,859,837,568,645,623,403,867,358,24,353,289,663,255,236,1002,833,591,886,839,998,942,490,511,274],[212,501,737,155,368,269,71,41,383,944,415,100,418,226,687,689,451,657,513,871,494,362,119,62,873],[997,837,834,935,449,335,656,986,199,461,509,549,66,344,491,634,304,683,518,808,198,293,558,295,214],[564,930,775,1000,160,550,294,118,580,680,273,209,167,683,513,449,347,623,1005,532,373,577,891,318,379],[372,433,268,192,280,953,65,806,961,51,526,539,484,781,539,455,739,58,644,856,473,1,134,620,446],[601,357,898,306,76,439,401,243,723,538,957,170,367,809,822,91,405,419,404,220,386,35,634,155,515],[549,818,784,216,371,722,986,480,272,175,798,359,537,564,232,215,555,396,901,526,928,456,361,147,559],[481,648,937,970,25,13,747,798,792,519,790,362,181,174,340,538,81,85,834,567,585,548,947,733,970]],"D":[[476,838,247,60,720,96,398,192,198,465,692,719,605,655,443,627,902,901,906,361,653,799,165,137,935],[921,760,963,553,787,415,12,542,921,983,955,269,788,984,342,751,767,321,517,325,132,512,626,388,252],[786,129,939,238,591,932,628,515,44,920,343,567,146,162,516,619,703,403,815,287,116,428,126,532,514],[671,245,923,624,996,812,675,705,896,444,650,370,665,447,408,946,608,400,854,136,676,317,449,702,974],[614,336,289,962,490,520,286,568,694,203,323,731,7,729,144,370,364,656,113,761,509,946,665,161,352],[834,840,903,97,516,76,205,716,781,634,12,223,623,174,62,21,881,62,653,463,396,693,253,27,487],[544,650,822,825,106,790,633,44,354,106,296,347,76,631,87,112,308,684,12,653,535,87,846,807,520],[993,430,995,881,1008,753,367,715,369,959,374,927,391,138,335,608,822,826,813,687,308,548,961,524,542],[585,572,731,963,522,411,196,58,258,892,36,331,464,224,119,849,569,226,223,948,513,312,608,145,519],[399,53,595,345,342,69,597,266,416,700,670,2,282,404,114,844,645,570,35,746,509,549,14,56,658],[266,630,8,163,287,377,168,138,847,381,188,290,665,143,224,572,699,800,854,237,242,710,661,700,784],[537,340,655,233,1003,264,965,906,61,1003,355,771,747,697,614,899,941,324,923,971,518,562,128,982,65],[566,347,303,312,593,50,716,536,316,440,431,836,974,946,147,97,493,434,285,493,578,296,1,808,281],[945,868,827,609,81,249,77,183,575,129,258,799,240,910,985,772,730,329,177,552,576,243,708,926,468],[540,440,536,412,318,235,237,744,629,965,50,844,15,522,384,397,959,352,590,970,463,854,42,465,160],[514,356,898,727,445,483,628,780,933,999,87,934,641,775,270,101,173,347,556,11,207,412,983,640,453],[570,621,690,862,280,695,752,708,14,311,387,852,217,556,452,976,244,304,560,130,848,14,898,626,497],[565,383,89,604,79,274,23,876,457,778,981,84,222,730,543,53,419,908,875,383,421,683,754,259,274],[454,265,207,865,654,953,183,482,352,249,882,540,246,584,413,938,785,742,995,414,229,903,546,128,962],[548,878,654,287,222,290,746,204,223,604,774,367,899,131,461,800,657,602,239,567,984,718,333,272,786],[471,745,524,285,304,413,701,522,886,973,525,729,920,408,460,289,142,735,74,399,163,73,198,184,411],[31,182,779,308,135,24,97,220,354,145,489,731,955,112,123,468,653,183,711,891,423,503,678,186,143],[969,528,499,281,892,576,510,674,119,540,200,852,1003,57,375,644,164,753,961,140,33,320,866,748,873]],"J":[[489,686,353,811,494,223,129,555,32,57,203,691,172,728,72,337,928,721,836,341,1,0,0,0],[140,46,458,640,279,834,924,19,1000,921,794,73,565,317,651,87,115,918,588,581,0,1,0,0],[403,484,127,170,115,707,575,788,720,910,230,525,339,824,625,664,550,64,598,330,0,0,1,0],[498,32,371,96,0,726,11,611,562,521,778,394,258,569,896,998,43,546,238,259,0,0,0,1]],"F":[[350,376,753,133,66,783,412,197,806,828,650,849,350,16,207,904,651,80,160,50,893,764,418,1,0],[68,730,110,374,593,920,831,454,531,651,165,564,884,457,604,435,927,307,924,601,453,973,746,0,1]],"eq":[[880,606,384,613,327,388,11,840],[162,613,458,450,432,962,187,664],[437,142,264,633,646,517,465,255],[172,802,504,27,260,86,681,559],[167,329,31,339,237,769,0,0],[220,820,221,732,883,998,490,267],[911,356,2,837,580,570,985,46],[867,21,526,917,42,8,240,334],[832,592,775,338,558,203,486,307],[638,785,856,98,963,867,344,360],[637,612,56,331,339,256,980,243],[118,838,690,163,719,882,628,783],[953,558,520,296,312,783,925,837],[653,836,793,802,473,159,825,160],[1,945,976,94,331,5,573,661],[540,678,849,696,43,267,171,921],[745,299,898,871,522,349,327,352],[867,938,831,920,480,240,59,534],[946,399,984,831,836,423,110,985],[502,634,950,231,616,581,618,881],[157,805,0,0,0,0,0,0],[0,0,935,359,0,0,0,0],[0,0,0,0,72,611,0,0],[0,0,0,0,0,0,821,965],[805,560,746,168,268,669,396,100],[692,678,258,941,791,253,681,501],[797,501,522,832,909,579,105,956],[792,505,318,348,433,550,258,111],[651,850,611,246,18,70,505,58]],"defect":0}
```

### UPPER47-FINITE/evidence/extract-nonself.mjs

```javascript
const P=1009,mod=x=>(x%P+P)%P;
const vec=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const dot=(a,b)=>mod(a.reduce((v,x,i)=>v+x*b[i],0));
const tr=A=>vec(A[0].length,i=>A.map(r=>r[i]));
const kron=(a,b)=>a.flatMap(x=>b.map(y=>mod(x*y)));
function inv(x){let y=1;for(let j=P-2;j;j>>=1,x=x*x%P)if(j&1)y=y*x%P;return y;}
function ker(A){
  A=A.map(x=>new Float64Array(x));
  let m=A.length,n=A[0].length,J=[],K=[];
  if(n>1050)throw Error("matrix too wide");
  for(let j=0;j<n;j++){
    const i=J.length; let u=i; while(u<m&&!mod(A[u][j])) u++;
    if(u==m){K.push(j);continue;}
    [A[i],A[u]]=[A[u],A[i]];
    const r=A[i], t=inv(mod(r[j]));
    for(let l=0;l<j;l++)r[l]=mod(r[l]);
    for(let l=j;l<n;l++)r[l]=r[l]*t%P;
    for(let v=i+1;v<m;v++)if(mod(A[v][j])){
      const s=A[v],c=P-mod(s[j]);for(let l=j;l<n;l++)s[l]+=c*r[l];
    }
    J.push(j);
  }
  return K.map(j=>{
    let x=Array(n).fill(0);x[j]=1;
    for(let i=J.length-1;i>=0;i--)x[J[i]]=mod(-dot(A[i],x));
    return x;
  });
}
function pair(p,k,n,H,s,m,G,t,same,seed){
 let z=seed;const rnd=()=> (z=z*48271%2147483647)%P;
 const unit=(d,i)=>vec(d,u=>+(i==u));
 const group=(d,h,r)=>vec(p*d-h-r,()=>[vec(p,rnd),vec(d,rnd)]);
 // Mark in source has row index 0; if a different group is marked its row index is 1.
 const a=0,c=same?0:1;
 const S=group(n,H,s), W=same?S:group(m,G,t);
 const A=S.map(([x,y])=>kron(x,y)),D=W.map(([x,y])=>kron(x,y));
 const R=A.slice();if(s)R.push(kron(unit(p,a),unit(n,0)));if(t)D.push(kron(unit(p,c),unit(m,0)));
 const F=ker(D);if(F.length!=G||ker(R).length!=H)return;
 const J=ker(tr(A.map(r=>r.map((x,i)=>(i>=k*n&&i%n>=s)?x:null).filter(x=>x!=null))));
 const d=k*n-H+s*(p-k-1);if(J.length!=d)return;
 if(!d)return [0,0,0];
 const b=tr(J),eq=[];
 for(let l=0;l<S.length;l++){
   const [x,y]=S[l];
   for(let j=0;j<m;j++)eq.push(kron(b[l],F.map(r=>dot(x,vec(p,i=>r[i*m+j])))));
   if(same)for(let i=0;i<p;i++)eq.push(kron(b[l],F.map(r=>dot(y,r.slice(i*m,(i+1)*m)))));
 }
 function domain(i,u,v){
   const coeff=J.map(row=>dot(row,A.map(q=>q[i*n+u])));
   for(let j=0;j<m;j++)eq.push(kron(coeff,F.map(r=>r[v*m+j])));
   if(t&&v==c)for(let l=0;l<p;l++)if(l!=c)eq.push(kron(coeff,F.map(r=>r[l*m])));
 }
 for(let i=0;i<k;i++)for(let u=s;u<n;u++)domain(i,u,i);
 if(s)for(let i=k;i<p;i++)domain(i,0,a);
 const defect=ker(eq).length;
 return {S,W,A,D,J,F,eq,defect};
}


console.log(JSON.stringify(pair(25,5,1,1,0,1,2,0,0,1)));
```

### UPPER47-FINITE/evidence/upper47.mjs

```javascript
// Node.js, no external dependencies. See UPPER47.md.
import {createHash} from 'node:crypto';
function core(a,b,E,k){
 if(k>=a||b<=2*k-2)return ''; const B=b-k;
 for(let t=0;t<=a+k-2;t++){
  const H=E-t,h=Math.ceil(H/B),T=Math.floor(B/h);
  if(h<2||T<k)continue;
  const p=a-Math.ceil(((a-1)*k-t)/T);
  if(p<k||p>=a||(p-1)*k<t||p+k-1<t)continue;
  if(h+(h-1)*Math.max(0,k-h)<=p)return "higher";

 }
 return "";
}
function scalar(a,b,E,c,k){
 const L=a+b-2,f=E-L,D=c-L;
 return f>=L&&E<=(k+1)*(b-1)&&((k-1)*L-E)*D>=L*L
   &&k*(b-2*k+2)*L*f>=(b-k+1)*E*E
   &&f*D*L-L*L*L>=(a+k-3)*(f*f-L*L);
}
function integer(a,b,E,c,k){
 const r=a*b-E,L=a+b-2,D=c-L,f=E-L,K=Math.ceil(E/(b-1));
 for(let w=1;w<L;w++){
   const B=L-w;
   let lo=Math.max(1,Math.ceil(((r-E-D)*w+1)/(c-w)),
       B<=b+1-K?Math.ceil(((r-E-B)*w+1)/D)-w:0),hi=f;
   if(lo>hi)continue;
   const A=1+(r-c)*w,T=L-w, ell=Math.min(k,1+Math.floor(w/2));
   let t=2;while(t<a&&t*(L-t+1)<E)t++;
   for(let g=lo;g<=hi;g++){
    let p=w+g,Z=Math.min(g-Math.ceil(g/(t-1)),Math.max(0,E-2*(L-1)));
    let loss=Math.min(k*(k-1)*Z,(k*(k-1)-ell*(ell-1))*p);
    if(k*B*g-loss+Math.max(0,A-c*g)<=p*(E-p))return false;
   }
 }
 return true;
}

function cheap(a,b,E,lo,hi,s){
 for(let k=3;k<=Math.min(a-1,16);k++)
  if(scalar(a,b,E,lo,k)&&core(a,b,E,k))return k;
 return 0;
}
function concentration(a,b,E,c,s){
 if(s<4)return 0;
 const L=a+b-2,W=s*(s-1),Y=E-s*L,kp=Y+W,r=a*b-E;
 if(!(Y>0&&Y<L-s*(s+1)&&c>L&&2*kp<c))return 0;
 const v=Math.ceil(c*Y/L),x=v*L-c*Y;
 if(!(0<=x&&x<L&&v<=r-s*c))throw Error('budget');
 for(let m=1;m<=s+1;m++){
   let h=Math.ceil(v/m),last=v-m*(h-1),K=Math.ceil(m*L/kp),K0=Math.ceil((last*L-x)/kp);
   if((h-1)*K+K0>c)continue;
   let N=r-K*s-m-kp-3;
   if(6*K+2*Math.floor(kp/2)+1>=c)continue;
   if(a<3*s+m||kp*s+9>(a-s-m)*(b-s-m))continue;
   if(N<4*a-6||N<=m*L+2*a*K+b)continue;
   if(2*s*(L-2*s+1)-E<=(K-2)*kp+K)continue;
   return m;
 }
 return 0;
}
function submax(a,b,r){
 let e=0;
 while(e+1<a&&(e+1)*(a+b-e-1)<=r)e++;
 return e;
}
function armbound(a,b,E,H,m){ // first projection rank lower bound
 const B=b-1;
 let d=Math.ceil(E/(2*B)),k=Math.floor(a/d);
 if(k<2||Math.floor(E/d)<=B)return Math.max(0,m-B);
 let q=Math.floor(E/d),z=E-q*d;
 function hmin(M,u,k){
  let p=u+k*M, q=k*M*(u-B+M);
  let h=Math.ceil((p-Math.sqrt(p*p-4*q))/2);
  if(!Number.isSafeInteger(h)||h<0||h>u||h*h-p*h+q>0||(h-1)*(h-1)-p*(h-1)+q<=0)throw Error("root");
  return h;
 }
 let lo=0,hi=Math.min(m,B),best=0;
 while(lo<=hi){
  let M=(lo+hi)>>1;
  let l=a-d*k;let t=(d-z)*hmin(M,q,k)+(z?hmin(M,q+1,k)*z:0);
  if(l>0) {
   let extra=hmin(M,q,k+1)-hmin(M,q,k),more=z?hmin(M,q+1,k+1)-hmin(M,q+1,k):0;
   t+=more>=extra?more*Math.min(l,z)+extra*Math.max(l-z,0):extra*Math.min(l,d-z)+more*Math.max(l-d+z,0);
  }
  if(t<=H){best=M;lo=M+1}else hi=M-1;
 }
 return m-best;
}
function contact(a,b,E,c){
 const r=a*b-E,L=a+b-2,D=c-L,sig=r*L-c*E,A=a-1,B=b-1,K=Math.ceil(E/B);
 const emax=submax(A,B,r-1);
 if(!(r>=(2*L)&&E>3*b&&D>0&&sig>=0&&sig<L+c))throw Error('contact input');
 for(let m=1;m<L;m++){
  let w=L-m,del=Math.max(0,Math.min(m,B)+K-2-B);
  let H=Math.min(E-1,Math.floor((r*m-1-sig-(m-del)*(E-w))/(D+del)));
  let g=Math.max(1,E-H-w);
  if(H<m)continue;
  let e=Math.floor(H*w/g)+1, s=Math.ceil((H+e)/m);
  if(s<=a&&e<a&&e*(a+b-e)<=r-s&&Math.ceil((H+e)/s)<=b-s)continue;
  let n1=armbound(a,b,E,H,m),n2=armbound(b,a,E,H,m);
  if(n1>A||n2>B)continue;
  let t=Math.min(m,Math.ceil(emax*g/(L-m))-1);
  function rank(t,x,y){
    let i=Math.min(t,x),j=Math.min(t,y),u=i+j-t;
    return i*j-u*(u-1)/2;
  }
  if(t>0){
   let T= n1+n2<m?Math.min(rank(t,n1,m-n1),rank(t,m-n2,n2)):rank(t,n1,n2);
   let e1=Math.floor(t*(L-m)/g)+1;
   if(e1<=emax&&e1<=T-H+m)continue;
  }
  return false;
 }
 return true;
}
// Explicit core witnesses. Node.js, no packages. Mod 1009.
const P=1009,mod=x=>(x%P+P)%P;
const vec=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const dot=(a,b)=>mod(a.reduce((v,x,i)=>v+x*b[i],0));
const tr=A=>vec(A[0].length,i=>A.map(r=>r[i]));
const kron=(a,b)=>a.flatMap(x=>b.map(y=>mod(x*y)));
function inv(x){let y=1;for(let j=P-2;j;j>>=1,x=x*x%P)if(j&1)y=y*x%P;return y;}
function ker(A){
  A=A.map(x=>new Float64Array(x));
  let m=A.length,n=A[0].length,J=[],K=[];
  if(n>1050)throw Error("matrix too wide");
  for(let j=0;j<n;j++){
    const i=J.length; let u=i; while(u<m&&!mod(A[u][j])) u++;
    if(u==m){K.push(j);continue;}
    [A[i],A[u]]=[A[u],A[i]];
    const r=A[i], t=inv(mod(r[j]));
    for(let l=0;l<j;l++)r[l]=mod(r[l]);
    for(let l=j;l<n;l++)r[l]=r[l]*t%P;
    for(let v=i+1;v<m;v++)if(mod(A[v][j])){
      const s=A[v],c=P-mod(s[j]);for(let l=j;l<n;l++)s[l]+=c*r[l];
    }
    J.push(j);
  }
  return K.map(j=>{
    let x=Array(n).fill(0);x[j]=1;
    for(let i=J.length-1;i>=0;i--)x[J[i]]=mod(-dot(A[i],x));
    return x;
  });
}
function pair(p,k,n,H,s,m,G,t,same,seed){
 let z=seed;const rnd=()=> (z=z*48271%2147483647)%P;
 const unit=(d,i)=>vec(d,u=>+(i==u));
 const group=(d,h,r)=>vec(p*d-h-r,()=>[vec(p,rnd),vec(d,rnd)]);
 // Mark in source has row index 0; if a different group is marked its row index is 1.
 const a=0,c=same?0:1;
 const S=group(n,H,s), W=same?S:group(m,G,t);
 const A=S.map(([x,y])=>kron(x,y)),D=W.map(([x,y])=>kron(x,y));
 const R=A.slice();if(s)R.push(kron(unit(p,a),unit(n,0)));if(t)D.push(kron(unit(p,c),unit(m,0)));
 const F=ker(D);if(F.length!=G||ker(R).length!=H)return;
 const J=ker(tr(A.map(r=>r.map((x,i)=>(i>=k*n&&i%n>=s)?x:null).filter(x=>x!=null))));
 const d=k*n-H+s*(p-k-1);if(J.length!=d)return;
 if(!d)return [0,0,0];
 const b=tr(J),eq=[];
 for(let l=0;l<S.length;l++){
   const [x,y]=S[l];
   for(let j=0;j<m;j++)eq.push(kron(b[l],F.map(r=>dot(x,vec(p,i=>r[i*m+j])))));
   if(same)for(let i=0;i<p;i++)eq.push(kron(b[l],F.map(r=>dot(y,r.slice(i*m,(i+1)*m)))));
 }
 function domain(i,u,v){
   const coeff=J.map(row=>dot(row,A.map(q=>q[i*n+u])));
   for(let j=0;j<m;j++)eq.push(kron(coeff,F.map(r=>r[v*m+j])));
   if(t&&v==c)for(let l=0;l<p;l++)if(l!=c)eq.push(kron(coeff,F.map(r=>r[l*m])));
 }
 for(let i=0;i<k;i++)for(let u=s;u<n;u++)domain(i,u,i);
 if(s)for(let i=k;i<p;i++)domain(i,0,a);
 const defect=ker(eq).length;
 return [d*G,eq.length,defect];
}

const seen=new Map();
function witness(a,k,A,B,same){
 const z=[a,k,...A,...B,same], key=z.join(',');
 if(seen.has(key))return seen.get(key);
 for(let seed=1;seed<=4;seed++){
  const r=pair(...z,seed);
  if(r && r[2]===0){
   if(r[1]>=5000)throw Error('oversized');
   const row=[...z,seed,...r];seen.set(key,row);return row
  }
 }
 seen.set(key,null);return null;
}
const used=new Map(),marked=[];
function mark(a,b,E,hi,s){
 const k=s===1?5:6,n=4,u=b-n*k;
 if(k>=a||b<=2*k-2||u<1||a*b-E<2*(a+b-2)||!integer(a,b,E,hi,k))return false;
 for(let H=Math.floor((E-u)/k);H>0&&H*k+u*k>=E;H--){
  if(H>k*n+a-k-1)continue;
  let q=Math.floor((E-k*H)/u),v=E-k*H-q*u;
  if(v<0||v>=u||q<1||q+(v>0)>k)continue;
  let T=[[n,H,1,k],[1,q,0,u-v]];
  if(v)T.push([1,q+1,0,v]);
  let ok=true, rows=[];
  for(let x of T)for(let y of T)for(let same of x===y?(x[3]>1?[1,0]:[1]):[0]){
    if(!ok)break;
    const rec=witness(a,k,x.slice(0,3),y.slice(0,3),same);
    if(!rec)ok=false;else rows.push(rec);
  }
  if(ok){
    for(let z of rows)used.set(z.slice(0,9).join(','),z);
    marked.push([a,b,E,hi,k,H,q,v]);return [k,H];
  }
 }
 return false;
}

function gcd(a,b){return b?gcd(b,a%b):a}
const hash=createHash('sha256');
const counts={},summaries={};
const mode=process.argv[2]||'';
let intervals=0,triples=0,tails=0,alltriples=0;
function save(a,b,E,lo,top,hi,gate,k=0,p=0){
 let row=[a,b,E,lo,top,hi,gate,k,p].join(',')+'\n';
 hash.update(row);
 if(mode==='--manifest')process.stdout.write(row);
 intervals++;triples+=top-lo+1;tails+=top-hi;
 const v=(counts[gate]??=[0,0]);
 v[0]++;v[1]+=hi-lo+1;
 if(k){let label=gate+':'+k;summaries[label]=(summaries[label]||0)+1}
}
for(let a=25;a<=47;a++)for(let b=a;b<4*a;b++){
 const L=a+b-2,amax=(a-1)*(b-1)-1;
 alltriples+=Math.min(amax,Math.floor(a*b*L/(3*b+1))-L)-(2*L-5)+1;
 for(let E=3*b+1;E<=Math.floor(a*b*L/(3*L-5));E++){
   const r=a*b-E;
   const lo=Math.max(2*L-5,Math.floor((r-1)*L/(E+1))+1);
   const top=Math.min(amax,Math.floor(r*L/E));
   if(lo>top)continue;
   let hi=top,s=Math.floor(E/L);
   if((s+1)*(L-s)<=E || E===s*L){save(a,b,E,lo,top,hi,'positive');continue}
   if(r%a===0 || (!(a%2)&&r%(a/2)===0)){save(a,b,E,lo,top,hi,'divisible');continue}
   while(hi>=lo&&hi/gcd(r,hi)<=4)hi--;
   if(hi<lo){save(a,b,E,lo,top,hi,'tail-only');continue}
   const m=concentration(a,b,E,hi,s);
   if(m){save(a,b,E,lo,top,hi,'concentration',m);continue}
   const k=cheap(a,b,E,lo,hi,s);
   if(k){save(a,b,E,lo,top,hi,'higher',k);continue}
   if(contact(a,b,E,hi)){save(a,b,E,lo,top,hi,'contact');continue}
   const z=mark(a,b,E,hi,s);
   if(!z)throw Error('uncovered '+[a,b,E,lo,hi,s]);
   save(a,b,E,lo,top,hi,'marked',...z);
 }
}
if(alltriples!==triples||Object.values(counts).reduce((t,x)=>t+x[1],tails)!==triples)
 throw Error('bad census');
const certificates=Array.from(used.values()).sort((r,s)=>{
 for(let i=0;i<9;i++)if(r[i]!=s[i])return r[i]-s[i];return 0;
});
const fanText=certificates.map(r=>r.join(',')+'\n').join('');
if(mode==='--certificates')process.stdout.write(fanText);
if(!mode){
 console.log(JSON.stringify({intervals,triples,tails,counts,summaries}));
 console.log('manifest',hash.digest('hex'));
 console.log('marked',JSON.stringify(marked));
 console.log('systems',certificates.length,'peak columns',Math.max(...certificates.map(r=>r[10])),
   'peak rows',Math.max(...certificates.map(r=>r[11])),'max seed',Math.max(...certificates.map(r=>r[9])));
 console.log('certificates',createHash('sha256').update(fanText).digest('hex'));
 console.log('PASS: every interval covered');
}
```

## 検証と提出範囲
既存の研究用定義は変更しない。新規証明に sorry/admit/axiom/native_decide を使わず、独立チェックで許す公理は propext / Classical.choice / Quot.sound のみ。証明書生成や診断用外部計算は可だが、Lean の入力や当該計算結果を仮定にしない。既合格の依存を再実装しない。対象定理に `#print axioms` を付ける。第4版、担当と容量ゲート、公開研究ブランチの方針は維持。公式提出はしない。

復元する場合、同梱の manifest、toolchain とLake設定を配置してから以下を実行。下の順序一覧を BUILD-ORDER.txt とする。自分の新規ファイルは VendorUnit.lean として入力し、必要に応じてモジュール名を合わせる。Gemini がコード案を出すだけならコードブロックを読み、外部リポジトリを開く必要はない。

```bash
lake exe cache get
bash replay-capsule.sh BUILD-ORDER.txt VendorUnit
```

### lean-toolchain

```text
leanprover/lean4:v4.33.1
```

### lakefile.toml

```toml
name = "research_verification"
version = "0.1.0"
defaultTargets = ["ResearchVerification"]

[leanOptions]
autoImplicit = false

[[require]]
name = "formal_conjectures"
git = "https://github.com/google-deepmind/formal-conjectures"
rev = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"

[[lean_lib]]
name = "ResearchVerification"
```

### lake-manifest.json

```json
{
  "version": "1.2.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {
      "url": "https://github.com/google-deepmind/formal-conjectures",
      "type": "git",
      "subDir": null,
      "scope": "",
      "rev": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
      "name": "formal_conjectures",
      "manifestFile": "lake-manifest.json",
      "inputRev": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
      "inherited": false,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/mathlib4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "0df444a360eaa60ab8c11dca51a86af692955474",
      "name": "mathlib",
      "manifestFile": "lake-manifest.json",
      "inputRev": "v4.33.1",
      "inherited": true,
      "configFile": "lakefile.lean"
    },
    {
      "url": "https://github.com/leanprover-community/plausible",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
      "name": "plausible",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/LeanSearchClient",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
      "name": "LeanSearchClient",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/import-graph",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "16f02aa7642864af59f1ff0e384a015994db9118",
      "name": "importGraph",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/ProofWidgets4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
      "name": "proofwidgets",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.lean"
    },
    {
      "url": "https://github.com/leanprover-community/aesop",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
      "name": "aesop",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/quote4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "92c15be17b7caf78c2ad767ec40f89052d908d81",
      "name": "Qq",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/batteries",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
      "name": "batteries",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover/lean4-cli",
      "type": "git",
      "subDir": null,
      "scope": "leanprover",
      "rev": "6130a47896ce867c6a4a55373441e59e565bad0f",
      "name": "Cli",
      "manifestFile": "lake-manifest.json",
      "inputRev": "v4.33.0",
      "inherited": true,
      "configFile": "lakefile.toml"
    }
  ],
  "name": "research_verification",
  "lakeDir": ".lake",
  "fixedToolchain": false
}
```

### replay-capsule.sh

```bash
#!/usr/bin/env bash
# Usage: from one capsule directory, after installing the pinned Lean and lake dependencies:
#   bash ../replay-capsule.sh [BUILD-ORDER.txt]
#   bash ../replay-capsule.sh BUILD-ORDER.txt VendorUnit
# Never launch concurrent jobs against the same checkout or proof cache.
set -euo pipefail
order=${1:-BUILD-ORDER.txt}
cap=$(pwd -P)
mkdir -p obj logs
command -v lake >/dev/null
lake env lean --version
lake env bash -c '
  set -euo pipefail
  c=$1; order=$2; shift 2
  export LEAN_PATH="$c/obj:${LEAN_PATH:-}"
  check_module () {
    local m=$1 file="${1//.//}"
    [[ "$m" =~ ^[A-Za-z0-9_.]+$ ]]
    mkdir -p "$(dirname "$c/obj/$file.olean")"
    timeout 180 lean -j1 -M3350 -DwarningAsError=true       -R "$c/src" -o "$c/obj/$file.olean" "$c/src/$file.lean"       >"$c/logs/$m.strict.log" 2>&1 || { cat "$c/logs/$m.strict.log"; return 1; }
    ! grep -Eq "sorryAx|Lean.ofReduceBool" "$c/logs/$m.strict.log"
    timeout 180 leanchecker -v "$m" >"$c/logs/$m.kernel.log" 2>&1 ||
      { cat "$c/logs/$m.kernel.log"; return 1; }
    sha256sum "$c/src/$file.lean" "$c/obj/$file.olean" >"$c/logs/$m.pins"
    printf "strict + kernel: %s\n" "$m"
  }
  while IFS= read -r m; do
    [ -z "$m" ] || check_module "$m"
  done <"$order"
  for m in "$@"; do check_module "$m"; done
' _ "$cap" "$order" "${@:2}"
```


## 復元する既存Leanソース（全文）

非パッケージ依存を下記の順に復元します。Mathlib と依存パッケージは下の固定 Lake 環境を使用。

```text
Upper47Nonself12Data
Upper47Nonself12Rank
```

### RECT-H3-External-Kit.tar.gz!/UPPER47-FINITE/src/Upper47Nonself12Data.lean @ ca9ece560e2d774625be12b8a9508b658dd61c55

モジュール: `Upper47Nonself12Data`。復元先: `src/Upper47Nonself12Data.lean`。SHA-256: `f7e73e855027013c27ea339fbe1b7a343a3fbe94f7f7f9ff2d57f7d4cf90d711`。

```lean
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic

namespace RectangularH3.External.Upper47

def upper47Marked25Nonself12 : Matrix (Fin 29) (Fin 8) (ZMod 1009) :=
  ![
   ![880, 606, 384, 613, 327, 388, 11, 840],
   ![162, 613, 458, 450, 432, 962, 187, 664],
   ![437, 142, 264, 633, 646, 517, 465, 255],
   ![172, 802, 504, 27, 260, 86, 681, 559],
   ![167, 329, 31, 339, 237, 769, 0, 0],
   ![220, 820, 221, 732, 883, 998, 490, 267],
   ![911, 356, 2, 837, 580, 570, 985, 46],
   ![867, 21, 526, 917, 42, 8, 240, 334],
   ![832, 592, 775, 338, 558, 203, 486, 307],
   ![638, 785, 856, 98, 963, 867, 344, 360],
   ![637, 612, 56, 331, 339, 256, 980, 243],
   ![118, 838, 690, 163, 719, 882, 628, 783],
   ![953, 558, 520, 296, 312, 783, 925, 837],
   ![653, 836, 793, 802, 473, 159, 825, 160],
   ![1, 945, 976, 94, 331, 5, 573, 661],
   ![540, 678, 849, 696, 43, 267, 171, 921],
   ![745, 299, 898, 871, 522, 349, 327, 352],
   ![867, 938, 831, 920, 480, 240, 59, 534],
   ![946, 399, 984, 831, 836, 423, 110, 985],
   ![502, 634, 950, 231, 616, 581, 618, 881],
   ![157, 805, 0, 0, 0, 0, 0, 0],
   ![0, 0, 935, 359, 0, 0, 0, 0],
   ![0, 0, 0, 0, 72, 611, 0, 0],
   ![0, 0, 0, 0, 0, 0, 821, 965],
   ![805, 560, 746, 168, 268, 669, 396, 100],
   ![692, 678, 258, 941, 791, 253, 681, 501],
   ![797, 501, 522, 832, 909, 579, 105, 956],
   ![792, 505, 318, 348, 433, 550, 258, 111],
   ![651, 850, 611, 246, 18, 70, 505, 58]
  ]

-- Proposed external implementation target, not proven in this packet:
-- theorem upper47_marked_25_nonself12_full :
--     LinearMap.ker upper47Marked25Nonself12.mulVecLin = ⊥ := by
--   ...
#check upper47Marked25Nonself12
end RectangularH3.External.Upper47
```


### ExternalImplementation/Upper47Nonself12Rank.lean @ 40cd9ea582d80937db2431e4769d6981aaf41db1

モジュール: `Upper47Nonself12Rank`。復元先: `src/Upper47Nonself12Rank.lean`。SHA-256: `83f14145ba3fd55471aedac5280137af65907590994db39a874883a13d9a1252`。

```lean
import Upper47Nonself12Data
import Mathlib.Tactic.FinCases

namespace RectangularH3.External.Upper47
open Matrix
set_option maxRecDepth 3500
set_option maxHeartbeats 2200000

def first8 : Fin 8 → Fin 29 := Fin.castLE (by decide)

def markedLeftInv : Matrix (Fin 8) (Fin 8) (ZMod 1009) :=
  ![![313, 568, 786, 834, 181, 53, 10, 663],
    ![897, 398, 789, 761, 916, 992, 367, 106],
    ![972, 977, 428, 590, 705, 814, 355, 904],
    ![784, 323, 819, 393, 241, 917, 321, 682],
    ![347, 942, 722, 457, 62, 413, 764, 530],
    ![757, 755, 720, 953, 941, 796, 986, 684],
    ![230, 195, 944, 852, 667, 348, 491, 807],
    ![0, 55, 382, 911, 937, 374, 44, 35]]

theorem marked_left_inv :
    markedLeftInv * upper47Marked25Nonself12.submatrix first8 id = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem upper47_marked_25_nonself12_full :
    LinearMap.ker upper47Marked25Nonself12.mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro x y h
  change upper47Marked25Nonself12.mulVec x = upper47Marked25Nonself12.mulVec y at h
  have hs : (upper47Marked25Nonself12.submatrix first8 id).mulVec x =
      (upper47Marked25Nonself12.submatrix first8 id).mulVec y := by
    funext i
    exact congrFun h (first8 i)
  have h' := congrArg (fun v => markedLeftInv.mulVec v) hs
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, marked_left_inv,
    Matrix.one_mulVec, Matrix.one_mulVec] at h'
  exact h'

#print axioms upper47_marked_25_nonself12_full
end RectangularH3.External.Upper47
```
