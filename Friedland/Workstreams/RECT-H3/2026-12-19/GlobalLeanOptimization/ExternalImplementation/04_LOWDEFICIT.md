# LOWDEFICIT：長い軸の生存端点

本資料は長方形H3・第4版の非圧縮単体引継ぎです。

## 実装目標
固定の欠損 e について `LowDeficit127.NeedEndpoints` のうち各帯の実端点を供給する。分割は e≤2b と 2b<e≤3b。実定理型と端点式は付録 `LowDeficitLift127.lean` / `LowDeficitProjection127.lean` が正本。L+1以下は既存無条件。L+2…L+6は同一実出口のソースと検証範囲を照合しないまま飛ばさない。


```lean
import LowDeficitLift127
import BoundaryPlateau
#check @RectangularH3.LowDeficit127.live_iff
#check @RectangularH3.LowDeficit127.row3_of_actual_endpoints
#check @RectangularH3.LowDeficit127.row3_of_actual_witnesses
-- まず 2b < e 帯用の端点証人、次に他の帯と統合。
```
`live_iff` が端点の Strict と欠損を供給し、同階数の下向き投影で Goal に戻す。末端に別構成が要る場合は `NeedWitnesses` で d≥当該 c と d≤liveHi を守る。未照合箇所を新公理・追加仮定に移して完成としない。

## 数学・前提の供給元

### paper/Integrated/Third/ROW3.md

```markdown
# Row 3: exact low-defect handoff to strict rectangular H3

**Claim, using the fixed proof graph.** In a strict official format, after the preceding rows have not applied, \(a\ge13,\ c\ge L+5,\ E\le3b\) imply full critical tangent rank. This note integrates existing geometry and exact checks; it does not independently rederive every cited lemma or assert an official submission.

The domain is \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\), \(R=\lceil abc/(L+c)\rceil\), \(E=ab-R=\lfloor abL/(L+c)\rfloor\), \(f=E-L\), \(D=c-L\). Use [the ordered master at 27e4edf](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LargeAxis/Main/PROOF.ja.md), row 3, and [the original fixed 406860f dependency graph](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/DEPENDENCIES.md). Width-free THIRD is not THIRD_GAP, which has \(D=3\).

## 1. Disjoint dispatch

Run these cases in order. The output of each local theorem is the full rank of the literal tangent map at the given critical \(R\).

| Case | Conditions in this row | Fixed theorem |
|---|---|---|
| 3a | \(2E\le3b\) | [Half-anchor width-free](https://github.com/miracleyacchi-lab/open-math-research/blob/86a6ee8426471beec4089b22aa4eda229bd8e4aa/Friedland/Workstreams/RECT-H3/2026-12-16/half-anchor-width-free/PROOF.md), which invokes the shared-spine theorem at \(a\ge11\); the \(a\le10\) anchors are not used directly. |
| 3b | \(3b<2E\le4b\) | [WIDTHFREE_SECOND](https://github.com/miracleyacchi-lab/open-math-research/blob/1936ed53cae4b34c0c7621bc9674300a962f2525/Friedland/Workstreams/RECT-H3/2026-12-16/full-second-width-and-small-axis-closure/WIDTHFREE_SECOND.md). After normal/AXIS_SUM, §5 is analytic at \(b\ge350\); §6 handles \(b<350\) by scalar/integer sieving and exact genuine path rank for its residue. Its required \(a\ge7\) is automatic. |
| 3c | \(2b<E\le3b,\ b\ge350\) | [HIGHER §4](https://github.com/miracleyacchi-lab/open-math-research/blob/72f08c7bb48c600aeeb26a8b768d110bcc00f6b8/Friedland/Workstreams/RECT-H3/2026-12-16/five-rows-and-third-width/HIGHER.md), three analytic choices of \(k\) after normal/AXIS_SUM. |
| 3d | \(2b<E\le3b,\ 65\le b<350\) | Same HIGHER with the finite exact gate of §4 choosing \(k,t\), not a tensor-rank search. Both HIGHER cases require \(a\ge9\). |
| 3e | \(2b<E\le3b,\ b\le64\) | [THIRD §§1–4](https://github.com/miracleyacchi-lab/open-math-research/blob/86a6ee8426471beec4089b22aa4eda229bd8e4aa/Friedland/Workstreams/RECT-H3/2026-12-16/first-gap-and-widthfree-third/THIRD.md), with its finite fallback below. |

There is no \(a=8\) full-format route in this row. The POLES **core** theorem, not its \(a=8\) application, is still needed for finite records labelled poles. Similarly the FIVECORE \(a=7\) whole-format application is not used.

## 2. Interval, scalar propagation, and actual projection

Since \(L+c\le ab-2\), one has \(E\ge L\) and \(R>c\). Fix \(a,b,E\). The two defining ceiling inequalities become
\[
(R-1)L<(E+1)c,\qquad Ec\le RL,
\]
so the exact strict long interval is
\[
 c_{\min}=\max\{L+1,1+\lfloor (R-1)L/(E+1)\rfloor\},\qquad
 c_{\max}=\min\{(a-1)(b-1)-1,\lfloor RL/E\rfloor\}.
\]
Keep the established full interval for the fixed tests and intersect it with \(c\ge L+5\) only when counting live requests.

* **Scalar.** HIGHER tests the lower endpoint with \(U=L/(c-L)\) decreasing and \(Q=E/L,\ u=Q-1\) fixed. Thus \(C_1=Q^2/u\) is constant; the bounds \(Q+(1+U)/u,\ 1+u(1+U)+1/u,\ Q+1+\max(U,1/u)\) are nonincreasing. The large-contact refinement \(u/U-1\ge (a+k-3)(u^2-1)/L\) can only improve. The selected \((k,t)\) and the shared-cell loss factor do not change with \(c\). SECOND uses its own initial scalar upper bound \(\max(Q^2/u,Q+1/(\alpha u))\), likewise nonincreasing since \(\alpha=1-L/c\) increases.
* **Integer-contact or genuine rank.** Do not assume monotonicity of these tests. At the upper representative \(x\), first prove actual full rank. A surjection of the third factor from dimension \(x\) to \(c'<x\) takes each of the three actual derivative summands onto its corresponding summand at the projected mark, with third velocities surjecting. This preserves full rank at the **same \(R\)**. If desired, choose the projection in the nonempty open avoiding loss of any of the finitely many nonzero third marks. Reinterpolate the grid bound at the new dimension.
* **Reduced tail.** Use [the reduced-denominator theorem, item 4](https://github.com/miracleyacchi-lab/open-math-research/blob/86a6ee8426471beec4089b22aa4eda229bd8e4aa/Friedland/Workstreams/RECT-H3/2026-12-16/affine-fiber-and-split-global-ranks/PROOF.md) at each terminal consecutive \(c\) with \(c/\gcd(R,c)\le4\). This is not a monotone condition, and only that terminal run is removed. If a prefix remains, \(x\) is its last point.

## 3. Auditable narrow THIRD selector (3e)

Before removing the reduced tail, apply the following fixed whole-interval gates, in order:

1. **Normal:** \(f\le7\) uses all-normal-through-seven, \(f=8,9\) uses D8/D9; if \(f\ge10\) and \(L\ge f^2-2f\), use [AXIS_SUM](https://github.com/miracleyacchi-lab/open-math-research/blob/86a6ee8426471beec4089b22aa4eda229bd8e4aa/Friedland/Workstreams/RECT-H3/2026-12-15/normal-eight-nine-and-coupled-cauchy-modules/AXIS_SUM.md), whose stated \(a+b\ge f^2-2f+2,\ f\ge9\) holds. The 3e band has \(f\ge3\).
2. **Positive:** use the [canonical positive theorem](https://github.com/miracleyacchi-lab/open-math-research/blob/86a6ee8426471beec4089b22aa4eda229bd8e4aa/Friedland/Workstreams/RECT-H3/2026-12-15/all-canonical-positive-budgets/PROOF.md) only if \(E\le jL\) for the largest \(j\le a-1\) with \(j(L-j+1)\le E\). Here \(E\ge L\), and \(R>c>b\) gives \(E<(a-1)b=(a-1)(L-a+2)\), so the generator’s search through \(a\) gives the same index even when \(a=b\).
3. **Divisible:** if \(a\mid R\), [G49B §2](https://github.com/miracleyacchi-lab/open-math-research/blob/86a6ee8426471beec4089b22aa4eda229bd8e4aa/Friedland/Workstreams/RECT-H3/2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md) uses \(b/2<R/a<b\), and THIRD §1 states why the actual construction also covers \(a=b\). For even \(a\) with \(a/2\mid R\), the [cyclic two-plane theorem](https://github.com/miracleyacchi-lab/open-math-research/blob/86a6ee8426471beec4089b22aa4eda229bd8e4aa/Friedland/Workstreams/RECT-H3/2026-12-15/omitted-label-and-gale-displacement/cyclic-even.md) requires \(a\ge6,c>L\) as here.

For any remaining nonempty prefix, use exactly one of these exits:

**A. One genuine record, then one sufficient contact contradiction.** Select \(3\le k\le a,\ b>2k-2\). For marked dominance, require \(k<a,\ k\le M<b\); set \(s=a-k,\ B=b-M,\ t=a+M-2,\ q_0=1+\lfloor f/B\rfloor,\ h=1+\lceil f/B\rceil\). The [MARKED](https://github.com/miracleyacchi-lab/open-math-research/blob/86a6ee8426471beec4089b22aa4eda229bd8e4aa/Friedland/Workstreams/RECT-H3/2026-12-16/first-gap-and-widthfree-third/MARKED.md) conditions are
\[
 h-1\le k,\quad (k-q_0)(h-1)\le a-1,\quad
 aM-t-k\le \lfloor ks/(h-1)\rfloor+(M-k)(s+\lfloor(a-1)/(h-1)\rfloor).
\]
For the three reserve variants \(B=b-k,\ h=\lceil(E-t)/B\rceil\ge2,\ 0\le t\le a+k-2\). HIGHER §3 uses \(p_0=\max(k,h+(h-1)(k-h)_+,t-k+1)\). FIVECORE or POLES uses respectively \(k=5,6\), \(h=3\), \(p_0=\max(k+1,t-k+1)\), and the uniform genuine \(k+1\)-row core. All three require \(p_0<a,\ (p_0-1)k\ge t,\ T=\lfloor B/h\rfloor\ge k,\ (a-p_0)T\ge(a-1)k-t\); the definition gives \(t\le p_0+k-1\). In the short cores the first three general \(B\)-planes span since \(2B<E-t\le3B\), justifying the three-slot version of the reserve lift. None of these constructions allows independent arbitrary tangents in lieu of the joint record with common crossed cells.

To use the scalar suffix contradict **both** of HIGHER §2's small/large necessary bounds at \(c_{\min}\); in the no-discount case \(E\le2(L-1)\) one cannot have \(f\ge L\), so the shared threshold \(k\ge C\) covers both. To use the integer suffix, evaluate at \(x\) all applicable necessary inequalities of THIRD §3, including \(1\le w<L,\ 1\le g\le f,\ p_Z=w+g\). Use its zero-loss cut (2) only when \(L-w\le b+1-\lceil E/(b-1)\rceil\), and its own crossed-cell loss in (3), not UPPER35's stronger bound. The [same-configuration contact bridge](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-ThirdAndSmallAxes/Third/BRIDGE.md) keeps the common selected complement and moving-\(Z\) charge also at full support. No surviving necessary-defect candidates implies literal full rank at \(x\), then projection.

**B. Genuine BAND rank at \(x\).** The [literal BAND lift](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-ThirdAndSmallAxes/Main/BAND-LIFT.ja.md) uses original pair marks and third seeds, retains the parameter space of *all* historical conormal solutions even after stale slice maps are dropped, and ends with zero conormal. WIDTHFREE_SECOND’s lower-defect path instead has the certified injective single-slice carry. In both routes what lifts to characteristic zero is a genuine nonzero minor of the original derivative with integer representatives of its marks, not the kernel basis of a reduced matrix.

## 4. Evidence and one dependency correction

* Finite HIGHER (3d) has 13,616,897 exact critical-interval **scalar comparisons in the broader local theorem**. No tensor ranks are computed by that replay. The 3c analytic geometry is separate.
* Finite THIRD (3e): the broader fixed manifest has 72,884 intervals and 2,282 actual BAND endpoints. Clipping it to row 3 gives 559,989 formats, 638 reduced-tail points, and 980 actual BAND endpoints for 3,278 prefix formats. The direct request SHA256 is 39124d88bc71aa5e6093a5f2f211a8b7333ee9ae3e02cf29609919a955ef9578. This is a scope reconciliation, not a claim that other certificates are globally removable.
* Finite SECOND (3b): of 349 archived residual endpoints, 49 satisfy the direct row-3 scope \(a\ge13,c\ge L+5\). This turn reran their existing genuine conormal path successfully, 154,879 compressed columns, using the same seeds. It did not rerun all arithmetic sieving or the entire SECOND replay. If the last residual \(c\) is less than \(L+5\), none of its subcases can enter row 3; all other retained endpoints really do enter.
* [THIRD’s explicit dependency index](https://github.com/miracleyacchi-lab/open-math-research/blob/86a6ee8426471beec4089b22aa4eda229bd8e4aa/Friedland/Workstreams/RECT-H3/2026-12-16/first-gap-and-widthfree-third/DEPENDENCIES.md) matters: the [FIVECORE core and block tests](https://github.com/miracleyacchi-lab/open-math-research/blob/b505b83240697dd4a9fd9153709471ad18f56122/Friedland/Workstreams/RECT-H3/2026-12-16/seven-eight-closure/FIVECORE.md) do **not** exist at the prose's earlier blanket 770ee673 commit. The explicit b505b832 pin is correct. The [POLES core](https://github.com/miracleyacchi-lab/open-math-research/blob/72f08c7bb48c600aeeb26a8b768d110bcc00f6b8/Friedland/Workstreams/RECT-H3/2026-12-16/five-rows-and-third-width/POLES.md) and HIGHER are pinned at 72f08c7. This is a citation correction, not an uncovered parameter family.

## 5. Identical official conclusion in every exit

Take the nonzero maximal minor of the literal derivative in the **target format**, after any third projection and any finite-field lift. The entries are symbolic degree-two polynomials with integer coefficients in the mark coordinates; the minor has total degree at most \(2abc\). By successive univariate root counting it cannot vanish on the Cartesian grid \(\{0,\ldots,2abc\}\) in all coordinates. Choose a single such mark tuple **before** the target tensor is quantified, and use surjectivity of that fixed derivative over \(\mathbb C\) to supply the velocities for every target. No dimension-only substitute for a literal nonzero minor, larger-width grid bound, or converse from generic rank is used.

**Limits.** This connects row 3 via fixed local theorems. Shared-spine, normal, canonical, divisibility and reduced-denominator lemmas, the genuine contact inequalities, and FIVECORE/POLES auxiliary block computations are cited inputs, not independently rederived here. No mathematical gap specific to this dispatcher was found. The self-containedness of all cited inputs and full H3 across the other rows are separate; no Lean or official checker was run.
```

### paper/original/full-second-width-and-small-axis-closure/WIDTHFREE_SECOND.md

```markdown
# The split scalar reserve and a width-free theorem through E = 2b

**M+C.** In strict H3 the genuine generic critical tangent rank is $abc$, and the bounded integer witness exists, whenever
$$
                       a\ge7,\qquad E\le2b .
$$
There is no lower bound on $b$ beyond $b\ge a$ and no restriction on any contact rank, critical slack or canonical budget. The new geometric construction and the exact finite part are separated below.

Use $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $r=\lceil abc/(L+c)\rceil$, $E=ab-r$, $f=E-L$, $Q=E/L$. All references here are under Friedland/Workstreams/RECT-H3 at f70b09a79db95ca44c55c0a1eed4457b3b448250. Inputs: 2026-12-16/half-anchor-width-free/{PROOF,CHARGED_SCHUBERT}.md, 2026-12-16/half-billion-and-middle-strips/FOLDED_CROSSES.md §§3–4 and the genuine contact inputs therein, the short/diagonal cases and $f\le9$, and 2026-12-15/normal-eight-nine-and-coupled-cauchy-modules/AXIS_SUM.md. No other prior sieve is needed. We work over $\mathbb C$ except in the specified exact checks.

## 1. The incidence being tested

After those closed cases take $c>L$, $3b/2<E\le2b$, $f\ge10$ and $L<f^2-2f$. In particular $c>E$ since $c/L>a/(E/b+1/b)-1\ge 7/(2+1/7)-1>2$. Let $3\le k\le a$. Fix $k$ selected pair products $e_i\otimes y_i$ and complete each list to a basis of the respective factors $X,Y$. Let $\mathcal D$ be the sum of their pair tangent domains modulo these $k$ radials. Its basis consists of the cells in the first $k$ rows or first $k$ columns except the selected diagonal. The $i$th domain $\mathcal D_i$ consists of row $i$ and column $i$ except the diagonal. A crossed cell $(i,j)$, $i\ne j\le k$, is one joint variable in both domains.

We seek dominance onto linear maps $\mathcal D\to V$, $\dim V=E$, of the actual radial quotient by $r$ independent products including the $k$ marks, allowing postcomposition by $\mathrm{GL}(V)$ and precomposition by any automorphism of $\mathcal D$ preserving every $\mathcal D_i$ and fixing the crossed cells pointwise. It suffices that the realized records be dense, by the dominance argument of FOLDED_CROSSES §2.3 on the irreducible open of independent products and independent lists of selected marks.

### 1.1. No incidence penalty for shared crosses in this range

With the proper-support notation of CHARGED_SCHUBERT §1, put $P\subset V^*$, $p=\dim P$, $s=\dim(P\cap K_i)$, $w=p-s$, $K_i=T_i^\perp$ for the projected tangent $T_i$, $\nu>0$ the actual corank. The conditions necessary for a generic defect, once this dominance holds, include
$$
\begin{split}
  1\le w<L,\qquad 1\le s\le f,\qquad
             (c-w)s&\ge(r-E-(c-L))w+1,\\
 k(L-w)s+\max(0,1+rw-cp)&\le (E-p)p.                         \tag{1}
\end{split}
$$
The first line is the genuine movement bound (FOLDED_CROSSES (4) before dropping the positive corank). For the second, two distinct selected domains span dimension $2(L-1)\ge E$, so the images of any two together fill $V$ for a general record. This is also true directly for generic pair quotients: the other $r-2$ products span the projected $(a-2)\times(b-2)$ space since $E\le 2(L-1)$. Thus any two of the $s$-planes in $P\cap K_i$ meet trivially. For fixed $P$ and these planes, each cell in one domain costs $s$ linear conditions and each crossed cell costs the full $2s$. The total codimension is therefore $kLs$; the parameter cost is $p(E-p)+ks(p-s)$. The generic fibre dimension over records is at most $p(E-p)-k(L-w)s$ or the incidence is not dominant. This bound transfers to the genuine generic quotient by dominance and invariance under the allowed groups. Varying only the Gale data as in CHARGED_SCHUBERT §1 moves the support in this same fibre in at least $\nu+rw-cp$ dimensions, proving (1). In particular no assumption of independently sampled actual tangent planes is needed.

The scalar deduction in CHARGED_SCHUBERT §1 now applies verbatim, giving
$$
      k<\max\left(\frac{Q^2}{Q-1},\ Q+\frac1{\alpha(Q-1)}\right),
           \qquad \alpha=1-L/c .                             \tag{2}
$$
The strict inequality matters. We use (2) or the stronger full integer test (1).

## 2. The common core

In §§2–4 only, the letter $p$ denotes the **number of base rows**, not the support dimension in §1.

Let $Y_s$ be the span of the first $k$ second-axis marks and $Y_0$ a complement of dimension $b_0=b-k$. Choose $k\le p\le a$, using the first $p$ rows as base and the remaining $a-p$ as spare. Let $t$ be a nonnegative integer such that
$$
        b_0<E'=E-t\le 2b_0,\qquad
        V=V'\oplus D_s,\quad \dim V'=E',\quad \dim D_s=t .
$$
We use core maps $F_i:Y_0\to V'$ on the base rows, whose joint kernel as a map of $\mathbb C^p\otimes Y_0$ will have a product basis. The remaining prescribed cells are the scalar reserve $X\otimes Y_s$, with the quotient there denoted by $(C,\psi)$ in $V'\oplus D_s$, zero on the $k$ marked diagonals.

For $0\le t\le a+k-2$, we can take $\psi$ and $C$ arbitrary general subject to these zeros, and prescribe general $b_0$-plane images in $V'$ for the first $k$ core rows. Indeed a general map on $\mathcal D$ projects onto $D_s$ on the scalar part of each $\mathcal D_i$, of dimension $a+k-2\ge t$. By subtracting scalar directions within each $\mathcal D_i$ from its private core cells we can kill the $D_s$ component of the core, using one joint automorphism fixing all scalar directions. Then the separate choices of bases on the private core cells suffice. Equivalently the space of normalized maps times the allowed groups dominates the initial record space, so dense normalized choices suffice.

Write $V'=V_0\oplus D_0$, with $V_0$ a general first plane, $\dim V_0=b_0$, and $\dim D_0=d=E'-b_0\in[1,b_0]$. Take $F_2$ an isomorphism onto a general second plane, with projection $P:Y_0\to D_0$ onto. Choose $F_1:Y_0\to V_0$ an isomorphism agreeing with $F_2$ on $\ker P$, and identify $V_0$ with $Y_0$ by $F_1$. Then
$$
                 F_1=(I,0),\qquad F_i=(A_i,P)\quad(2\le i\le p)
$$
with $A_i$ arbitrary general endomorphisms for $i\ge3$. Even for fixed $P$, their images are general planes: any plane projecting onto $D_0$ admits a parametrization with that projection. The first two rows span $V'$ with kernel the products $(e_2-e_1)\otimes v$ for a basis of $\ker P$. For $i\ge3$ use a simple-spectrum eigenbasis $(A_i-A_2)v=\lambda v$, with products $(e_i-e_2-\lambda e_1)\otimes v$. Private row coordinates prove independence and these products exhaust the core kernel. Simultaneous simple spectrum is a nonempty open over fixed $A_2$.

## 3. Scalar reserve with spare rows

Suppose $p<a$ and
$$
 0\le t\le p+k-1,\qquad T=\lfloor b_0/2\rfloor\ge k,\qquad
                    (a-p)T\ge (a-1)k-t .                    \tag{S}
$$

### 3.1. Scalar products

For each spare row $j>p$, the kernel of general $\psi$ restricted to the base and that row is spanned by the $k$ selected products and by products $x\otimes y$ with $x_j=1$.

Here is a proof with the marked points retained. Set $N=p+k-1$, the dimension of $\mathbb P^p\times\mathbb P^{k-1}$. Identify the two factors with polynomials of degrees at most $p$ and $k-1$. Take $N$ distinct nodes and first use all $N$ functionals $x(\xi)y(\xi)$. These functionals are independent by interpolation of products spanning all monomials through degree $N$. Partition the nodes into $I,J$ of sizes $p,k-1$. Take the product with first polynomial vanishing on $I$ and second on $J$, and all $p(k-1)$ products obtained by a single swap. These form a basis of the kernel: evaluation of the two factors separately on $I\times J$ detects each swapped product in its own unique coordinate; the original nonzero product has all these coordinates zero. All are transverse zeros on the Segre variety: at each node just one factor vanishes and the evaluations at the zeros of each factor are independent. The original and $k-1$ swaps involving distinct nodes on each side give $k$ products with independent lists of factors, so a change of bases puts them at the required diagonal marks.

For $t<N$ retain just $t$ equations. Add $N-t$ more products by changing one unused root at a time in the original factorization to a fresh root. These products have independent images in the discarded slots, and remain transverse for the retained equations. Thus for every $t\le N$ a basis of transverse products containing the marks exists for one system. It exists for general systems killing the same marks: the non-marked transverse points persist under small perturbations by the implicit function theorem, independence is open, and the existence condition is constructible. The fixed marks need not be moved.

For general such systems the non-marked basis products may be taken with $x_j\ne0$. Indeed the only products in the marked linear span are the marks themselves. Each non-marked point in $x_j=0$ thus imposes $t$ independent linear conditions on the permitted systems. The dimension of that non-marked zero locus for a general system is at most $N-1-t$ (empty if negative). A transverse non-marked zero has local dimension $N-t$ and hence can be moved off the hyperplane while retaining independence. Rescale the first factor. This proves the claim, simultaneously for the finitely many rows by intersecting generic opens. The marks themselves are deliberately retained even when $t=N$.

The common scalar kernel $K_0$ on the base has dimension $pk-t$ (the maps on the unmarked base cells are general and $pk-k\ge t$ here). Each restricted kernel $K_j$ maps onto the $k$ directions in row $j$, with kernel $K_0$. First take the marks and $k$ products with $x_j=1$ for each spare whose projections give a basis on that row. Add a further $(p-1)k-t$ products greedily: until the whole common kernel is accounted for, every $K_j$ has a vector outside the current span, so its spanning products suffice. Since $T\ge k$ and (S) holds, never exceed $T$ products per spare. This gives a basis of the full scalar kernel: its size is $ak-t$, counting the marks only once. Each of the $(a-1)k-t$ products besides the marks has first factor $x=e_j+x_0$ with $x_0$ on the base.

### 3.2. Lifting all prescriptions at once

For each such product take two free core slots $v_1,v_2\in Y_0$ on its spare row $j$. Choose a common scalar $\lambda$ so that for each product
$$
 (v_1,v_2)\longmapsto (F_{x_0}+\lambda F_1)v_1+
                       (F_{x_0}+\lambda F_2)v_2,
 \qquad F_{x_0}=\sum_{i\le p}x_iF_i
$$
is onto $V'$. The leading coefficient test uses $F_1,F_2$ jointly onto. Prescribe the displayed sum to equal $C(x\otimes y)$. These values are independently free for $C$ killing the marks, because the chosen scalar products modulo the marks are independent. The slot prescription is therefore dominant jointly, and remains so after asking the slots within each spare row to be linearly independent, a nonempty open by (S). This argument varies the slots **before** fixing the general values of $C$.

Define the spare core map $G_jv_i=\lambda F_i v_i$ on each of its assigned slots, and zero on a basis completion. The new core products $(e_j-\lambda e_i)\otimes v_i$ and the zero-slot coordinate products account for every kernel increment by projection onto row $j$. Each scalar product now lifts to the genuine kernel product $x\otimes(y-v_1-v_2)$. Together with the diagonal marks and core products they are independent by scalar projection and total $ab-E$ in number. The quotient is onto since the core spans $V'$ and $\psi$ spans $D_s$. This proves dominance under (S).

## 4. No spare row

There is a second sufficient condition for dominance, taking $p=a$. Put $s_0=2b_0-E'$. Besides $0\le t\le a+k-2$ and $b_0<E'\le2b_0$, require
$$
        (a-1)k-t\le b_0,\qquad (a-2)s_0\ge b_0 .             \tag{3}
$$

The scalar interpolation proof of §3.1 now uses the entire $a\times k$ domain ($p$ in that interpolation proof replaced by $a-1$). The $k$ independent marked lists still exist since $a-1\ge k-1$. Besides the diagonal marks, we may choose a scalar kernel basis of products with **all** first coordinates nonzero and $\mu_x=\sum_{i\ge2}x_i\ne0$: avoid this finite list of hyperplanes by the same non-marked dimension argument. There are $(a-1)k-t$ such products.

Fix general core image planes $U_i$ for all $a$ rows in §2. For $i\ge3$, maps $F_i=(A_i,P)$ with values in $U_i$ form an affine family with difference space $\operatorname{Hom}(Y_0,S_i)$ for $S_i=U_i\cap V_0$. Here the $S_i$ are general independent choices of $s_0$-planes in $V_0$, by the transitive action of $\mathrm{GL}(V_0)$ fixing the projection. Thus $\sum_{i=3}^a S_i=V_0$ by (3). First allow the entire affine families, without imposing injectivity.

For each non-marked scalar basis product $x\otimes y$ take a private vector $v_{xy}\in Y_0$; require the list independent, a nonempty open by (3). The values $F_xv_{xy}$, $F_x=\sum_i x_iF_i$, can be prescribed generically and jointly. Their $D_0$ components $\mu_xPv_{xy}$ are general since $P$ is onto and independence is open. For each fixed independent list, varying the $A_i$ for $i\ge3$ permits arbitrary and independent $V_0$ components, by the sum of the $S_i$ and the nonzero coefficients. This proves dominance of the prescription jointly with the planes $U_i$. Injectivity and simple spectrum are nonempty open conditions on the irreducible affine bundle over general planes, by §2 (unrestricted $A_i$ already give dense planes). Imposing them preserves dominance. With $C(x\otimes y)=F_xv_{xy}$, the products $x\otimes(y-v_{xy})$ together with the marks supply the entire scalar increment, independent modulo the core.

In §§3–4 the scalar kernel basis can be chosen for each general $\psi$ before the choice of the core. For each such basis the argument gives dense normalized records in all the other components, so their total image is dense. The construction does not assume independent free choices after the final maps have been fixed.

## 5. All widths from 350 (M)

Put $x=E/b\in(3/2,2]$, $\rho=L/b$, and assume $b\ge350$. We use §3 throughout, with $p=k+1$ and $t=2k$; then $b_0<E'\le2b_0$ in the cases below.

* For $7\le a\le10$, use $k=5$. Here $\rho\le1+8/350$, so $u=Q-1>.466$. The first term of (2) is $(1+u)^2/u<4.62$ by monotonicity on $0<u<1$. If $x\le1.65$, the critical floor bound $c/L>a/(x+1/b)-1$ gives $\alpha>.69$, and the second term is below $1.65+1/(.466\cdot.69)<5$. Otherwise $u>.61,\ \alpha>.599$, giving $2+1/(.61\cdot.599)<5$.
* For $a\ge11,\ b\ge4a$, use $k=9$. Here $u>.2,\ \alpha>.77$. The two terms are less than or equal to $7.2$ and $2+1/(.2\cdot.77)<9$ respectively.

In these two cases the slot inequalities are immediate at the smallest allowed $a$ and $b=350$, and their margins increase in either variable. For $b<4a$ we have $a\ge88$, $\alpha>.97$. Use $k=\lceil2\sqrt b\rceil$. Since $f>\sqrt L$ gives $1/u<\sqrt{2b}$, the maximum in (2) is less than $3+1.04\sqrt{2b}<2\sqrt b$ for $b\ge350$. Also $k<.11b,\ k+1<.115b$, so $a-p>.54a$, $\lfloor b_0/2\rfloor>.44b$, proving the slot inequalities. In all cases (2) is contradicted.

## 6. Bounded widths, without probabilistic extrapolation (C)

Use second.py with NumPy and assertions enabled. For $7\le a\le b<350$, $3b/2<E\le2b$, remove the archived $f\le9$ and $L\ge f^2-2f$ ranges. The exact remaining critical intervals are
$$
 \max\left(L+1,\left\lfloor\frac{(r-1)L}{E+1}\right\rfloor+1\right)
 \ \le c\le\
 \min\left((a-1)(b-1)-1,\left\lfloor\frac{rL}{E}\right\rfloor\right).
$$
First use the ceiling of the maximum in (2) at the smallest $c$, which bounds the requirement over the interval. The function fit tries every integral $t$ allowed in §2 and either (3) or the spare construction with $p=\max(k,t-k+1)$. For successful fits the entire interval is excluded. Otherwise at each $c$ use (1): for each eligible $w,s$, take one more than the integer upper bound on $k$, then maximize, with zero meaning no candidate. Fit that count (at least three marks if needed). These are exact integer operations only.

For each remaining $(a,b,E)$ it suffices to give a witness at the largest uncovered $c$, since $r$ stays fixed and projecting the third factor surjectively maps a full tangent sum to a full tangent sum. Here are the precise certificates used.

### 6.1. A path of exact genuine Gale tests

Work in $\mathbf F_{1009}$ with ordered pair factors $X_i,Y_i$ generated from the seed in the replay, starting at index zero. The nullspace $W$ of the $r$ pair rows has dimension $E$. A conormal tensor with first $c$ third factors the coordinate basis has $c$ slices in $W$. Let $C(i)$ be the contractions on this basis of $W$ by $Y_i$ and $X_i$ (both arms). Thus slice $i<c$ belongs to the kernel of $C(i)$, whose computed basis $K_i$ has exactly $f$ columns. These are actual tensor equations, including radial vanishing on all $r$ pairs.

Assign slice $i$ the half-open interval $[if,(i+1)f)$. For $0\le j<\lceil cf/L\rceil$, the third vector of pair $c+j$ is the indicator of slices meeting $[jL,(j+1)L)$. The budget $cf\le(r-c)L$ allows these choices. Any further rows are unnecessary; they can take any nonzero third vectors because discarding equations only enlarges the kernel. The remaining system is that $C(c+j)$ kills the sum of its indicated slices, one such equation block per $j$.

Since $f<L$, each slice meets at most two consecutive blocks. On entering a block, represent the preceding solution space by an injective map to the sole partially used slice, or by the zero space when none crosses. Adjoin the fresh independent coordinates for every new slice in the block. The new equations have matrix $M=C(c+j)$ times the horizontal concatenation of the incoming map (if present) and the fresh $K_i$. Compute a basis $B$ of its nullspace. At an exact slice boundary require nullity zero. Otherwise the last slice is fresh, so its coefficients are precisely the last $f$ rows of $B$. Require that this submatrix have full column rank, and carry its product on the left by the last $K_i$ into the next block. This is again injective and parametrizes exactly the remaining solutions, by induction. An additional check of the expected intermediate nullity is a sufficient test, not a necessity. The terminal boundary gives zero. The proof uses the verified ranks, not the interval lengths alone.

The integer Gaussian elimination and matrix products in second.py reduce modulo 1009 after every product or elimination step. All lengths and entries here put signed 64-bit sums safely below overflow (even $350^2\cdot1009^2<2^{38}$). The seeds merely specify exact marked points, and only a completed successful elimination is used. A full rank minor modulo 1009 remains nonzero over characteristic zero for the lifted integer factors.

### 6.2. Replay result

The scalar first pass consisted of 4,599,698 nonempty $(a,b,E)$ intervals, of which 388 required the individual second pass. This left 921 triples in 349 nonempty groups. All 349 witnesses at the largest residual $c$ passed, with $a\le23,\ b\le44$ and seed at most 2; the sum of the verified compressed column counts was 639,084. See second.log for the explicit seeds, counts and ranks. These witnesses prove only their stated groups and not an extrapolation to larger widths.

Thus full critical tangent rank holds throughout the stated region by the geometric argument and the bounded replay. A nonzero determinant minor of the literal tangent matrix has integer coefficients and degree at most $2abc$, so successive univariate interpolation supplies the official witness on $\{0,\ldots,2abc\}$.

**O.** This theorem does not cover $E>2b$ or the residual portions of $a=5,6$. No unrestricted H3 or formal acceptance claim is made.
```

### paper/original/first-gap-and-widthfree-third/THIRD.md

```markdown
# A width-free third strip by marked dominance and exact band certificates

**M+C.** In strict rectangular H3 the critical rank-one tangent sum is the entire $abc$-space for every
$$
                         a\ge8,\qquad E\le3b .
$$
The bounded integer witness follows. This statement needs no lower width restriction besides $b\ge a$. Its bounded part checks all the remaining parameter intervals by the explicit methods below; the stated infinite part is not an extrapolation.

Use $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $r=\lceil abc/(L+c)\rceil$, $E=ab-r$, $f=E-L$. Inputs that are not in this packet are under Friedland/Workstreams/RECT-H3 at 770ee67351d44ac9d36489d8f7579c205863e9e1. In particular:
* 2026-12-16/full-second-width-and-small-axis-closure/PROOF.md and its SECOND.md and short and diagonal inputs;
* 2026-12-16/five-rows-and-third-width/{HIGHER,POLES}.md;
* 2026-12-16/half-billion-and-middle-strips/FOLDED_CROSSES.md §§3–4 and 2026-12-16/exact-contact-flags-and-additive-band/EXACT_CONTACT_FLAG.md §3;
* the already proved scalar predicates listed in 2026-12-16/inclusive-boundary-and-narrower-box/{COVERAGE,DEPENDENCIES}.md, identified below.

## 1. Partition

The short and diagonal ranges $c\le L$ and $E\le2b$ are already proved. At $a=8$, POLES covers $b\ge78$ and BAND.md covers the remaining widths. For $a\ge9$, HIGHER covers $b\ge65$. Thus we need only
$$
 9\le a\le b\le64,\qquad c>L,\qquad 2b<E\le3b .
$$
For each such $a,b,E$, let $r=ab-E$. The exact nonempty interval of $c$ is
$$
 \max(L+1,\lfloor(r-1)L/(E+1)\rfloor+1)
  \ \le c\le\
 \min((a-1)(b-1)-1,\lfloor rL/E\rfloor).
$$
For fixed $a,b,E$ a full tangent witness at any value of $c$ projects to a witness at each smaller value of this interval, as in BAND §3.

Use these prior sufficient gates, with the corresponding program labels:
* **normal:** $f\le9$ or $L\ge f^2-2f$, by the normal and AXIS_SUM cases.
* **positive:** $E\le jL$ for the largest $1\le j\le a$ with $j(L-j+1)\le E$, by 2026-12-15/all-canonical-positive-budgets/PROOF.md. The quadratic is nondecreasing up to $a$ for $b\ge a$.
* **divisible:** $a\mid r$ by 2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §2, or even $a$ and $a/2\mid r$ by 2026-12-15/omitted-label-and-gale-displacement/cyclic-even.md. The uniform singleton proof uses only $m=r/a>b/2,\ m<b$ and the displayed uniform counts in its §2: these remain true for $a=b$ since $c>L$ and $r<ab$. No unequal-axis inequality is needed in that construction.
* **reduced:** $c/\gcd(r,c)\le4$, by 2026-12-16/affine-fiber-and-split-global-ranks/PROOF.md. After the first three gates, remove just the terminal consecutive run satisfying this condition, possibly empty or the whole interval. Denote by $x$ the last remaining $c$, or zero when the run exhausts the interval.

## 2. Realized joint records

For each remaining interval use $3\le k\le a$ with $b>2k-2$. Each record gate below supplies the dominance needed by HIGHER §1.

* **marked:** MARKED.md, applied with the recorded $M$.
* **higher:** HIGHER §3 with the recorded $t$.
* **fivecore, poles:** the same reserve argument with $B=b-k$, $2B<E-t\le3B$ and $k=5,6$ respectively. Take $p_0=\max(k+1,t-k+1)$ and $T=\lfloor B/3\rfloor$. Require
$$
 0\le t\le a+k-2,\quad p_0<a,\quad (p_0-1)k\ge t,\quad T\ge k,\quad
                     (a-p_0)T\ge(a-1)k-t.
$$
Use the core theorem of FIVECORE.md or POLES.md on the first $k+1$ rows. It realizes general $B$-planes in dimension $E-t$ as the first $k$ row images by an actual rank-one kernel. Extra base rows, if present, have zero core map and coordinate kernel. The first three general images span, so the three-slot lifting of HIGHER §3 and scalar interpolation of SECOND §3 apply unchanged. In particular $t\le p_0+k-1$ is enforced. These are the core statements at arbitrary ambient $a$, not an extension by analogy of the numerical seven- or eight-row bounds.

## 3. Exact scalar and integer tests

With the joint dominance supplied, the **scalar** suffix uses HIGHER §2. At the smallest $c$ of the interval write $Q=E/L$, $u=Q-1$, $U=L/(c-L)$, and use $C_1=Q^2/u$, $C=\max(C_1,Q+(1+U)/u,1+u(1+U)+1/u)$. For small contacts require either $k\ge C$ or
$$
 u\ge1,\quad E\le(k+1)(b-1),\quad
 k\ge Q+1+\max(U,1/u).
$$
For large contacts put $v=k$ if $E\le2(L-1)$, otherwise $v=k(b-2k+2)/(b-k+1)$. Require either $v\ge C$ or
$$
 u\ge1,\quad u/U-1\ge(a+k-3)(u^2-1)/L,\quad v\ge C_1.
$$
These are contradictions to the strict necessary bounds, and they only improve as $c$ increases. The code clears the common denominator $Lf(c-L)$.

The alternative **integer** suffix is evaluated only at $c=x$. Put $D=c-L$, $K=\lceil E/(b-1)\rceil$. In the genuine notation of HIGHER §1, if there is a generic defect then
$$
 1\le w<L,\qquad 1\le g\le f,\qquad p_Z=w+g,\qquad
 (c-w)g\ge(r-E-D)w+1 .                                      \tag{1}
$$
Indeed $g=\dim(Z\cap K_i)\le f$, and FOLDED_CROSSES (4) before dropping the corank gives the final inequality (using $j\ge0$). When $L-w\le b+1-K$, the stronger inequality
$$
                 D p_Z\ge (r-E-(L-w))w+1                       \tag{2}
$$
also holds. Here $m=L-w-j\le b+1-K$ permits the zero-loss branch of EXACT_CONTACT_FLAG §3. Its bound on $(D+j)p_Z$ gives (2) after moving $jp_Z$ to the right and dropping $j(w+r-p_Z)\ge0$, since $r>E$.

Use
$$
 z=\begin{cases}
  0 &L-w\le b-k,\\
  \min(g,\max(0,E-2(L-1)))&L-w>b-k.
 \end{cases}
$$
In either support a defect requires
$$
 k(L-w)g-k(k-1)z+\max(0,1+rw-cp_Z)\le p_Z(E-p_Z).             \tag{3}
$$
For the first case this is HIGHER (1) without discount. In the second use the dual incidence count of FOLDED_CROSSES §3. For each pair of selected domains, their sum has dimension $2(L-1)$, so on the general joint record the two annihilators meet in dimension $\max(0,E-2(L-1))$. Thus the two $g$-planes inside them meet in dimension at most $z$. The cost lost per crossed cell is at most $z$, since that cell annihilates the sum of the two $g$-planes, of dimension at least $2g-z$. There are exactly $k(k-1)$ such cells. The dimension bound transfers by joint dominance, and the same moving-$Z$ charge as in HIGHER §1 gives (3). This argument concerns the actual generic defect family even at full support.

The integer test passes when no $w,g$ meet (1), the applicable (2), and (3). It proves the rank at $x$, hence at every smaller $c$ by projection, not by assuming monotonicity of the charge.

## 4. Finite rank and exhaustive mapping

The manifest generated by third.py has nine space-separated fields per interval:
$$
   a,\ b,\ E,\ c_{\min},\ c_{\max},\ x,\ \mathrm{method},\ k,\ M\text{ or }t.
$$
For an initial whole-interval gate $x=c_{\max}$; unused numerical parameters are zero. The **rank** label calls for a genuine modular certificate at $x$ by BAND.md and quick.cpp, not a dimension count. The rank log records all factors by seed and padding as in that lemma.

There are 72,884 intervals representing 577,074 distinct triples. The marked gate handles 38,935 scalar and 57 integer intervals; 2,282 intervals require a band certificate. At those 2,282 maxima every check passed, with 9,822,596 verified compressed columns, peak live parameter dimension 251, and seeds 1 and 2 used 2,178 and 104 times. These certificates cover 5,863 triples by projection. In total 719 triples in the manifest use the reduced-denominator tail, counted separately from the prefixes. The full method counts, with tails included in each interval's total, are in third_audit.log.

The independent third_audit.py enumerates $c$ directly via $E=\lfloor abL/(L+c)\rfloor$, with $c\ge aL/2$ unnecessary because then $E<2b$. It checks interval endpoints, all selected record and scalar conditions using integer or rational arithmetic, all integer-test exclusions by direct looping, the reduced tails and the exact rank request list. This audit does not replace the separate rank replay. Reproduce in a scratch copy with Python assertions enabled:

~~~sh
python3 -B third.py > third.tsv
awk '$7=="rank"{print $1,$2,$6}' third.tsv > third.txt
g++ -std=c++17 -O3 -march=native quick.cpp -o quick
./quick < third.txt > third.check
cmp third.log third.check
python3 -B third_audit.py third.tsv third.check > third_audit.check
cmp third_audit.log third_audit.check
sha256sum third.tsv third.txt
~~~

The regenerable manifest SHA256 is
~~~text
7462636b627642e25ea980349382034ea4e4f50bf059f6e67d27816ba9ff11d6  third.tsv
75c617695401b8aca1f1ea0a4fa96986c108a2a26bc75660b8520f5db828fee6  third.txt
~~~
Observed single-core run times were 20.748 s for the scalar manifest, 42.899 s for the modular certificates and 1.780 s for the independent manifest audit, not guaranteed timings.

In all branches the conclusion is full genuine critical tangent rank. A nonzero maximal literal minor has integer coefficients and degree at most $2abc$, so repeated coordinate interpolation gives the requested bounded integer-grid witness.

**O.** This width-free result alone does not cover $a=7$ or $E>3b$ beyond the separate inputs. It is not a general solution of H3.

```

## 入力・検証の資料

### paper/Integrated/Third/second_rank.py

```python
#!/usr/bin/env python3
from pathlib import Path
import json, runpy, sys
p=Path(sys.argv[1])
chain=runpy.run_path(sys.argv[2])["chain"]
rows=[json.loads(line) for line in p.read_text().splitlines() if line.startswith("[")]
tested=[]
for a,b,E,k,c,seed,count,rank in rows:
    if a<13 or c<a+b+3:
        continue
    assert E==a*b*(a+b-2)//(a+b+c-2)
    assert rank==c*(E-a-b+2)
    assert chain(a,b,c,seed) is None, (a,b,E,c,seed)
    tested.append([a,b,E,k,c,seed,count,rank])
    print(json.dumps(tested[-1],separators=(",",":")),flush=True)
assert len(tested)==49 and sum(z[-1] for z in tested)==154879
print("PASS",len(tested),sum(z[-1] for z in tested),flush=True)
```

### paper/Integrated/Third/SECOND-RANK.log

```text
[13,21,42,6,176,1,5,1760]
[13,22,43,6,186,1,5,1860]
[13,22,44,6,181,1,3,1991]
[13,23,44,6,197,1,6,1970]
[13,23,45,6,191,1,3,2101]
[13,23,46,6,187,1,2,2244]
[13,24,48,6,192,1,1,2496]
[13,28,49,7,250,1,1,2500]
[13,29,50,7,261,1,2,2610]
[13,30,51,7,272,1,3,2720]
[13,38,59,8,361,1,1,3610]
[13,39,60,8,372,1,1,3720]
[13,40,61,8,383,1,2,3830]
[13,41,62,8,395,1,4,3950]
[14,22,44,6,204,1,6,2040]
[14,23,45,6,215,1,5,2150]
[14,23,46,6,210,1,5,2310]
[14,24,48,6,216,1,4,2592]
[14,25,50,6,222,1,3,2886]
[14,26,48,7,250,1,1,2500]
[14,27,49,7,261,1,1,2610]
[14,28,50,7,273,1,2,2730]
[14,29,51,7,285,1,3,2850]
[14,30,52,7,297,1,4,2970]
[14,37,59,8,381,1,1,3810]
[15,23,46,6,234,1,6,2340]
[15,26,49,7,271,1,2,2710]
[15,27,50,7,284,1,2,2840]
[15,28,51,7,296,1,3,2960]
[16,24,48,7,266,1,1,2660]
[16,25,49,7,279,1,2,2790]
[16,26,50,7,292,1,1,2920]
[16,27,51,7,306,1,3,3060]
[16,28,52,7,319,1,4,3190]
[16,28,53,7,313,1,1,3443]
[16,35,59,8,416,1,1,4160]
[17,25,50,7,300,1,2,3000]
[17,26,51,7,314,1,3,3140]
[18,26,52,7,336,1,5,3360]
[18,27,54,7,344,1,2,3784]
[18,33,59,8,444,1,1,4440]
[19,27,54,7,374,1,8,3740]
[19,28,56,7,382,1,3,4202]
[20,31,59,8,465,1,1,4650]
[21,29,58,8,456,1,1,4560]
[21,30,59,8,474,1,1,4740]
[21,31,60,8,492,1,1,4920]
[22,30,60,8,500,1,2,5000]
[23,31,62,8,546,1,5,5460]
PASS 49 154879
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
Coverage
GridBase
Target
Plateau
OfficialCore107
LowDeficitInterval127
LowDeficitProjection127
ContactOpen
ContactColumns
NodalGeneric
ProjectedLift
ModularLift
ProjectedTangent
NodalDual
NodalContact
NodalIndependent
NodalWitness
NodalAssembly
SliceOpen
SliceLift
BoundaryPlateau
NodalPlateau
LowDeficitLift127
```

### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Coverage.lean

モジュール: `Coverage`。復元先: `src/Coverage.lean`。SHA-256: `fd0e2f5c2f8577bdd7264132f9f69882a16fef4372f99a88347c0105890b8679`。

```lean
import Lean

/-!
# Rectangular H3: the exact parameter partition of the manuscript

This module is deliberately independent of Mathlib and tensor algebra.
The deficit is an explicit parameter; the partition holds for every natural deficit.
No geometric statement or certificate is imported as an axiom.
-/
namespace RectangularH3

def L (a b : Nat) : Nat := a + b - 2

def Upper (a b : Nat) : Nat := (a - 1) * (b - 1)

structure Strict (a b c : Nat) : Prop where
  first : 4 ≤ a
  ordered₁ : a ≤ b
  ordered₂ : b < c
  upper : c < Upper a b

structure Inclusive (a b c : Nat) : Prop where
  first : 4 ≤ a
  ordered₁ : a ≤ b
  ordered₂ : b < c
  upper : c ≤ Upper a b

theorem inclusive_cases {a b c : Nat} (h : Inclusive a b c) :
    Strict a b c ∨ c = Upper a b := by
  rcases Nat.lt_or_eq_of_le h.upper with hlt | heq
  · exact Or.inl ⟨h.first, h.ordered₁, h.ordered₂, hlt⟩
  · exact Or.inr heq

/-- Section 4 uses arguments with addition in place of Nat subtraction.
For example, lower means c+6 ≤ 2L and upper means 2L ≤ c+5. -/
inductive Piece (a b c E : Nat) : Prop where
  | firstAxes (ha : a ≤ 12) : Piece a b c E
  | largeFirst (ha : 48 ≤ a) : Piece a b c E
  | smallWide (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : 65 ≤ b) : Piece a b c E
  | early (hc : c ≤ L a b + 4) : Piece a b c E
  | smallDeficit (hE : E ≤ 3 * b) : Piece a b c E
  | smallLower (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : b ≤ 64)
      (hc : L a b + 5 ≤ c) (hc' : c + 6 ≤ 2 * L a b) :
      Piece a b c E
  | smallUpper34 (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : b ≤ 34)
      (hc : 2 * L a b ≤ c + 5) (hE : 3 * b < E) : Piece a b c E
  | smallUpper35 (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : 35 ≤ b) (hb' : b ≤ 64)
      (hc : 2 * L a b ≤ c + 5) (hE : 3 * b < E) : Piece a b c E
  | outer (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 400 * a ≤ b) : Piece a b c E
  | braid (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 4 * a ≤ b) (hb' : b < 400 * a)
      (hc : L a b + 5 ≤ c) (hc' : c ≤ L a b + b) : Piece a b c E
  | projective (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 4 * a ≤ b)
      (hc : L a b + b < c) : Piece a b c E
  | centered (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : b < 4 * a)
      (hc : L a b + 5 ≤ c) (hc' : c + 6 ≤ 2 * L a b) : Piece a b c E
  | upper47 (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : b < 4 * a)
      (hc : 2 * L a b ≤ c + 5) : Piece a b c E

/-- The covering partition has no omitted integer seam. -/
theorem partition (a b c E : Nat) : Piece a b c E := by
  by_cases h₁ : a ≤ 12
  · exact .firstAxes h₁
  by_cases h₂ : 48 ≤ a
  · exact .largeFirst h₂
  by_cases hr : c ≤ L a b + 4
  · exact .early hr
  by_cases he : E ≤ 3 * b
  · exact .smallDeficit he
  have hlate : L a b + 5 ≤ c := by omega
  by_cases hs : a ≤ 24
  · have ha : 13 ≤ a := by omega
    by_cases hw : 65 ≤ b
    · exact .smallWide ha hs hw
    have hb : b ≤ 64 := by omega
    by_cases hlow : c + 6 ≤ 2 * L a b
    · exact .smallLower ha hs hb hlate hlow
    have hup : 2 * L a b ≤ c + 5 := by omega
    by_cases hb34 : b ≤ 34
    · exact .smallUpper34 ha hs hb34 hup (by omega)
    · exact .smallUpper35 ha hs (by omega) hb hup (by omega)
  · have ha : 25 ≤ a := by omega
    have ha' : a ≤ 47 := by omega
    by_cases ho : 400 * a ≤ b
    · exact .outer ha ha' ho
    by_cases hw : 4 * a ≤ b
    · by_cases ht : c ≤ L a b + b
      · exact .braid ha ha' hw (by omega) hlate ht
      · exact .projective ha ha' hw (by omega)
    · by_cases hlow : c + 6 ≤ 2 * L a b
      · exact .centered ha ha' (by omega) hlate hlow
      · exact .upper47 ha ha' (by omega) (by omega)

theorem early_split {l c : Nat} (h : c ≤ l + 4) :
    c < l ∨ c = l ∨ c = l + 1 ∨ c = l + 2 ∨ c = l + 3 ∨ c = l + 4 := by
  omega

#print axioms inclusive_cases
#print axioms partition
#print axioms early_split

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/GridBase.lean

モジュール: `GridBase`。復元先: `src/GridBase.lean`。SHA-256: `86d487adbeac2a0cae1d20580799f2e4d17532cff6d2e92acfa1a1ebc0b46c01`。

```lean
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Reused from the merged upstream reduction R1, blob 34ef7941b6dc9418c877acd25fef135c4b446715.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.lean
Apache-2.0; original contributors retain credit. Only namespace renamed for
standalone research CI; this is not a new mathematical result. -/

namespace ResearchVerification.Friedland.BoundedGrid.Grid

open MvPolynomial

/-- A nonzero polynomial of total degree at most `D` has a nonzero value on
`{0, …, D}` in each coordinate, even if the ambient variable type is infinite. -/
lemma nonvanishing {V : Type*} (P : MvPolynomial V ℂ) (D : ℕ)
    (hP : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ v : V → Fin (D+1), eval (fun i => ((v i).val : ℂ)) P ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨n,f,hf,Q,rfl⟩ := exists_fin_rename P
  apply hP
  suffices hQ : Q=0 by rw [hQ,map_zero]
  let castGrid : Fin (D+1) ↪ ℂ := ⟨fun j => (j.val : ℂ),fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let S : Finset ℂ := Finset.univ.map castGrid
  apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S)
  · intro i
    have hq := (degreeOf_le_totalDegree (rename f Q) (f i)).trans hd
    rw [degreeOf_rename_of_injective hf] at hq
    simpa [S] using Nat.lt_succ_of_le hq
  · intro x hx
    have hhit (i : Fin n) : ∃ j : Fin (D+1), castGrid j=x i := by
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (hx i)
      exact ⟨j,hj⟩
    choose u hu using hhit
    let v := Function.extend f u (fun _ => (0 : Fin (D+1)))
    have he : (fun i => ((v i).val : ℂ)) ∘ f=x := by
      funext i
      change ((Function.extend f u (fun _ => (0 : Fin (D+1))) (f i)).val : ℂ) = x i
      rw [hf.extend_apply]
      exact hu i
    simpa only [eval_rename,he] using hall v

/-- A degree bound on each entry bounds the determinant through the Leibniz formula. -/
lemma degree_det {I V : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I (MvPolynomial V ℂ))
    (d : ℕ) (hd : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ d*Fintype.card I := by
  classical
  have ci (z : ℤ) : ((z : MvPolynomial V ℂ)).totalDegree=0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ) z,totalDegree_C]
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [ci,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hd (σ i) i)).trans_eq (by simp [Nat.mul_comm])

/-- A surjective specialization of an entrywise quadratic matrix can be chosen with
all parameter coordinates integers between zero and twice the number of rows. -/
lemma quadratic_matrix {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (hm : ∀ i j, (M i j).totalDegree ≤ 2)
    (x₀ : V → ℂ) (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ v : V → Fin (2*Fintype.card I+1),
      Function.Surjective (M.map (eval (fun i => ((v i).val : ℂ)))).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have hs (x : V → ℂ) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show L = _ from rfl,Matrix.map_mul,hb]
  have h₁ : eval x₀ L.det=1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det≠0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  have hd : L.det.totalDegree ≤ 2*Fintype.card I := by
    apply degree_det
    intro i j
    change (∑ k, M i k * C (B k j)).totalDegree ≤ 2
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,add_zero] using hm i k)
  obtain ⟨v,hv⟩ := nonvanishing L.det _ hn hd
  refine ⟨v,?_⟩
  let x : V → ℂ := fun i => ((v i).val : ℂ)
  have hdet : (M.map (eval x)*B).det≠0 := hs x ▸ hv
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

end ResearchVerification.Friedland.BoundedGrid.Grid

namespace ResearchVerification.Friedland.BoundedGrid

/-- One complex spanning tangent configuration gives a configuration whose
factor coordinates are integers between zero and twice the tensor dimension. -/
theorem bounded_of_witness {a b c r : ℕ} (h :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ x : Fin r → Fin a → Fin (2*(a*b*c)+1), ∃ y : Fin r → Fin b → Fin (2*(a*b*c)+1),
      ∃ z : Fin r → Fin c → Fin (2*(a*b*c)+1), ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  classical
  let I := Fin a × Fin b × Fin c
  let J := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix I J (MvPolynomial J ℂ) := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then MvPolynomial.X (t,.inr (.inl j)) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inl j)) else 0
  have degree (s t : J) : ((MvPolynomial.X s : MvPolynomial J ℂ)*MvPolynomial.X t).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hm : ∀ i j, (M i j).totalDegree ≤ 2 := by
    rintro ⟨i,j,k⟩ ⟨t,v|v|v⟩ <;> simp only [M] <;> split <;> first | apply degree | simp
  have action (p q : J → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
      (M.map (MvPolynomial.eval p)).mulVec q (i,j,k) = ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
    change (∑ s : J, MvPolynomial.eval p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [M,apply_ite,ite_mul,Finset.sum_ite_eq']
    ring
  let pack (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) : J → ℂ :=
    fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))
  obtain ⟨x,y,z,hspan⟩ := h
  have hs : Function.Surjective (M.map (MvPolynomial.eval (pack x y z))).mulVec := by
    intro T
    obtain ⟨u,v,w,hu⟩ := hspan fun i j k => T (i,j,k)
    refine ⟨pack u v w,?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    exact (hu i j k).symm
  have hcard : Fintype.card I = a*b*c := by simp [I,Nat.mul_assoc]
  obtain ⟨g₀,hg₀⟩ := Grid.quadratic_matrix M hm (pack x y z) hs
  let g (s : J) : Fin (2*(a*b*c)+1) := Fin.cast (congrArg (fun n => 2*n+1) hcard) (g₀ s)
  have hg : Function.Surjective (M.map (MvPolynomial.eval (fun s => ((g s).val : ℂ)))).mulVec := hg₀
  refine ⟨fun t i => g (t,.inl i), fun t j => g (t,.inr (.inl j)), fun t k => g (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hg (fun s => T s.1 s.2.1 s.2.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)), fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (action _ q i j k)

end ResearchVerification.Friedland.BoundedGrid

#print axioms ResearchVerification.Friedland.BoundedGrid.bounded_of_witness
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Target.lean

モジュール: `Target`。復元先: `src/Target.lean`。SHA-256: `82fcfd1e068796a23e5d5f460ecfe04a19a7f36819283bdfc5db641c88d81c4b`。

```lean
import Coverage
import GridBase
import Mathlib.Algebra.Order.Floor.Div

/-!
# Rectangular H3: day-one assembly against the exact bounded-grid target

The inputs below are explicit propositions, not axioms or admitted lemmas.
This file proves that their genuine complex tangent witnesses imply the literal
official grid statement. Formalizing the individual geometric inputs remains
separate. See the manuscript's Proposition 2 and Section 4.
-/

namespace RectangularH3

open scoped Nat BigOperators

def expected (a b c : Nat) : Nat :=
  a * b * c ⌈/⌉ (a + b + c - 2)

def deficit (a b c : Nat) : Nat := a * b - expected a b c

def ComplexSpan (a b c r : Nat) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))

def GridSpan (a b c r : Nat) : Prop :=
  let D := 2 * (a * b * c) + 1
  ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- The literal official H3 target, not a generic-rank paraphrase. -/
def H3Exact : Prop :=
  ∀ a b c : Nat, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D,
    ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

/-- Reused arbitrary-three-axis grid interpolation; both the bound and
the quantifier order are exactly those of the official target. -/
theorem grid_of_complex {a b c r : Nat} (h : ComplexSpan a b c r) :
    GridSpan a b c r :=
  ResearchVerification.Friedland.BoundedGrid.bounded_of_witness h

theorem exact_iff_grid :
    H3Exact ↔ ∀ a b c : Nat, Strict a b c → GridSpan a b c (expected a b c) := by
  constructor
  · intro h a b c h₀
    exact h a b c h₀.first h₀.ordered₁ h₀.ordered₂ h₀.upper
  · intro h a b c ha hab hbc hc
    exact h a b c ⟨ha, hab, hbc, hc⟩

abbrev SpanAt (a b c : Nat) : Prop := ComplexSpan a b c (expected a b c)

/-- Exactly the sufficient-region statements required by the manuscript's
coverage theorem. This structure has no inhabitant asserted here. -/
structure PaperInputs : Prop where
  firstAxes : ∀ {a b c}, Strict a b c → a ≤ 12 → SpanAt a b c
  largeFirst : ∀ {a b c}, Strict a b c → 48 ≤ a → SpanAt a b c
  smallWide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 65 ≤ b → SpanAt a b c
  early : ∀ {a b c}, Strict a b c → c ≤ L a b + 4 → SpanAt a b c
  smallDeficit : ∀ {a b c}, Strict a b c → deficit a b c ≤ 3 * b → SpanAt a b c
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  outer : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 400 * a ≤ b → SpanAt a b c
  braid : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b → b < 400 * a →
    L a b + 5 ≤ c → c ≤ L a b + b → SpanAt a b c
  projective : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b →
    L a b + b < c → SpanAt a b c
  centered : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  upper47 : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    2 * L a b ≤ c + 5 → SpanAt a b c

theorem span_of_paper_inputs (p : PaperInputs) {a b c : Nat} (h : Strict a b c) :
    SpanAt a b c := by
  cases partition a b c (deficit a b c) with
  | firstAxes ha => exact p.firstAxes h ha
  | largeFirst ha => exact p.largeFirst h ha
  | smallWide ha ha' hb => exact p.smallWide h ha ha' hb
  | early hc => exact p.early h hc
  | smallDeficit hE => exact p.smallDeficit h hE
  | smallLower ha ha' hb hc hc' => exact p.smallLower h ha ha' hb hc hc'
  | smallUpper34 ha ha' hb hc he => exact p.smallUpper34 h ha ha' hb hc he
  | smallUpper35 ha ha' hb hb' hc he => exact p.smallUpper35 h ha ha' hb hb' hc he
  | outer ha ha' hb => exact p.outer h ha ha' hb
  | braid ha ha' hb hb' hc hc' => exact p.braid h ha ha' hb hb' hc hc'
  | projective ha ha' hb hc => exact p.projective h ha ha' hb hc
  | centered ha ha' hb hc hc' => exact p.centered h ha ha' hb hc hc'
  | upper47 ha ha' hb hc => exact p.upper47 h ha ha' hb hc

theorem official_of_paper_inputs (p : PaperInputs) : H3Exact :=
  exact_iff_grid.mpr (fun _ _ _ h => grid_of_complex (span_of_paper_inputs p h))

#print axioms grid_of_complex
#print axioms exact_iff_grid
#print axioms span_of_paper_inputs
#print axioms official_of_paper_inputs

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Plateau.lean

モジュール: `Plateau`。復元先: `src/Plateau.lean`。SHA-256: `e05e9ca1bd4d780c286a7e61aea5d75765508caab0acc23989efc86c46e84ad6`。

```lean
import Target

/-! Manuscript Lemma 4: the unchanged-rank projection step, and the
ceiling calculation at the inclusive endpoint. The boundary geometry is
not assumed or asserted here. -/

namespace RectangularH3

open scoped Nat BigOperators

theorem ceil_eq_iff {n d r : Nat} (hd : 0 < d) (hr : 0 < r) :
    n ⌈/⌉ d = r ↔ d * (r - 1) < n ∧ n ≤ d * r := by
  constructor
  · intro h
    constructor
    · by_contra! hle
      have : n ⌈/⌉ d ≤ r - 1 := (_root_.ceilDiv_le_iff_le_mul hd).2 hle
      omega
    · exact (_root_.ceilDiv_le_iff_le_mul hd).1 (le_of_eq h)
  · rintro ⟨hlo, hhi⟩
    have hu : n ⌈/⌉ d ≤ r := (_root_.ceilDiv_le_iff_le_mul hd).2 hhi
    by_contra hne
    have hh : n ⌈/⌉ d ≤ r - 1 := by omega
    have : n ≤ d * (r - 1) := (_root_.ceilDiv_le_iff_le_mul hd).1 hh
    omega

/-- Natural-number version of the interval inequalities, with denominators
cleared. In the manuscript E>0 then gives the closed interval by division. -/
theorem critical_plateau {a b c r : Nat} (h₁ : 2 ≤ a + b) (hr : 0 < r)
    (hmax : r ≤ a*b) (hd : 0 < L a b + c) :
    expected a b c = r ↔
      (r-1) * L a b < (a*b-r+1) * c ∧ (a*b-r) * c ≤ r * L a b := by
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hsplit₁ : a*b*c = (r-1)*c+(a*b-r+1)*c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hsplit₂ : a*b*c = r*c+(a*b-r)*c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hp₁ : (L a b+c)*(r-1) = (r-1)*L a b+(r-1)*c := by
    rw [Nat.mul_comm (L a b+c), Nat.mul_add]
  have hp₂ : (L a b+c)*r = r*L a b+r*c := by
    rw [Nat.mul_comm (L a b+c), Nat.mul_add]
  unfold expected
  rw [hden, ceil_eq_iff hd hr, hp₁, hp₂]
  constructor
  · rintro ⟨hlo,hhi⟩
    constructor
    · rw [hsplit₁] at hlo
      omega
    · rw [hsplit₂] at hhi
      omega
  · rintro ⟨hlo,hhi⟩
    constructor
    · rw [hsplit₁]
      omega
    · rw [hsplit₂]
      omega

/-- Coordinate projection suffices for the preserved-number-of-labels
argument; a general linear projection is not needed for this interface. -/
theorem span_project_last {a b c c' r : Nat} (hc : c' ≤ c)
    (h : ComplexSpan a b c r) : ComplexSpan a b c' r := by
  classical
  obtain ⟨x,y,z,hspan⟩ := h
  let emb : Fin c' → Fin c := Fin.castLE hc
  refine ⟨x, y, fun t k => z t (emb k), ?_⟩
  intro T
  let extended : Fin a → Fin b → Fin c → ℂ :=
    fun i j k => if hk : k.val < c' then T i j ⟨k.val,hk⟩ else 0
  obtain ⟨u,v,w,hw⟩ := hspan extended
  refine ⟨u,v,fun t k => w t (emb k), ?_⟩
  intro i j k
  simpa [extended,emb,k.isLt] using hw i j (emb k)

theorem grid_on_smaller_critical_plateau {a b c c' : Nat} (hc : c' ≤ c)
    (he : expected a b c' = expected a b c) (h : SpanAt a b c) :
    GridSpan a b c' (expected a b c') := by
  rw [he]
  exact grid_of_complex (span_project_last hc h)

/-- Arithmetic only: at the inclusive boundary the critical number of
labels is c+1. This is independent of the existence of a tangent witness. -/
theorem inclusive_expected {a b c : Nat} (ha : 4 ≤ a) (hb : a ≤ b)
    (hc : c = Upper a b) : expected a b c = c + 1 := by
  have hsplit : a*b = (a-1)*(b-1) + (a-1) + (b-1) + 1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  have hprod : a*b = L a b + c + 1 := by unfold L Upper at *; omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hd : 0 < L a b+c := by unfold L; omega
  have hcd : c ≤ L a b + c := Nat.le_add_left c (L a b)
  have hcpos : 0 < c := by
    rw [hc]
    unfold Upper
    exact Nat.mul_pos (by omega) (by omega)
  have hn : a*b*c = (L a b+c)*c+c := by rw [hprod, Nat.add_mul, Nat.one_mul]
  unfold expected
  rw [hden, ceil_eq_iff hd (by omega), Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, hn]
  constructor
  · omega
  · omega

#print axioms ceil_eq_iff
#print axioms critical_plateau
#print axioms span_project_last
#print axioms grid_on_smaller_critical_plateau
#print axioms inclusive_expected

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave107/Reverse/OfficialCore107.lean

モジュール: `OfficialCore107`。復元先: `src/OfficialCore107.lean`。SHA-256: `6ab678e9ce5c8601e0bb7bbc9df381de91152c41e9cf64f8d9f56471c4f58f48`。

```lean
import Plateau

/-! The ceiling is evaluated at the literal format.  One may project only
from a larger c having *the same* rank.  The witness is first regarded as
complex; after projection the existing interpolation theorem reselects the
smaller bounded grid, rather than silently reusing an oversized grid.
Domain P can be the whole strict interior, or the live upstream child. -/
namespace RectangularH3.Backwards107
open scoped Nat BigOperators

abbrev Scope := Nat → Nat → Nat → Prop
abbrev Goal (a b c : Nat) := GridSpan a b c (expected a b c)
def All (P : Scope) : Prop :=
  ∀ a b c, Strict a b c → P a b c → Goal a b c

/-- End of a consecutive critical-rank plateau within P. The P check is
essential if a carved-out format interrupts a plateau. -/
def Cap (P : Scope) (a b c : Nat) : Prop :=
  c + 1 < Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c

def Ends (P : Scope) : Prop :=
  ∀ a b c, Strict a b c → P a b c → Cap P a b c → Goal a b c

private theorem reach {P : Scope} {a b : Nat} (n : Nat) :
    ∀ c, Strict a b c → P a b c → Upper a b ≤ c+n →
    ∃ d, c ≤ d ∧ Strict a b d ∧ P a b d ∧ Cap P a b d ∧
      expected a b d = expected a b c := by
  induction n with
  | zero =>
    intro c hs _ hn
    have := hs.upper
    omega
  | succ n ih =>
    intro c hs hp hn
    by_cases hc : Cap P a b c
    · exact ⟨c,le_rfl,hs,hp,hc,rfl⟩
    unfold Cap at hc
    push Not at hc
    obtain ⟨h1,hp1,he⟩ := hc
    have hb := hs.ordered₂
    obtain ⟨d,hcd,hd,pd,cd,ed⟩ :=
      ih (c+1) ⟨hs.first,hs.ordered₁,by omega,h1⟩ hp1 (by omega)
    exact ⟨d,by omega,hd,pd,cd,ed.trans he⟩

theorem all_iff_ends {P : Scope} : All P ↔ Ends P := by
  constructor
  · intro h a b c hs hp _
    exact h a b c hs hp
  intro h a b c hs hp
  obtain ⟨d,hcd,hd,pd,cd,ed⟩ := reach (Upper a b) c hs hp (by omega)
  apply grid_on_smaller_critical_plateau hcd ed.symm
  obtain ⟨x,y,z,hspan⟩ := h a b d hd pd cd
  exact ⟨fun t i => ((x t i).val : ℂ), fun t j => ((y t j).val : ℂ),
    fun t k => ((z t k).val : ℂ), hspan⟩

def full : Scope := fun _ _ _ => True

theorem official_iff_ends : H3Exact ↔ Ends full := by
  rw [exact_iff_grid, ← all_iff_ends]
  exact ⟨fun h a b c hs _ => h a b c hs, fun h a b c hs => h a b c hs trivial⟩

/-- Literal four exclusions of H3.R1.H2; the H2 here is a child of H3. -/
def child : Scope := fun a b c =>
  (a,c) ≠ (4,b+1) ∧ (a,c) ≠ (5,b+1) ∧
  (∀ k : Nat, (a,b,c) ≠ (4,2*k,2*k+2)) ∧
  (∀ k : Nat, (a,b,c) ≠ (6,2*k,2*k+4))

#print axioms all_iff_ends
#print axioms official_iff_ends
end RectangularH3.Backwards107
```


### Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LeanRound127/LowDeficit/LowDeficitInterval127.lean

モジュール: `LowDeficitInterval127`。復元先: `src/LowDeficitInterval127.lean`。SHA-256: `48431d27362ef0ef16397e9eff7ba7e5bc6a86aa47c1c241d75f03f37056e670`。

```lean
import OfficialCore107

/-! Width-free low defect, not the fixed third gap.
This module only translates critical-rank intervals, including the active
early-first cutoff. Geometric conclusions are in the separate lift module. -/
namespace RectangularH3.LowDeficit127
open scoped Nat

/-- E fixes R; the open lower ceiling constraint gives a strict
inequality, translated to a floor followed by +1. -/
def liveLo (a b e : Nat) : Nat :=
  max (L a b + 5) (((a*b - e - 1) * L a b) / (e+1) + 1)

def liveHi (a b e : Nat) : Nat :=
  min (Upper a b - 1) (((a*b - e) * L a b) / e)

theorem live_iff {a b c e : Nat} (ha : 13 ≤ a) (hab : a ≤ b)
    (he : 0 < e) (hR : 0 < a*b-e) :
    (Strict a b c ∧ L a b + 5 ≤ c ∧ deficit a b c = e) ↔
      liveLo a b e ≤ c ∧ c ≤ liveHi a b e := by
  have hab2 : 2 ≤ a+b := by omega
  have hL : 0 < L a b := by unfold L; omega
  have hden : 0 < L a b+c := by omega
  have hmax : a*b-e ≤ a*b := Nat.sub_le _ _
  have hsub : a*b-(a*b-e)=e := by omega
  have hbasic := critical_plateau (a := a) (b := b) (c := c) hab2 hR hmax hden
  rw [hsub] at hbasic
  have hlow :
      ((a*b-e-1)*L a b)/(e+1)+1 ≤ c ↔ (a*b-e-1)*L a b < (e+1)*c := by
    rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by omega : 0 < e+1), Nat.mul_comm c]
  have hhigh : c ≤ ((a*b-e)*L a b)/e ↔ e*c ≤ (a*b-e)*L a b := by
    rw [Nat.le_div_iff_mul_le he, Nat.mul_comm c]
  have hUpper : 0 < Upper a b := by unfold Upper; exact Nat.mul_pos (by omega) (by omega)
  constructor
  · rintro ⟨hs,hl,hE⟩
    have hcrit : expected a b c = a*b-e := by unfold deficit at hE; omega
    obtain ⟨h₁,h₂⟩ := hbasic.mp hcrit
    exact ⟨max_le hl (hlow.mpr h₁),le_min (by have := hs.upper; omega) (hhigh.mpr h₂)⟩
  · rintro ⟨hl,hh⟩
    have hg : L a b+5 ≤ c := (le_max_left _ _).trans hl
    have hlt : b < c := by unfold L at hg; omega
    have hu : c < Upper a b := by
      have hcap := hh.trans (min_le_left _ _)
      omega
    have hcrit := hbasic.mpr
        ⟨hlow.mp ((le_max_right _ _).trans hl), hhigh.mp (hh.trans (min_le_right _ _))⟩
    exact ⟨⟨by omega,hab,hlt,hu⟩,hg,by unfold deficit; rw [hcrit,hsub]⟩

theorem critical_at_liveHi {a b c e : Nat} (ha : 13 ≤ a) (hab : a ≤ b)
    (he : 0 < e) (hR : 0 < a*b-e)
    (h : Strict a b c) (hg : L a b + 5 ≤ c) (hE : deficit a b c = e) :
    let d := liveHi a b e
    c ≤ d ∧ Strict a b d ∧ L a b + 5 ≤ d ∧ deficit a b d = e ∧
      expected a b c = expected a b d := by
  obtain ⟨hl,hh⟩ := (live_iff ha hab he hR).mp ⟨h,hg,hE⟩
  obtain ⟨h',hg',hE'⟩ := (live_iff ha hab he hR).mpr ⟨hl.trans hh,le_rfl⟩
  have hr : expected a b c = a*b-e := by unfold deficit at hE; omega
  have hr' : expected a b (liveHi a b e) = a*b-e := by unfold deficit at hE'; omega
  exact ⟨hh,h',hg',hE',hr.trans hr'.symm⟩

#print axioms live_iff
#print axioms critical_at_liveHi
end RectangularH3.LowDeficit127
```


### Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LeanRound127/LowDeficit/LowDeficitProjection127.lean

モジュール: `LowDeficitProjection127`。復元先: `src/LowDeficitProjection127.lean`。SHA-256: `b7390245ca1cc558d701d5deabd1537ff7d571296bd4230c6d2a71722c7a2f15`。

```lean
import LowDeficitInterval127

/-! Actual GridSpan handoff for width-free low deficit. The terminal
and penultimate geometric witnesses are proved in the archived
Boundary/Nodal theories; only the remaining endpoint outputs are
arguments to the wrapper. This does not assert all of SECOND/THIRD. -/
namespace RectangularH3.LowDeficit127
open scoped Nat

theorem expected_pos {a b c : Nat} (h : Strict a b c) :
    0 < expected a b c := by
  have ha := h.first
  have hab := h.ordered₁
  have hbc := h.ordered₂
  have hden : 0 < a+b+c-2 := by omega
  have hprod : 0 < a*b*c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  by_contra! hz
  unfold expected at hz
  have hzero := (_root_.ceilDiv_le_iff_le_mul hden).mp hz
  simp only [Nat.mul_zero, Nat.le_zero] at hzero
  omega

theorem long_of_low_deficit {a b c : Nat} (h : Strict a b c) (ha : 13 ≤ a)
    (hE : deficit a b c ≤ 3*b) : 3*L a b < c := by
  let r := expected a b c
  let e := deficit a b c
  have hR : 0 < r := expected_pos h
  have hab := h.ordered₁
  have hbc := h.ordered₂
  have hden : 0 < a+b+c-2 := by omega
  have hUpper : r ≤ a*b := by
    change a*b*c ⌈/⌉ (a+b+c-2) ≤ a*b
    apply (_root_.ceilDiv_le_iff_le_mul hden).mpr
    rw [Nat.mul_comm (a+b+c-2)]
    exact Nat.mul_le_mul_left (a*b) (by omega)
  have hsum : r-1+(e+1)=a*b := by dsimp [e,deficit,r]; omega
  have hL : 0 < L a b := by unfold L; omega
  have hD : 0 < L a b+c := by omega
  have hcrit := (critical_plateau (a := a) (b := b) (c := c) (r := r)
    (by omega) hR hUpper hD).mp rfl
  have hleft : (r-1)*L a b < (e+1)*c := hcrit.1
  have hStrict : a*b*L a b < (e+1)*(L a b+c) := by
    rw [←hsum,Nat.add_mul,Nat.mul_add]
    omega
  by_contra! hc
  have hlen : L a b+c ≤ 4*L a b := by omega
  have he : e+1 ≤ 3*b+1 := Nat.succ_le_succ hE
  have hprod₁ := Nat.mul_le_mul he hlen
  have hprod₂ : (3*b+1)*(4*L a b) ≤ a*b*L a b := by
    rw [←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have h13 : 13*b ≤ a*b := Nat.mul_le_mul_right b ha
    have hm : (3*b+1)*4 = 12*b+4 := by ring
    rw [hm]
    omega
  exact (not_lt_of_ge (hprod₁.trans hprod₂)) hStrict

private theorem complex_of_concrete_grid {a b c r : Nat} (h : GridSpan a b c r) :
    ComplexSpan a b c r := by
  obtain ⟨x,y,z,w⟩ := h
  exact ⟨fun t i => ((x t i).val : ℂ),fun t j => ((y t j).val : ℂ),
     fun t k => ((z t k).val : ℂ),w⟩

/-- An actual endpoint witness at any larger point of the same critical
interval suffices. Reinterpolate at the smaller dimension, rather than
reusing the endpoint's (potentially larger) integer grid. -/
theorem concrete_grid_from_live_point {a b c d e : Nat}
    (ha : 13 ≤ a) (hab : a ≤ b) (he : 0 < e) (hR : 0 < a*b-e)
    (hc : liveLo a b e ≤ c) (hcd : c ≤ d) (hd : d ≤ liveHi a b e)
    (hw : GridSpan a b d (a*b-e)) : GridSpan a b c (expected a b c) := by
  obtain ⟨_,_,hE⟩ := (live_iff ha hab he hR).mpr ⟨hc,hcd.trans hd⟩
  have hr : expected a b c = a*b-e := by unfold deficit at hE; omega
  rw [hr]
  exact grid_of_complex (span_project_last hcd (complex_of_concrete_grid hw))

#print axioms long_of_low_deficit
#print axioms concrete_grid_from_live_point
end RectangularH3.LowDeficit127
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/ContactOpen.lean

モジュール: `ContactOpen`。復元先: `src/ContactOpen.lean`。SHA-256: `1bc2b7ce7f32e206fdc981606bbd3c2d1e818f63813610ab370b8b4c815a0cf6`。

```lean
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic

/-!
# Shared parameters, not independent specializations

A certificate for a principal open is a nonzero polynomial forcing a condition
wherever it does not vanish.  The parameters are shared; a test may have its
own output and input types and need not have the same witness as another.
-/

namespace RectangularH3.Contact

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- A sufficient principal open on affine parameter space. -/
def Generic (P : (σ → K) → Prop) : Prop :=
  ∃ f : MvPolynomial σ K, f ≠ 0 ∧ ∀ x : σ → K, eval x f ≠ 0 → P x

theorem Generic.mono {P Q : (σ → K) → Prop} (h : Generic P) (f : ∀ x, P x → Q x) :
    Generic Q := by
  obtain ⟨p, hp, hw⟩ := h
  exact ⟨p, hp, fun x hx => f x (hw x hx)⟩

theorem Generic.and {P Q : (σ → K) → Prop} (h : Generic P) (g : Generic Q) :
    Generic (fun x => P x ∧ Q x) := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨q, hq, hz⟩ := g
  refine ⟨p*q, mul_ne_zero hp hq, ?_⟩
  intro x hx
  rw [map_mul] at hx
  exact ⟨hw x (left_ne_zero_of_mul hx), hz x (right_ne_zero_of_mul hx)⟩

theorem Generic.nonempty [Infinite K] {P : (σ → K) → Prop} (h : Generic P) :
    ∃ x, P x := by
  obtain ⟨p,hp,hg⟩ := h
  by_contra hn
  apply hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_contra hne
  exact hn ⟨x,hg x hne⟩

theorem generic_forall {T : Type*} [Fintype T] {P : T → (σ → K) → Prop}
    (h : ∀ t, Generic (P t)) :
    Generic (fun x => ∀ t, P t x) := by
  classical
  unfold Generic at h
  choose f hf hw using h
  refine ⟨∏ t, f t, Finset.prod_ne_zero_iff.mpr (fun t _ => hf t), ?_⟩
  intro x hx t
  rw [map_prod] at hx
  exact hw t x (Finset.prod_ne_zero_iff.mp hx t (Finset.mem_univ _))

/-- A single full-row-rank witness produces a sufficient principal open.
The determinant is never calculated: a fixed right inverse at the witness
gives a square test on this one block. -/
theorem generic_surjective {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial σ K))
    (h : ∃ x : σ → K, Function.Surjective (M.map (eval x)).mulVec) :
    Generic (fun x : σ → K => Function.Surjective (M.map (eval x)).mulVec) := by
  classical
  obtain ⟨x₀,h₀⟩ := h
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : K →+* MvPolynomial σ K)
  have hs (x : σ → K) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : K →+* MvPolynomial σ K)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show L = _ from rfl, Matrix.map_mul, hb]
  have h₁ : eval x₀ L.det = 1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det ≠ 0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  refine ⟨L.det,hn,?_⟩
  intro x hx
  rw [hs] at hx
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u, (Matrix.mulVec_mulVec _ _ _).trans hu⟩

/-- Full-rank certificates for finitely many varying-size blocks on a
common parameter space can be witnessed at a single parameter list. -/
theorem simultaneous_surjective {σ T : Type*} [Fintype T] {I J : T → Type*}
    [∀ t, Fintype (I t)] [∀ t, Fintype (J t)]
    (M : ∀ t, Matrix (I t) (J t) (MvPolynomial σ ℂ))
    (h : ∀ t, ∃ x : σ → ℂ, Function.Surjective ((M t).map (eval x)).mulVec) :
    ∃ x : σ → ℂ, ∀ t, Function.Surjective ((M t).map (eval x)).mulVec := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact (generic_forall (fun t => generic_surjective (M t) (h t))).nonempty

#print axioms simultaneous_surjective

end RectangularH3.Contact
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/ContactColumns.lean

モジュール: `ContactColumns`。復元先: `src/ContactColumns.lean`。SHA-256: `7d54273d8faf36adc3bd23694f62774a02b33b9687b2d6cb0b3d9f74080de97d`。

```lean
import ContactOpen

/-!  A common polynomial chart for independent columns and for the
uneliminated cotangent blocks of MARKED / LOWER34. -/

namespace RectangularH3.Contact
open MvPolynomial
open scoped Matrix

variable {I J σ K : Type*} [Field K] [Fintype I] [Fintype J]

theorem mulVec_injective_iff_transpose_surjective (A : Matrix I J K) :
    Function.Injective A.mulVec ↔ Function.Surjective Aᵀ.mulVec := by
  classical
  constructor
  · intro h
    have hinj : Function.Injective A.mulVecLin := h
    obtain ⟨g,hg⟩ := A.mulVecLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hinj)
    have hg' : LinearMap.toMatrix' g * A = 1 := by
      simpa only [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
        LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hg
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨(LinearMap.toMatrix' g)ᵀ,?_⟩
    rw [← Matrix.transpose_mul,hg',Matrix.transpose_one]
  · intro h
    obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
    have hleft : Bᵀ * A = 1 := by
      simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
        using congrArg Matrix.transpose hB
    intro x y hxy
    have ht := congrArg Bᵀ.mulVec hxy
    simpa only [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec] using ht

theorem generic_injective (M : Matrix I J (MvPolynomial σ K))
    (h : ∃ x : σ → K, Function.Injective (M.map (eval x)).mulVec) :
    Generic (fun x : σ → K => Function.Injective (M.map (eval x)).mulVec) := by
  have hs : ∃ x : σ → K, Function.Surjective (Mᵀ.map (eval x)).mulVec := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,(mulVec_injective_iff_transpose_surjective _).mp hx⟩
  apply (generic_surjective Mᵀ hs).mono
  intro x hx
  exact (mulVec_injective_iff_transpose_surjective _).mpr hx

/-- If a matrix in a pivot chart is obtained by clearing one denominator,
its column test can be forced generically, *together* with chart validity.
No statement that a modular nullity is constant is used. -/
theorem generic_injective_chart
    (M : Matrix I J (MvPolynomial σ K)) (D : MvPolynomial σ K)
    (B : (σ → K) → Matrix I J K)
    (hclear : ∀ x, eval x D ≠ 0 → M.map (eval x) = (eval x D) • B x)
    (h : ∃ x : σ → K, eval x D ≠ 0 ∧ Function.Injective (B x).mulVec) :
    Generic (fun x => eval x D ≠ 0 ∧ Function.Injective (B x).mulVec) := by
  obtain ⟨x,hD,hx⟩ := h
  have hd : D ≠ 0 := by intro hd; rw [hd,map_zero] at hD; exact hD rfl
  have hg : Generic (fun y : σ → K => eval y D ≠ 0) := ⟨D,hd,fun _ h => h⟩
  have hm : Function.Injective (M.map (eval x)).mulVec := by
    rw [hclear x hD]
    intro v w hvw
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at hvw
    exact hx (smul_right_injective _ hD hvw)
  apply (hg.and (generic_injective M ⟨x,hm⟩)).mono
  rintro y ⟨hy,hi⟩
  refine ⟨hy,?_⟩
  rw [hclear y hy] at hi
  intro v w hvw
  apply hi
  rw [Matrix.smul_mulVec,Matrix.smul_mulVec,hvw]

/-- A family of separately witnessed ordered tests with one shared
parameter space, allowing independent (nonzero) pivot charts. -/
theorem simultaneous_ordered_blocks [Infinite K] {T : Type*} [Fintype T]
    {U V : T → Type*} [∀ t, Fintype (U t)] [∀ t, Fintype (V t)]
    (M : ∀ t, Matrix (U t) (V t) (MvPolynomial σ K)) (D : T → MvPolynomial σ K)
    (B : ∀ t, (σ → K) → Matrix (U t) (V t) K)
    (hclear : ∀ t x, eval x (D t) ≠ 0 → (M t).map (eval x) = (eval x (D t)) • B t x)
    (h : ∀ t, ∃ x, eval x (D t) ≠ 0 ∧ Function.Injective (B t x).mulVec)
    (P : (σ → K) → Prop) (g : Generic P) :
    ∃ x, P x ∧ ∀ t, eval x (D t) ≠ 0 ∧ Function.Injective (B t x).mulVec := by
  exact (g.and (generic_forall (fun t =>
    generic_injective_chart (M t) (D t) (B t) (hclear t) (h t)))).nonempty

#print axioms simultaneous_ordered_blocks
end RectangularH3.Contact
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/Additions/NodalGeneric.lean

モジュール: `NodalGeneric`。復元先: `src/NodalGeneric.lean`。SHA-256: `ebdbeb79bf159994513920f71eff6c57f7cef853cdecb935c7e6ef66ed3796b4`。

```lean
import ContactColumns
import Mathlib.Logic.Equiv.Fintype

/-!
# A common open for direct sums of pair annihilators

At each mark require a form annihilating all radial products and both
arms of that mark.  Independence says that no nonzero list of such
forms can sum to zero.  The matrix below encodes these equations without
ever requiring a choice of a basis inside a moving kernel.
-/

namespace RectangularH3.Nodal
open MvPolynomial
noncomputable section

variable {A B R S : Type*} [Fintype A] [Fintype B]

def Ann (x : R → A → ℂ) (y : R → B → ℂ) (p : R) (F : B → A → ℂ) : Prop :=
  (∀ q : R, ∑ j, y q j * (∑ i, x q i * F j i) = 0) ∧
  (∀ i, ∑ j, y p j * F j i = 0) ∧ (∀ j, ∑ i, x p i * F j i = 0)

theorem ann_zero (x : R → A → ℂ) (y : R → B → ℂ) (p : R) : Ann x y p 0 := by
  simp [Ann]

variable [Fintype S]

def Direct (s : S → R) (x : R → A → ℂ) (y : R → B → ℂ) : Prop :=
  ∀ F : S → B → A → ℂ, (∀ t, Ann x y (s t) (F t)) →
    (∀ j i, ∑ t, F t j i = 0) → ∀ t, F t = 0

/-- One witnessed list of marks suffices for every shorter ordered test.
The pair lists may differ at this stage. -/
theorem direct_transport {T U : Type*} [Fintype T] [Fintype U]
    {s : S ↪ R} {x : R → A → ℂ} {y : R → B → ℂ}
    (h : Direct s x y) (e : U ≃ R) (u : T ↪ U)
    (hc : Fintype.card T ≤ Fintype.card S) :
    ∃ x' : U → A → ℂ, ∃ y' : U → B → ℂ, Direct u x' y' := by
  classical
  obtain ⟨f⟩ : Nonempty (T ↪ S) := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ u) (s ∘ f)
    (e.injective.comp u.injective) (s.injective.comp f.injective)
  let θ := e.trans σ
  have he (t : T) : θ (u t) = s (f t) := hσ t
  refine ⟨x ∘ θ, y ∘ θ, ?_⟩
  intro F hF hsum
  let G : S → B → A → ℂ := Function.extend f F 0
  have hg (t : T) : G (f t) = F t := f.injective.extend_apply _ _ _
  have hz (q : S) (hq : q ∉ Set.range f) : G q = 0 :=
    by unfold G; rw [Function.extend_apply' _ _ _ hq]; rfl
  have hgF (q : S) : Ann x y (s q) (G q) := by
    by_cases hq : q ∈ Set.range f
    · obtain ⟨t,rfl⟩ := hq
      rw [hg,← he]
      obtain ⟨hr,ha,hb⟩ := hF t
      refine ⟨?_,ha,hb⟩
      intro p
      obtain ⟨r,rfl⟩ := θ.surjective p
      exact hr r
    · rw [hz q hq]
      exact ann_zero _ _ _
  have hg0 (j : B) (i : A) : ∑ q, G q j i = 0 := by
    refine Eq.trans ?_ (hsum j i)
    symm
    apply Fintype.sum_of_injective f f.injective
    · intro q hq; rw [hz q hq]; rfl
    · intro t; rw [hg]
  intro t
  exact (hg t).symm.trans (h G hgF hg0 (f t))

abbrev Vars (A B R : Type*) := R × (A ⊕ B)
abbrev EqRow (A B R S : Type*) := (B × A) ⊕ (S × (R ⊕ (A ⊕ B)))

variable [DecidableEq A] [DecidableEq B] [DecidableEq S]

def test (s : S → R) :
    Matrix (EqRow A B R S) (S × B × A) (MvPolynomial (Vars A B R) ℂ) :=
  fun u (t,j,i) =>
    match u with
    | .inl (k,l) => if j = k ∧ i = l then 1 else 0
    | .inr (q,v) => if t = q then
      match v with
      | .inl p => X (p,.inr j) * X (p,.inl i)
      | .inr (.inl l) => if i = l then X (s q,.inr j) else 0
      | .inr (.inr k) => if j = k then X (s q,.inl i) else 0
      else 0

theorem test_kernel (s : S → R) (z : Vars A B R → ℂ) (f : S × B × A → ℂ) :
    ((test s).map (eval z)).mulVec f = 0 ↔
      (∀ t, Ann (fun p i => z (p,.inl i)) (fun p j => z (p,.inr j)) (s t)
        (fun j i => f (t,j,i))) ∧ (∀ j i, ∑ t, f (t,j,i) = 0) := by
  have hm (j : B) (i : A) :
      ((test s).map (eval z)).mulVec f (.inl (j,i)) = ∑ t, f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul,
      ite_and]
  have hu (t : S) (p : R) :
      ((test s).map (eval z)).mulVec f (.inr (t,.inl p)) =
      ∑ j, z (p,.inr j) * ∑ i, z (p,.inl i) * f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul,
      Finset.mul_sum,mul_assoc]
  have hv (t : S) (i : A) :
      ((test s).map (eval z)).mulVec f (.inr (t,.inr (.inl i))) =
      ∑ j, z (s t,.inr j) * f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul]
  have hw (t : S) (j : B) :
      ((test s).map (eval z)).mulVec f (.inr (t,.inr (.inr j))) =
      ∑ i, z (s t,.inl i) * f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul]
  constructor
  · intro h
    exact ⟨fun t => ⟨fun p => (hu t p).symm.trans (congrFun h _),
      fun i => (hv t i).symm.trans (congrFun h _),fun j => (hw t j).symm.trans (congrFun h _)⟩,
      fun j i => (hm j i).symm.trans (congrFun h _)⟩
  · rintro ⟨hn,hs⟩
    funext r
    rcases r with ⟨j,i⟩|⟨t,p|i|j⟩
    · exact (hm j i).trans (hs j i)
    · exact (hu t p).trans ((hn t).1 p)
    · exact (hv t i).trans ((hn t).2.1 i)
    · exact (hw t j).trans ((hn t).2.2 j)

theorem test_iff (s : S → R) (z : Vars A B R → ℂ) :
    Function.Injective ((test s).map (eval z)).mulVec ↔
      Direct s (fun p i => z (p,.inl i)) (fun p j => z (p,.inr j)) := by
  constructor
  · intro h F hF hs t
    have he := (test_kernel s z (fun (q,j,i) => F q j i)).mpr ⟨hF,hs⟩
    have hz := h (he.trans (Matrix.mulVec_zero _).symm)
    funext j i
    exact congrFun hz (t,j,i)
  · intro h u v huv
    have he : ((test s).map (eval z)).mulVec (u-v) = 0 := by
      rw [Matrix.mulVec_sub,huv,sub_self]
    obtain ⟨hF,hs⟩ := (test_kernel s z _).mp he
    apply sub_eq_zero.mp
    funext ⟨q,j,i⟩
    exact congrFun (congrFun (h _ hF hs q) j) i

theorem generic_direct [Fintype R] (s : S → R)
    (h : ∃ x : R → A → ℂ, ∃ y : R → B → ℂ, Direct s x y) :
    Contact.Generic (fun z : Vars A B R → ℂ =>
      Direct s (fun p i => z (p,.inl i)) (fun p j => z (p,.inr j))) := by
  classical
  simp_rw [← test_iff]
  apply Contact.generic_injective
  obtain ⟨x,y,hxy⟩ := h
  refine ⟨fun (p,t) => t.elim (x p) (y p), ?_⟩
  rw [test_iff]
  exact hxy

end
#print axioms generic_direct
end RectangularH3.Nodal
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanLowMemory/ProjectedLift.lean

モジュール: `ProjectedLift`。復元先: `src/ProjectedLift.lean`。SHA-256: `91ce7f3e4c5f613867079c21b8635bcbde7098ed2ad13c54e0470c2c8baa0bb5`。

```lean
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Rank via a projection and a kernel block

These are exact linear-map interfaces, with no finite-dimensional or matrix
enumeration assumptions. They let a tangent-rank proof work in a projected
target after accounting for the rows that vanish in that projection.
-/

namespace RectangularH3

section Projected

variable {K M N Q P H : Type*} [Semiring K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup Q] [Module K Q] [AddCommGroup P] [Module K P]
  [AddCommGroup H] [Module K H]

/-- Fill a target by first hitting its projection and then hitting the
remaining vector in the projection kernel. The second lift must produce
actual values of the same map, not independent abstract replacement rows. -/
theorem surjective_of_projected_and_kernel
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q)
    (hp : Function.Surjective (π.comp F))
    (hk : ∀ n ∈ LinearMap.ker π, ∃ m, F m = n) :
    Function.Surjective F := by
  intro n
  obtain ⟨m, hm⟩ := hp (π n)
  change π (F m) = π n at hm
  have hd : n - F m ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sub, hm, sub_self]
  obtain ⟨u, hu⟩ := hk (n - F m) hd
  exact ⟨u + m, by rw [map_add, hu, sub_add_cancel]⟩

/-- A commuting certificate for the kernel block. The ambient target N
never becomes a computed square matrix. The witness D can be rectangular. -/
theorem surjective_of_projected_lift
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q)
    (e : P →ₗ[K] N) (u : H →ₗ[K] M) (D : H →ₗ[K] P)
    (hp : Function.Surjective (π.comp F))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : F.comp u = e.comp D)
    (hD : Function.Surjective D) :
    Function.Surjective F := by
  refine surjective_of_projected_and_kernel F π hp ?_
  intro n hn
  rw [← he] at hn
  obtain ⟨p, hp⟩ := LinearMap.mem_range.mp hn
  obtain ⟨h, hh⟩ := hD p
  have hcomp := DFunLike.congr_fun hu h
  change F (u h) = e (D h) at hcomp
  exact ⟨u h, by rw [hcomp, hh, hp]⟩

/-- If the projection is onto, the projected and kernel conditions together
are also necessary. -/
theorem surjective_iff_projected_and_kernel
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q) (hπ : Function.Surjective π) :
    Function.Surjective F ↔
      Function.Surjective (π.comp F) ∧
      (∀ n ∈ LinearMap.ker π, ∃ m, F m = n) := by
  constructor
  · intro hF
    exact ⟨hπ.comp hF, fun n _ => hF n⟩
  · rintro ⟨hp, hk⟩
    exact surjective_of_projected_and_kernel F π hp hk

end Projected

section Triangular

variable {K X Y U V : Type*} [Semiring K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Rectangular lower triangular block map. Off-diagonal values are not
needed to certify rank, only to produce preimages. -/
theorem lower_block_surjective (A : X →ₗ[K] U) (B : X →ₗ[K] V) (D : Y →ₗ[K] V)
    (hA : Function.Surjective A) (hD : Function.Surjective D) :
    Function.Surjective (fun x : X × Y => (A x.1, B x.1 + D x.2)) := by
  rintro ⟨u, v⟩
  obtain ⟨x, hx⟩ := hA u
  obtain ⟨y, hy⟩ := hD (v - B x)
  refine ⟨(x,y), Prod.ext hx ?_⟩
  change B x + D y = v
  rw [hy, add_comm, sub_add_cancel]

end Triangular

#print axioms surjective_of_projected_and_kernel
#print axioms surjective_of_projected_lift
#print axioms surjective_iff_projected_and_kernel
#print axioms lower_block_surjective

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanLowMemory/ModularLift.lean

モジュール: `ModularLift`。復元先: `src/ModularLift.lean`。SHA-256: `16c9f93001d3b884e544511e55ff50738ac694aa5e05da43bd7cbeccf0ab1a38`。

```lean
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lift certificates from reduction modulo n to characteristic zero

No map from ZMod n into a characteristic-zero field is assumed.
The proof lifts a modular right inverse entrywise to integers and uses the
fact that a determinant reducing to 1 cannot have been zero. This avoids
choosing or computing a square ambient minor during certificate replay.
-/

namespace RectangularH3

open Matrix

section Base

variable {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  [Field F] [CharZero F]

/-- One nonzero modular determinant suffices for a nonzero characteristic-zero
determinant. There is no primality premise. -/
theorem int_det_nonzero_of_mod {p : ℕ} (A : Matrix I I ℤ)
    (h : (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    (A.map (Int.castRingHom F)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h ⊢
  intro hz
  have hcast : ((A.det : ℤ) : F) = (0 : F) := hz
  have hz' : A.det = 0 := Int.cast_eq_zero.mp hcast
  exact h (by rw [hz', map_zero])

/-- Use a modular right inverse for a possibly rectangular integer matrix.
Neither the lifted square product nor its determinant is evaluated. -/
theorem int_matrix_surjective_of_mod_rightInverse {p : ℕ} [Nontrivial (ZMod p)]
    (A : Matrix I J ℤ) (B : Matrix J I (ZMod p))
    (hAB : A.map (Int.castRingHom (ZMod p)) * B = 1) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  let B₀ : Matrix J I ℤ := B.map ZMod.cast
  have hB : B₀.map (Int.castRingHom (ZMod p)) = B := by
    ext j i
    exact ZMod.intCast_zmod_cast (B j i)
  have h₀ : ((A * B₀).map (Int.castRingHom (ZMod p))).det ≠ 0 := by
    rw [Matrix.map_mul, hB, hAB, Matrix.det_one]
    exact one_ne_zero
  have hdet : ((A * B₀).map (Int.castRingHom F)).det ≠ 0 :=
    int_det_nonzero_of_mod _ h₀
  let A' : Matrix I J F := A.map (Int.castRingHom F)
  let B' : Matrix J I F := B₀.map (Int.castRingHom F)
  have hdet' : (A' * B').det ≠ 0 := by
    simpa only [A', B', Matrix.map_mul] using hdet
  have hs : Function.Surjective (A' * B').mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet'))
  intro y
  obtain ⟨u, hu⟩ := hs y
  exact ⟨B'.mulVec u, (Matrix.mulVec_mulVec _ _ _).trans hu⟩

/-- A compact block proof of modular surjectivity can be lifted directly;
there is no need to emit the modular right inverse. -/
theorem int_matrix_surjective_of_mod {p : ℕ} [Nontrivial (ZMod p)]
    (A : Matrix I J ℤ)
    (h : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  exact int_matrix_surjective_of_mod_rightInverse A B hB

/-- Square finite-field kernel certificates imply characteristic-zero
surjectivity. Requires a field structure for the modular matrix. -/
theorem int_square_surjective_of_mod_injective {p : ℕ} [Fact p.Prime]
    (A : Matrix I I ℤ)
    (h : Function.Injective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  have hu : IsUnit (A.map (Int.castRingHom (ZMod p))) :=
    Matrix.mulVec_injective_iff_isUnit.mp h
  have hs : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hu
  exact int_matrix_surjective_of_mod (F := F) A hs

end Base

#print axioms int_det_nonzero_of_mod
#print axioms int_matrix_surjective_of_mod_rightInverse
#print axioms int_matrix_surjective_of_mod
#print axioms int_square_surjective_of_mod_injective

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanLowMemory/ProjectedTangent.lean

モジュール: `ProjectedTangent`。復元先: `src/ProjectedTangent.lean`。SHA-256: `70f36bb079191988b525623567e7957fb9a85395e2a5e5ad06bc842c6072278b`。

```lean
import ProjectedLift
import ModularLift
import Target
import Mathlib.Tactic.Ring

/-!
# Interface to the literal rectangular-H3 tangent matrix

The finite certificate can prove surjectivity of the integral tangent at its
modular coordinates by a projected front + residual test. Lifting to complex
coefficients and then to the bounded integer grid needs no ambient finite
elimination. This module does not discharge any H3 format's certificate.
-/

namespace RectangularH3

open Matrix
open scoped BigOperators

abbrev TensorIndex (a b c : Nat) := Fin a × Fin b × Fin c
abbrev ArmIndex (a b c r : Nat) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))

/-- Columns of the literal derivatives with respect to each factor
coordinate. No tensor-product bases need to be expanded by the checker. -/
def tangentMatrix {R : Type*} [Semiring R] {a b c r : Nat}
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r) R :=
  fun (i,j,k) (t,s) =>
    match s with
    | .inl h => if h = i then y t j * z t k else 0
    | .inr (.inl h) => if h = j then x t i * z t k else 0
    | .inr (.inr h) => if h = k then x t i * y t j else 0

theorem tangentMatrix_map {R S : Type*} [Semiring R] [Semiring S] {a b c r : Nat}
    (f : R →+* S)
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R) :
    (tangentMatrix x y z).map f =
      tangentMatrix (fun t i => f (x t i)) (fun t j => f (y t j)) (fun t k => f (z t k)) := by
  ext ⟨i,j,k⟩ ⟨t,s|s|s⟩ <;> simp only [Matrix.map_apply, tangentMatrix] <;>
    split <;> simp

theorem tangentMatrix_action {R : Type*} [CommSemiring R] {a b c r : Nat}
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R)
    (q : ArmIndex a b c r → R) (i : Fin a) (j : Fin b) (k : Fin c) :
    (tangentMatrix x y z).mulVec q (i,j,k) = ∑ t : Fin r,
      (q (t,.inl i) * (y t j * z t k) + x t i * (q (t,.inr (.inl j)) * z t k) +
        x t i * (y t j * q (t,.inr (.inr k)))) := by
  change (∑ s : ArmIndex a b c r, tangentMatrix x y z (i,j,k) s * q s) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [tangentMatrix, ite_mul, Finset.sum_ite_eq']
  ring

theorem complexSpan_of_tangent_matrix {a b c r : Nat}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (h : Function.Surjective (tangentMatrix x y z).mulVec) :
    ComplexSpan a b c r := by
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨q,hq⟩ := h (fun (i,j,k) => T i j k)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (tangentMatrix_action x y z q i j k)

theorem complexSpan_of_mod_tangent {a b c r p : Nat} [Nontrivial (ZMod p)]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (h : Function.Surjective (tangentMatrix x y z).mulVec) :
    ComplexSpan a b c r := by
  let x₀ : Fin r → Fin a → ℤ := fun t i => ZMod.cast (x t i)
  let y₀ : Fin r → Fin b → ℤ := fun t i => ZMod.cast (y t i)
  let z₀ : Fin r → Fin c → ℤ := fun t i => ZMod.cast (z t i)
  have hm : (tangentMatrix x₀ y₀ z₀).map (Int.castRingHom (ZMod p)) =
      tangentMatrix x y z := by
    have hx : (fun t i => Int.castRingHom (ZMod p) (x₀ t i)) = x := by
      funext t i
      exact ZMod.intCast_zmod_cast (x t i)
    have hy : (fun t i => Int.castRingHom (ZMod p) (y₀ t i)) = y := by
      funext t i
      exact ZMod.intCast_zmod_cast (y t i)
    have hz : (fun t i => Int.castRingHom (ZMod p) (z₀ t i)) = z := by
      funext t i
      exact ZMod.intCast_zmod_cast (z t i)
    rw [tangentMatrix_map, hx, hy, hz]
  have hc : Function.Surjective ((tangentMatrix x₀ y₀ z₀).map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod _ (hm ▸ h)
  rw [tangentMatrix_map] at hc
  exact complexSpan_of_tangent_matrix _ _ _ hc

/-- Projected modular certificates feed directly into the existing literal
bounded-grid theorem. Q, P and H are only the certificate spaces. -/
theorem grid_of_mod_projected_tangent {a b c r p : Nat} [Nontrivial (ZMod p)]
    {Q P H : Type*}
    [AddCommGroup Q] [Module (ZMod p) Q] [AddCommGroup P] [Module (ZMod p) P]
    [AddCommGroup H] [Module (ZMod p) H]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (π : (TensorIndex a b c → ZMod p) →ₗ[ZMod p] Q)
    (e : P →ₗ[ZMod p] (TensorIndex a b c → ZMod p))
    (u : H →ₗ[ZMod p] (ArmIndex a b c r → ZMod p)) (D : H →ₗ[ZMod p] P)
    (hp : Function.Surjective (π.comp (tangentMatrix x y z).mulVecLin))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : (tangentMatrix x y z).mulVecLin.comp u = e.comp D)
    (hD : Function.Surjective D) :
    GridSpan a b c r :=
  grid_of_complex (complexSpan_of_mod_tangent x y z
    (surjective_of_projected_lift _ π e u D hp he hu hD))

#print axioms tangentMatrix_map
#print axioms tangentMatrix_action
#print axioms complexSpan_of_tangent_matrix
#print axioms complexSpan_of_mod_tangent
#print axioms grid_of_mod_projected_tangent

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/Additions/NodalDual.lean

モジュール: `NodalDual`。復元先: `src/NodalDual.lean`。SHA-256: `063b6dbdabb24b00574315a22f8c2a82d1d0703f5100412308c57b3008aac5ec`。

```lean
import NodalGeneric
import ProjectedTangent

/-!
# Genuine shared tangent lift from a dual annihilator computation

Any covector killing all the literal tangent columns gives one bilinear
form for each label, by contraction along its third factor. These forms
annihilate all marked products and the two arms of that label.
-/
namespace RectangularH3.Nodal
noncomputable section
open scoped Matrix

variable {a b c r : ℕ}

abbrev Dual (a b c : ℕ) := Fin c → Fin b → Fin a → ℂ

def mix (u : Fin c → ℂ) (F : Dual a b c) : Fin b → Fin a → ℂ :=
  fun j i => ∑ k, u k * F k j i

theorem dual_equations (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) (f : TensorIndex a b c → ℂ)
    (hf : (tangentMatrix x y z)ᵀ.mulVec f = 0) (p : Fin r) :
    Ann x y p (mix (z p) (fun k j i => f (i,j,k))) := by
  have hrad (q : Fin r) (k : Fin c) :
      ∑ j, y q j * ∑ i, x q i * f (i,j,k) = 0 := by
    have h := congrFun hf (q,.inr (.inr k))
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type, Matrix.transpose_apply,
      tangentMatrix,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Pi.zero_apply] at h
    rw [Finset.sum_comm] at h
    simp_rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro j _
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  refine ⟨?_,?_,?_⟩
  · intro q
    simp only [mix,Finset.mul_sum]
    simp_rw [show ∀ j i k, y q j * (x q i * (z p k * f (i,j,k))) =
      z p k * (y q j * (x q i * f (i,j,k))) from fun _ _ _ => by ring]
    calc
      _ = ∑ j, ∑ k, ∑ i, z p k * (y q j * (x q i * f (i,j,k))) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
      _ = 0 := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum,hrad,mul_zero,Finset.sum_const_zero]
  · intro i
    have h := congrFun hf (p,.inl i)
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type, tangentMatrix,
      ite_mul,Finset.sum_ite_eq] at h
    simpa only [mix,Finset.mul_sum,mul_assoc] using h
  · intro j
    have h := congrFun hf (p,.inr (.inl j))
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,tangentMatrix,
      ite_mul,Finset.sum_ite_eq] at h
    simpa only [mix,Finset.mul_sum,mul_assoc] using h

theorem span_of_dual (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ)
    (h : ∀ F : Dual a b c, (∀ p, Ann x y p (mix (z p) F)) → F = 0) :
    ComplexSpan a b c r := by
  apply complexSpan_of_tangent_matrix x y z
  apply (Contact.mulVec_injective_iff_transpose_surjective (tangentMatrix x y z)ᵀ).mp
  intro u v huv
  have he : (tangentMatrix x y z)ᵀ.mulVec (u-v) = 0 := by
    rw [Matrix.mulVec_sub,huv,sub_self]
  have hz := h _ (dual_equations x y z _ he)
  apply sub_eq_zero.mp
  funext ⟨i,j,k⟩
  exact congrFun (congrFun (congrFun hz k) j) i

end
#print axioms span_of_dual
end RectangularH3.Nodal
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/Additions/NodalContact.lean

モジュール: `NodalContact`。復元先: `src/NodalContact.lean`。SHA-256: `7b5f19fce57178b9b148c0e28a68dd96ffb75f6e6114d37c5d9e3b3078c755d7`。

```lean
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# The codimension-one residual: an explicit nodal configuration

Put a = n+3, b = m+1. The (n+2)m product labels are (i,j).
In the first factor use the coefficients of (X-j)X^i, except at i=1
where the vector is the coefficient list of (X-j)(X-ρ(j)). The second
factor is e_{j+1}−i e₀. Here ρ is the cyclic successor on m≥3 columns.

For a form singular at (i,j) and vanishing at all labels, the zeroth
column is proportional to evaluation at j. At i=1 it must in fact vanish;
the remaining form is supported only at column ρ(j)+1. At i=0, if the
zeroth column vanishes, the whole form is zero.
-/

namespace RectangularH3.Nodal
noncomputable section

abbrev Lab (n m : ℕ) := Fin (n+2) × Fin m
abbrev Form (n m : ℕ) := Fin (m+1) → Fin (n+3) → ℂ
abbrev Mark (n m : ℕ) := Fin (n+3) ⊕ Fin m

variable {n m : ℕ}

def node {k : ℕ} (j : Fin k) : ℂ := (j.val : ℂ)

theorem node_inj {k : ℕ} : Function.Injective (node (k := k)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

theorem node_ne {k : ℕ} {i j : Fin k} (h : i ≠ j) : node i - node j ≠ 0 :=
  sub_ne_zero.mpr (fun e => h (node_inj e))

def delta (u : Fin (n+3) → ℂ) (i : Fin (n+2)) (j : Fin m) : ℂ :=
  u i.succ - node j * u i.castSucc

def diff (u : Fin (n+3) → ℂ) (i : Fin (n+2)) (j : Fin m) : ℂ :=
  delta u i j - if i = 1 then node (finRotate m j) * delta u 0 j else 0

structure Singular (F : Form n m) (p : Lab n m) : Prop where
  radial : ∀ i j, diff (F j.succ) i j = node i * diff (F 0) i j
  first : ∀ k, F p.2.succ k = node p.1 * F 0 k
  second : ∀ k, diff (F k) p.1 p.2 = 0

theorem zero_ne_one_idx : (0 : Fin (n+2)) ≠ 1 := by simp

theorem diff_zero (u : Fin (n+3) → ℂ) (j : Fin m) :
    diff u 0 j = u 1 - node j * u 0 := by
  rw [diff,if_neg zero_ne_one_idx,sub_zero]
  rfl

theorem diff_one (u : Fin (n+3) → ℂ) (j : Fin m) :
    diff u 1 j = u 2 - node j * u 1 - node (finRotate m j) * (u 1 - node j * u 0) := by
  rw [diff,if_pos rfl]
  rfl

theorem diff_scale (u v : Fin (n+3) → ℂ) (i : Fin (n+2)) (j : Fin m)
    (α : ℂ) (h : ∀ k, u k = α * v k) : diff u i j = α * diff v i j := by
  unfold diff delta
  simp only [h]
  split <;> ring

theorem diff_vanish (u : Fin (n+3) → ℂ) (j : Fin m)
    (h : ∀ i, diff u i j = 0) (k : Fin (n+3)) :
    u k = u 0 * node j ^ k.val := by
  have hz : delta u 0 j = 0 := by
    simpa only [diff,if_neg zero_ne_one_idx,sub_zero] using h 0
  have hc (i : Fin (n+2)) : u i.succ = node j * u i.castSucc := by
    have hh := h i
    rw [diff,hz,mul_zero,ite_self,sub_zero] at hh
    exact sub_eq_zero.mp hh
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [hc i,ih,Fin.val_succ,Fin.val_castSucc,pow_succ]
    ring

theorem Singular.base {F : Form n m} {p : Lab n m} (h : Singular F p) (k : Fin (n+3)) :
    F 0 k = F 0 0 * node p.2 ^ k.val := by
  apply diff_vanish _ _
  intro i
  by_cases hi : i = p.1
  · subst i; exact h.second 0
  have he := (h.radial i p.2).symm.trans (diff_scale _ _ _ _ _ h.first)
  exact (mul_eq_zero.mp (show (node i-node p.1)*diff (F 0) i p.2 = 0 by
    rw [sub_mul,he,sub_self])).resolve_left (node_ne hi)

theorem Singular.cols {F : Form n m} {p : Lab n m} (h : Singular F p)
    (hz : F 0 0 = 0) (j : Fin m) (k : Fin (n+3)) :
    F j.succ k = F j.succ 0 * node j ^ k.val := by
  apply diff_vanish _ _
  intro i
  rw [h.radial]
  have hb (t) : F 0 t = 0 := by rw [h.base t,hz,zero_mul]
  simp only [diff,delta,hb,mul_zero,sub_zero,ite_self]

theorem rotate_ne (hm : 3 ≤ m) (j : Fin m) :
    j ≠ finRotate m j ∧ j ≠ finRotate m (finRotate m j) := by
  have : NeZero m := ⟨by omega⟩
  rw [finRotate_apply,finRotate_apply]
  have h1 : (0 : Fin m) ≠ 1 := by
    intro h; have ht := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at ht
  have h2 : (0 : Fin m) ≠ 1 + 1 := by
    intro h; have ht := congrArg Fin.val h
    simp [Fin.val_add,Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt (show 2 < m by omega)] at ht
  constructor
  · intro h
    exact h1 (add_left_cancel ((add_zero _).trans h))
  · intro h
    rw [add_assoc] at h
    exact h2 (add_left_cancel ((add_zero _).trans h))

theorem diff_shift (u : Fin (n+3) → ℂ) (j : Fin m) :
    diff u 1 j = diff u 1 (finRotate m j) +
    (node (finRotate m (finRotate m j)) - node j) * diff u 0 (finRotate m j) := by
  rw [diff_one,diff_one,diff_zero]
  ring

theorem second_base {F : Form n m} {j : Fin m} (hm : 3 ≤ m)
    (h : Singular F (1,j)) : F 0 0 = 0 := by
  let k := finRotate m j
  have he := h.second k.succ
  change diff (F k.succ) 1 j = 0 at he
  rw [diff_shift, h.radial, h.radial] at he
  have hn0 : node (0 : Fin (n+2)) = 0 := by simp [node]
  have hn1 : node (1 : Fin (n+2)) = 1 := by simp [node]
  rw [hn0,hn1,zero_mul,mul_zero,add_zero,one_mul] at he
  rw [diff_one] at he
  have h1 : F 0 1 = F 0 0 * node j := by
    simpa using h.base 1
  have h2 : F 0 2 = F 0 0 * node j ^ 2 := by
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (show 2 < n+3 by omega)] using h.base 2
  rw [h1,h2] at he
  have hp : F 0 0 * ((node j-node k)*(node j-node (finRotate m k))) = 0 := by
    refine Eq.trans ?_ he
    unfold k
    ring
  exact (mul_eq_zero.mp hp).resolve_right
    (mul_ne_zero (node_ne (rotate_ne hm j).1) (node_ne (rotate_ne hm j).2))

theorem first_zero {F : Form n m} {j : Fin m}
    (h : Singular F (0,j)) (hz : F 0 0 = 0) : F = 0 := by
  funext k i
  change F k i = 0
  cases k using Fin.cases with
  | zero => rw [h.base,hz,zero_mul]
  | succ k =>
    by_cases hk : k = j
    · subst k; rw [h.first i,h.base,hz,zero_mul,mul_zero]
    have he := h.second k.succ
    change diff (F k.succ) 0 j = 0 at he
    rw [diff_zero,h.cols hz k 1,Fin.val_one,pow_one] at he
    have hp : F k.succ 0 * (node k - node j) = 0 := by
      rw [mul_sub,mul_comm (F k.succ 0) (node j)]
      exact he
    rw [h.cols hz, (mul_eq_zero.mp hp).resolve_right (node_ne hk), zero_mul]

theorem second_zero {F : Form n m} {j k : Fin m} (hm : 3 ≤ m)
    (h : Singular F (1,j)) (hk : k ≠ finRotate m j) (i : Fin (n+3)) :
    F k.succ i = 0 := by
  have hz := second_base hm h
  by_cases hj : k = j
  · subst k; rw [h.first i,h.base,hz,zero_mul,mul_zero]
  have he := h.second k.succ
  change diff (F k.succ) 1 j = 0 at he
  rw [diff_one,h.cols hz k 1,h.cols hz k 2] at he
  have cv : (2 : Fin (n+3)).val = 2 :=
    Nat.mod_eq_of_lt (show 2 < n+3 by omega)
  rw [cv,Fin.val_one,pow_one] at he
  have hp : F k.succ 0 * ((node k-node j)*(node k-node (finRotate m j))) = 0 := by
    refine Eq.trans ?_ he
    ring
  rw [h.cols hz, (mul_eq_zero.mp hp).resolve_right
    (mul_ne_zero (node_ne hj) (node_ne hk)),zero_mul]

end
end RectangularH3.Nodal
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/Additions/NodalIndependent.lean

モジュール: `NodalIndependent`。復元先: `src/NodalIndependent.lean`。SHA-256: `300937eb8253eb1ea232b3fe7f5cfd9e8640dff954c27b2a991b44315d0aaf17`。

```lean
import NodalContact

/-! The w ordinary marks and m exceptional marks have independent
annihilator spaces. This is a direct sum assertion, not just a bound on
the dimension of each individual space. -/

namespace RectangularH3.Nodal
noncomputable section

variable {n m w : ℕ}

def marked (h : w ≤ m) : (Fin w ⊕ Fin m) ↪ Lab n m where
  toFun q := q.elim (fun i => (0,Fin.castLE h i)) (fun j => (1,j))
  inj' := by
    rintro (i|i) (j|j) hq
    · exact congrArg Sum.inl ((Fin.castLEEmb h).injective (congrArg Prod.snd hq))
    · exact False.elim (zero_ne_one_idx (n:=n) (congrArg Prod.fst hq))
    · exact False.elim (zero_ne_one_idx (n:=n) (congrArg Prod.fst hq.symm))
    · exact congrArg Sum.inr (congrArg Prod.snd hq)

/-- The exact direct sum for this ordered list of w+m contacts. -/
theorem independent (h : w ≤ m) (ha : w ≤ n+3) (hm : 3 ≤ m) (F : Fin w ⊕ Fin m → Form n m)
    (hs : ∀ p, Singular (F p) (marked h p))
    (he : ∀ k i, ∑ p, F p k i = 0) : ∀ p, F p = 0 := by
  have hl (i : Fin w) : Singular (F (.inl i)) (0,Fin.castLE h i) := hs _
  have hr (j : Fin m) : Singular (F (.inr j)) (1,j) := hs _
  have hbase (j : Fin m) (i) : F (.inr j) 0 i = 0 := by
    rw [(hr j).base i,second_base hm (hr j),zero_mul]
  have hv : (fun q : Fin w => F (.inl q) 0 0) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun q : Fin w => node (Fin.castLE h q))
      (node_inj.comp (Fin.castLEEmb h).injective)
    intro i
    have hh := he 0 (Fin.castLE ha i)
    rw [Fintype.sum_sum_type] at hh
    simp only [hbase,Finset.sum_const_zero,add_zero] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro q _
    exact ((hl q).base (Fin.castLE ha i)).symm
  have hz (i : Fin w) : F (.inl i) = 0 :=
    first_zero (hl i) (congrFun hv i)
  rintro (i|j)
  · exact hz i
  funext k i
  change F (.inr j) k i = 0
  cases k using Fin.cases with
  | zero => exact hbase j i
  | succ k =>
    by_cases hk : k = finRotate m j
    · have hh := he k.succ i
      rw [Fintype.sum_sum_type] at hh
      simp only [hz,Pi.zero_apply,Finset.sum_const_zero,zero_add] at hh
      rw [Finset.sum_eq_single j] at hh
      · exact hh
      · intro q _ hq
        exact second_zero hm (hr q)
          (fun e => hq ((finRotate m).injective (e.symm.trans hk))) i
      · simp
    · exact second_zero hm (hr j) hk i

end
#print axioms independent
end RectangularH3.Nodal
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/Additions/NodalWitness.lean

モジュール: `NodalWitness`。復元先: `src/NodalWitness.lean`。SHA-256: `c4199d088447d4c22703c9967542dac4fba13e15ba4d56d37a197e553e3d7150`。

```lean
import NodalIndependent
import NodalGeneric

/-! Realize the difference functionals as the two arms of genuine product
points, and transfer the direct sum property to arbitrary label sets. -/
namespace RectangularH3.Nodal
noncomputable section

variable {n m w : ℕ}

def atom {d : ℕ} (u v : Fin d) : ℂ := if u = v then 1 else 0

def coeff (i : Fin (n+2)) (j : Fin m) (v : Fin (n+3)) : ℂ :=
  atom i.succ v - node j * atom i.castSucc v

def Xlist (p : Lab n m) (v : Fin (n+3)) : ℂ :=
  coeff p.1 p.2 v -
    if p.1 = 1 then node (finRotate m p.2) * coeff 0 p.2 v else 0

def Ylist (p : Lab n m) (v : Fin (m+1)) : ℂ :=
  atom p.2.succ v - node p.1 * atom 0 v

theorem coeff_dot (i : Fin (n+2)) (j : Fin m) (u : Fin (n+3) → ℂ) :
    ∑ v, coeff i j v * u v = delta u i j := by
  simp [coeff,atom,sub_mul,Finset.sum_sub_distrib,ite_mul,delta]

theorem X_dot (p : Lab n m) (u : Fin (n+3) → ℂ) :
    ∑ v, Xlist p v * u v = diff u p.1 p.2 := by
  unfold Xlist diff
  by_cases h : p.1 = 1
  · simp only [if_pos h,sub_mul,Finset.sum_sub_distrib,coeff_dot,mul_assoc,
      ← Finset.mul_sum]
  · simp only [if_neg h,sub_zero,coeff_dot]

theorem Y_dot (p : Lab n m) (u : Fin (m+1) → ℂ) :
    ∑ v, Ylist p v * u v = u p.2.succ - node p.1 * u 0 := by
  simp [Ylist,atom,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem direct_nodal (h : w ≤ m) (ha : w ≤ n+3) (hm : 3 ≤ m) :
    Direct (marked (n := n) h) Xlist Ylist := by
  intro F hF hsum
  apply independent h ha hm F _ hsum
  intro p
  obtain ⟨hr,hx,hy⟩ := hF p
  constructor
  · intro i j
    have he := hr (i,j)
    simp only [X_dot,Y_dot] at he
    exact sub_eq_zero.mp he
  · intro i
    have he := hx i
    rw [Y_dot _ (fun j => F p j i)] at he
    exact sub_eq_zero.mp he
  · intro j
    simpa only [X_dot] using hy j

theorem direct_list {U T : Type*} [Fintype U] [Fintype T] (h : w ≤ m) (ha : w ≤ n+3) (hm : 3 ≤ m)
    (hc : Fintype.card U = (n+2)*m) (s : T ↪ U)
    (ht : Fintype.card T ≤ w+m) :
    ∃ x : U → Fin (n+3) → ℂ, ∃ y : U → Fin (m+1) → ℂ, Direct s x y := by
  let e : U ≃ Lab n m := Fintype.equivOfCardEq (by simp [Lab,hc])
  apply direct_transport (direct_nodal h ha hm) e s
  simpa only [Fintype.card_sum,Fintype.card_fin] using ht

end
#print axioms direct_nodal
#print axioms direct_list
end RectangularH3.Nodal
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/Additions/NodalAssembly.lean

モジュール: `NodalAssembly`。復元先: `src/NodalAssembly.lean`。SHA-256: `8d4f3426ad340d7645ce1688cfab0a1745f9f847bc65dd6166a49bd7fe686c06`。

```lean
import NodalDual
import NodalWitness

/-! Pack c singleton owners into r−c independent donor groups. The same
point list serves every group; the donor has third factor minus the sum
of the coordinate vectors of its group. -/
namespace RectangularH3.Nodal
noncomputable section

variable {n m c r d w : ℕ}

theorem nodal_span (h : w ≤ m) (ha : w ≤ n+3) (hm : 3 ≤ m) (hr : r = (n+2)*m)
    (hd : c+d = r) (hcost : c ≤ d * (w+m-1)) :
    ComplexSpan (n+3) (m+1) c r := by
  classical
  obtain ⟨slot⟩ : Nonempty (Fin c ↪ (Fin d × Fin (w+m-1))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcost)
  let g := fun k : Fin c => (slot k).1
  let B (t : Fin d) := {k : Fin c // g k = t}
  let lab : (Fin c ⊕ Fin d) ≃ Fin r := Fintype.equivOfCardEq (by simp [hd])
  let s (t : Fin d) : Option (B t) ↪ Fin r :=
    ⟨fun q => lab (q.elim (.inr t) (fun k => .inl k.val)), by
      intro q p hh
      have he := lab.injective hh
      cases q <;> cases p <;> simp_all only [Option.elim,Sum.inl.injEq,
        reduceCtorEq,Subtype.val_inj]⟩
  have hc (t : Fin d) : Fintype.card (Option (B t)) ≤ w+m := by
    let e : B t ↪ Fin (w+m-1) := ⟨fun k => (slot k.val).2, by
      intro i j hij
      exact Subtype.ext (slot.injective (Prod.ext (i.property.trans j.property.symm) hij))⟩
    have hle := Fintype.card_le_of_embedding e
    rw [Fintype.card_fin] at hle
    rw [Fintype.card_option]
    omega
  have hh (t : Fin d) := generic_direct (s t)
    (direct_list h ha hm (by rw [Fintype.card_fin,hr]) (s t) (hc t))
  obtain ⟨z₀,hz₀⟩ := (Contact.generic_forall hh).nonempty
  let x : Fin r → Fin (n+3) → ℂ := fun p i => z₀ (p,.inl i)
  let y : Fin r → Fin (m+1) → ℂ := fun p j => z₀ (p,.inr j)
  let z : Fin r → Fin c → ℂ := fun p k => (lab.symm p).elim
    (fun l => if k = l then 1 else 0) (fun t => if g k = t then -1 else 0)
  apply span_of_dual x y z
  intro F hF
  have hlocal (t : Fin d) (k : B t) : F k.val = 0 := by
    let G (q : Option (B t)) := mix (z (s t q)) F
    have hg (q : Option (B t)) : Ann x y (s t q) (G q) := hF _
    have ho (l : B t) : G (some l) = F l.val := by
      funext j i
      change mix (z (lab (.inl l.val))) F j i = _
      simp [mix,z,ite_mul]
    have hsum (j : Fin (m+1)) (i : Fin (n+3)) : ∑ q, G q j i = 0 := by
      rw [Fintype.sum_option]
      simp only [ho]
      have he : (∑ k : B t, F k.val j i) =
          ∑ k : Fin c, if g k = t then F k j i else 0 := by
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype (p := fun k => g k = t)
          (Finset.univ.filter (fun k => g k = t)) (by simp) (fun k => F k j i)).symm
      rw [he]
      change mix (z (lab (.inr t))) F j i + _ = 0
      simp only [mix,z,lab.symm_apply_apply,Sum.elim_inr,← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro q _
      by_cases hq : g q = t <;> simp [hq]
    exact (ho k).symm.trans (hz₀ t G hg hsum (some k))
  funext k
  exact hlocal (g k) ⟨k,rfl⟩

end
#print axioms nodal_span
end RectangularH3.Nodal
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/SliceOpen.lean

モジュール: `SliceOpen`。復元先: `src/SliceOpen.lean`。SHA-256: `d1ac84fa2c3c54295cce97118e67fcba12e18e6e384b49ce504ecb574a72b201`。

```lean
import ContactOpen

/-!
# Genuine two-arm slices plus common third-arm products

At a fixed third-coordinate slice, `owner` indexes t distinguished labels.
Their pair tangents are available in this slice, while all r original pair
products are available through third-arm variations. For one slice we
exhibit a coordinate specialization. All slices subsequently use one
shared list of factors, not the separately specialized lists.
-/

namespace RectangularH3.Boundary
open MvPolynomial

abbrev PairVar (a b r : ℕ) := Fin r × (Fin a ⊕ Fin b)
abbrev SliceCol (a b r t : ℕ) := (Fin t × (Fin a ⊕ Fin b)) ⊕ Fin r

variable {a b r t : ℕ}

noncomputable def sliceMatrix (a b : ℕ) (owner : Fin t ↪ Fin r) :
    Matrix (Fin a × Fin b) (SliceCol a b r t) (MvPolynomial (PairVar a b r) ℂ) :=
  fun (i,j) s => match s with
    | .inl (d,.inl u) => if i = u then X (owner d, .inr j) else 0
    | .inl (d,.inr v) => if j = v then X (owner d, .inl i) else 0
    | .inr p => X (p, .inl i) * X (p, .inr j)

/-- This criterion does not construct a determinant or run elimination. -/
theorem surjective_of_coordinate_columns {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (M : Matrix I J ℂ)
    (h : ∀ v, ∃ u, ∀ w, M w u = if w = v then 1 else 0) :
    Function.Surjective M.mulVec := by
  classical
  choose u hu using h
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  let B : Matrix J I ℂ := fun j i => if j = u i then 1 else 0
  refine ⟨B, ?_⟩
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa only [B, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    using hu k i

private theorem two_arms_identity {I J : Type*} [DecidableEq I] [DecidableEq J]
    (i u : I) (j v : J) :
    (if i = u then (if j = v then (1 : ℂ) else 0) else 0) =
      if (i,j) = (u,v) then 1 else 0 := by
  by_cases hi : i = u <;> by_cases hj : j = v <;> simp [hi,hj]

/-- The exact cost of this coordinate specialization is just one label
per uncovered cell, disjoint from the owners of the two-arm crosses. -/
theorem one_slice (owner : Fin t ↪ Fin r) (ha : t ≤ a) (hb : t ≤ b)
    (hn : (a - t) * (b - t) ≤ r - t) :
    ∃ x : PairVar a b r → ℂ,
      Function.Surjective ((sliceMatrix a b owner).map (eval x)).mulVec := by
  classical
  let ia : Fin t ↪ Fin a := Fin.castLEEmb ha
  let ib : Fin t ↪ Fin b := Fin.castLEEmb hb
  let U : Set (Fin a) := (Set.range ia)ᶜ
  let V : Set (Fin b) := (Set.range ib)ᶜ
  let W : Set (Fin r) := (Set.range owner)ᶜ
  have hcard : Fintype.card (U × V) ≤ Fintype.card W := by
    simpa only [U,V,W,Fintype.card_prod,Fintype.card_compl_set,Fintype.card_range,
      Fintype.card_fin] using hn
  obtain ⟨e⟩ : Nonempty ((U × V) ↪ W) := Function.Embedding.nonempty_of_card_le hcard
  let normal : U × V ↪ Fin r := e.trans (Function.Embedding.subtype (· ∈ W))
  have hnfree (s : U × V) : normal s ∉ Set.range owner := (e s).property
  let δ (u : Fin a) (v : Fin b) (p : Fin a ⊕ Fin b) : ℂ :=
    p.elim (fun i => if i = u then 1 else 0) (fun j => if j = v then 1 else 0)
  let g : Fin r → (Fin a ⊕ Fin b) → ℂ :=
    Function.extend normal (fun s => δ s.1.val s.2.val) (fun _ _ => 0)
  let z : Fin r → (Fin a ⊕ Fin b) → ℂ :=
    Function.extend owner (fun d => δ (ia d) (ib d)) g
  have ho (d : Fin t) : z (owner d) = δ (ia d) (ib d) :=
    owner.injective.extend_apply _ _ _
  have hnorm (s : U × V) : z (normal s) = δ s.1.val s.2.val := by
    unfold z
    rw [Function.extend_apply' _ _ _ (hnfree s)]
    exact normal.injective.extend_apply _ _ _
  let vals : PairVar a b r → ℂ := fun (q,s) => z q s
  refine ⟨vals, surjective_of_coordinate_columns _ ?_⟩
  rintro ⟨u,v⟩
  by_cases hu : u ∈ Set.range ia
  · obtain ⟨d,rfl⟩ := hu
    refine ⟨.inl (d,.inr v), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply, sliceMatrix, apply_ite, eval_X, map_zero, vals, ho, δ,
      Sum.elim_inl]
    by_cases hi : i = ia d <;> by_cases hj : j = v <;> simp [hi,hj]
  by_cases hv : v ∈ Set.range ib
  · obtain ⟨d,rfl⟩ := hv
    refine ⟨.inl (d,.inl u), ?_⟩
    rintro ⟨i,j⟩
    simp only [Matrix.map_apply, sliceMatrix, apply_ite, eval_X, map_zero, vals, ho, δ,
      Sum.elim_inr]
    by_cases hi : i = u <;> by_cases hj : j = ib d <;> simp [hi,hj]
  let s : U × V := (⟨u,hu⟩,⟨v,hv⟩)
  refine ⟨.inr (normal s), ?_⟩
  rintro ⟨i,j⟩
  simp only [Matrix.map_apply, sliceMatrix, map_mul, eval_X, vals, hnorm, δ, Sum.elim_inl,
    Sum.elim_inr]
  change (if i = u then (1 : ℂ) else 0) * (if j = v then 1 else 0) = _
  rw [ite_mul,one_mul,zero_mul]
  exact two_arms_identity i u j v

/-- The marked point coordinates are shared by the entire family. -/
theorem shared_slices {c : ℕ} (owner : Fin c → (Fin t ↪ Fin r))
    (ha : t ≤ a) (hb : t ≤ b) (hn : (a-t)*(b-t) ≤ r-t) :
    ∃ x : PairVar a b r → ℂ, ∀ k : Fin c,
      Function.Surjective ((sliceMatrix a b (owner k)).map (eval x)).mulVec := by
  apply Contact.simultaneous_surjective (I := fun _ : Fin c => Fin a × Fin b)
    (J := fun _ => SliceCol a b r t) (fun k => sliceMatrix a b (owner k))
  exact fun k => one_slice (owner k) ha hb hn

#print axioms one_slice
#print axioms shared_slices

end RectangularH3.Boundary
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/SliceLift.lean

モジュール: `SliceLift`。復元先: `src/SliceLift.lean`。SHA-256: `7a286adfd57ef9beaf410e98ab648991912164aef0f8121dd132a15136b38832`。

```lean
import SliceOpen
import Target

/-!
# From simultaneous slice matrices to the literal three-arm map

Select t disjoint labels at each third-coordinate slice. Their third
factors are the corresponding basis vectors. The other third factors
may be zero: every pair product is still available in the third arm.
The choice of u and v extends along one embedding of ALL the assigned
slots, so one tuple of velocities solves all slices at once.
-/

namespace RectangularH3.Boundary
open MvPolynomial

variable {a b c r t : ℕ}

theorem slice_action (o : Fin t ↪ Fin r)
    (x : PairVar a b r → ℂ) (q : SliceCol a b r t → ℂ)
    (i : Fin a) (j : Fin b) :
    ((sliceMatrix a b o).map (eval x)).mulVec q (i,j) =
       (∑ d : Fin t, (q (.inl (d,.inl i)) * x (o d,.inr j) +
                      x (o d,.inl i) * q (.inl (d,.inr j)))) +
        ∑ p : Fin r, x (p,.inl i) * (x (p,.inr j) * q (.inr p)) := by
  change (∑ s : SliceCol a b r t, eval x (sliceMatrix a b o (i,j) s) * q s) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro d _
    rw [Fintype.sum_sum_type]
    simp only [sliceMatrix, apply_ite, eval_X, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [mul_comm (x (o d,.inr j))]
  · simp only [sliceMatrix, map_mul, eval_X, mul_assoc]

/-- Allocate t private labels in each of c slices. -/
theorem rectangular_slices (ha : t ≤ a) (hb : t ≤ b)
    (hslots : c*t ≤ r) (hn : (a-t)*(b-t) ≤ r-t) :
    ComplexSpan a b c r := by
  classical
  obtain ⟨slot⟩ : Nonempty ((Fin c × Fin t) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hslots)
  let o : Fin c → (Fin t ↪ Fin r) :=
    fun k => ⟨fun d => slot (k,d), fun _ _ h => congrArg Prod.snd (slot.injective h)⟩
  obtain ⟨p,hp⟩ := shared_slices o ha hb hn
  let x : Fin r → Fin a → ℂ := fun s i => p (s,.inl i)
  let y : Fin r → Fin b → ℂ := fun s j => p (s,.inr j)
  let z : Fin r → Fin c → ℂ := fun s k => if s ∈ Set.range (o k) then 1 else 0
  refine ⟨x,y,z,?_⟩
  intro T
  have hs (k : Fin c) : ∃ q : SliceCol a b r t → ℂ,
      ((sliceMatrix a b (o k)).map (eval p)).mulVec q =
        (fun ij => T ij.1 ij.2 k) := hp k _
  choose q hq using hs
  let u : Fin r → Fin a → ℂ := Function.extend slot
    (fun kd i => q kd.1 (.inl (kd.2,.inl i))) (fun _ _ => 0)
  let v : Fin r → Fin b → ℂ := Function.extend slot
    (fun kd j => q kd.1 (.inl (kd.2,.inr j))) (fun _ _ => 0)
  let w : Fin r → Fin c → ℂ := fun s k => q k (.inr s)
  have hu (k : Fin c) (d : Fin t) (i : Fin a) :
      u (o k d) i = q k (.inl (d,.inl i)) := by
    change u (slot (k,d)) i = _
    unfold u
    rw [slot.injective.extend_apply]
  have hv (k : Fin c) (d : Fin t) (j : Fin b) :
      v (o k d) j = q k (.inl (d,.inr j)) := by
    change v (slot (k,d)) j = _
    unfold v
    rw [slot.injective.extend_apply]
  refine ⟨u,v,w,?_⟩
  intro i j k
  rw [Finset.sum_add_distrib]
  have hm := congrFun (hq k) (i,j)
  rw [slice_action] at hm
  refine hm.symm.trans (congrArg (· + ∑ s : Fin r, x s i * (y s j * w s k)) ?_)
  apply Fintype.sum_of_injective (o k) (o k).injective
  · intro s hs
    have hz : z s k = 0 := if_neg hs
    simp only [hz,mul_zero,add_zero]
  · intro d
    have hz : z (o k d) k = 1 := if_pos (Set.mem_range_self d)
    rw [hu,hv,hz,mul_one,mul_one]

theorem rectangular_slices_grid (ha : t ≤ a) (hb : t ≤ b)
    (hslots : c*t ≤ r) (hn : (a-t)*(b-t) ≤ r-t) :
    GridSpan a b c r :=
  grid_of_complex (rectangular_slices ha hb hslots hn)

#print axioms slice_action
#print axioms rectangular_slices
#print axioms rectangular_slices_grid

end RectangularH3.Boundary
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/BoundaryPlateau.lean

モジュール: `BoundaryPlateau`。復元先: `src/BoundaryPlateau.lean`。SHA-256: `9ec3c2196255a51b14aad00e1d1c8fe6dee7712e921b523422ae085274bcf583`。

```lean
import SliceLift
import Plateau

/-!
# Entire upper boundary and the strict terminal critical plateau

This module proves the actual expected-rank grid conclusion, not only
the ceiling identity. The strict official domain ends before the endpoint;
the terminal plateau also contains strict formats when it is wide enough.
-/

namespace RectangularH3.Boundary

variable {a b c : ℕ}

theorem product_split (ha : 4 ≤ a) (hb : a ≤ b) :
    a*b = Upper a b + L a b + 1 := by
  have h : a*b = (a-1)*(b-1) + (a-1) + (b-1) + 1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  unfold Upper L
  omega

theorem terminal_span (ha : 4 ≤ a) (hb : a ≤ b) (hc : c ≤ Upper a b)
    (hE : deficit a b c ≤ L a b) : SpanAt a b c := by
  have hsplit := product_split ha hb
  unfold deficit at hE
  have hmax : Upper a b + 1 ≤ expected a b c := by omega
  apply rectangular_slices (t := 1) (by omega) (by omega)
  · rw [Nat.mul_one]
    omega
  · change Upper a b ≤ expected a b c - 1
    omega

theorem boundary_span (ha : 4 ≤ a) (hb : a ≤ b) (hc : c = Upper a b) :
    SpanAt a b c := by
  apply terminal_span ha hb hc.le
  unfold deficit
  rw [inclusive_expected ha hb hc]
  have := product_split ha hb
  omega

theorem boundary_grid (ha : 4 ≤ a) (hb : a ≤ b) (hc : c = Upper a b) :
    GridSpan a b c (expected a b c) := grid_of_complex (boundary_span ha hb hc)

theorem strict_terminal_grid (h : Strict a b c) (hE : deficit a b c ≤ L a b) :
    GridSpan a b c (expected a b c) :=
  grid_of_complex (terminal_span h.first h.ordered₁ h.upper.le hE)

/-- The full terminal plateau has a test involving only a,b,c.
No determinant, membership computation, or ceiling evaluation is required
at any individual point of the interval. -/
theorem terminal_iff (ha : 4 ≤ a) (hb : a ≤ b) :
    deficit a b c ≤ L a b ↔ Upper a b * L a b < (L a b + 1)*c := by
  have hsplit := product_split ha hb
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hd : 0 < L a b+c := by unfold L; omega
  have hprod : a*b*c = Upper a b*c + (L a b + 1)*c := by
    rw [hsplit]
    ring
  have hceil : expected a b c ≤ Upper a b ↔
      a*b*c ≤ (L a b+c)*Upper a b := by
    unfold expected
    rw [hden]
    exact _root_.ceilDiv_le_iff_le_mul hd
  rw [Nat.mul_comm (L a b+c), Nat.mul_add] at hceil
  unfold deficit
  omega

theorem strict_terminal_by_product (h : Strict a b c)
    (hi : Upper a b * L a b < (L a b + 1)*c) :
    GridSpan a b c (expected a b c) :=
  strict_terminal_grid h ((terminal_iff h.first h.ordered₁).mpr hi)

/-- The only extra input needed to enlarge strict H3 to the inclusive
domain is now a proved theorem. -/
theorem inclusive_of_exact (he : H3Exact) (h : Inclusive a b c) :
    GridSpan a b c (expected a b c) := by
  rcases inclusive_cases h with hs|hc
  · exact exact_iff_grid.mp he a b c hs
  · exact boundary_grid h.first h.ordered₁ hc

/-- In the remaining strict problem the deficit may be required to exceed L. -/
theorem exact_iff_off_terminal : H3Exact ↔
    ∀ a b c : ℕ, Strict a b c → L a b < deficit a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  intro h
  apply exact_iff_grid.mpr
  intro a b c hs
  rcases le_or_gt (deficit a b c) (L a b) with hle|hgt
  · exact strict_terminal_grid hs hle
  · exact h a b c hs hgt

#print axioms boundary_span
#print axioms boundary_grid
#print axioms strict_terminal_grid
#print axioms terminal_iff
#print axioms strict_terminal_by_product
#print axioms inclusive_of_exact
#print axioms exact_iff_off_terminal

end RectangularH3.Boundary
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/Additions/NodalPlateau.lean

モジュール: `NodalPlateau`。復元先: `src/NodalPlateau.lean`。SHA-256: `bcf79278acaeb84a740930496a2dc680c4919e75fe5129a1a859ffd3b30fe3da`。

```lean
import NodalAssembly
import BoundaryPlateau

/-! The entire penultimate plateau including equal first two axes. -/
namespace RectangularH3.Nodal

variable {a b c : ℕ}

theorem square_budget {m d : ℕ} (hr : c+d = m*m) (hp : c ≤ d*(m+m)) :
    c ≤ d*(m+m-1) := by
  have hm : m ≤ d+d := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right m (show d+d+1 ≤ m by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at h1
    rw [Nat.mul_add] at hp
    omega
  have h2 := Nat.mul_le_mul_right m hm
  rw [Nat.add_mul] at h2
  rw [Nat.mul_sub,Nat.mul_add,Nat.mul_one]
  omega

theorem penultimate_span (h : Strict a b c)
    (hE : deficit a b c = L a b + 1) : SpanAt a b c := by
  have ha := h.first
  have hb := h.ordered₁
  have hc := h.upper
  have hs := Boundary.product_split ha hb
  unfold deficit at hE
  have hr : expected a b c = Upper a b := by omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hd : 0 < L a b+c := by unfold L; omega
  have hbudget : a*b*c ≤ (L a b+c)*Upper a b := by
    apply (_root_.ceilDiv_le_iff_le_mul hd).mp
    rw [← hden]
    exact hr.le
  have hp : c ≤ (Upper a b-c)*L a b := by
    rw [hs] at hbudget
    rw [Nat.sub_mul]
    have he : (Upper a b + L a b + 1)*c =
        c*Upper a b + c*L a b + c := by ring
    rw [he,Nat.add_mul,Nat.mul_comm (L a b) (Upper a b)] at hbudget
    omega
  obtain ⟨n,hn⟩ : ∃ n, a = n+3 := ⟨a-3,by omega⟩
  obtain ⟨m,hm⟩ : ∃ m, b = m+1 := ⟨b-1,by omega⟩
  subst a b
  unfold SpanAt
  rw [hr]
  have hl : L (n+3) (m+1) = n+2+m := by unfold L; omega
  rw [hl] at hp
  rcases lt_or_eq_of_le hb with hab | hab
  · apply nodal_span (n := n) (m := m) (d := Upper (n+3) (m+1)-c) (w := n+3)
      (by omega) le_rfl (by omega) rfl (Nat.add_sub_of_le hc.le)
    rwa [show n+3+m-1 = n+2+m by omega]
  · have hnm : n+2 = m := by omega
    have he : Upper (n+3) (m+1) = m*m := by
      change (n+2)*m = _
      rw [hnm]
    apply nodal_span (n := n) (m := m) (d := Upper (n+3) (m+1)-c) (w := m)
      le_rfl (by omega) (by omega) rfl (Nat.add_sub_of_le hc.le)
    rw [hnm] at hp
    exact square_budget ((Nat.add_sub_of_le hc.le).trans he) hp

theorem penultimate_grid (h : Strict a b c)
    (hE : deficit a b c ≤ L a b + 1) : GridSpan a b c (expected a b c) := by
  rcases lt_or_eq_of_le hE with hlt|heq
  · exact Boundary.strict_terminal_grid h (by omega)
  · exact grid_of_complex (penultimate_span h heq)

#print axioms penultimate_span
#print axioms penultimate_grid
end RectangularH3.Nodal
```


### Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LeanRound127/LowDeficit/LowDeficitLift127.lean

モジュール: `LowDeficitLift127`。復元先: `src/LowDeficitLift127.lean`。SHA-256: `4b7905a33a857472638aa5b42d6dc868eb116a6c8b0f2e0713fc217c2d7d0e0b`。

```lean
import LowDeficitProjection127
import NodalPlateau

/-! Truth at the penultimate plateau is genuine geometry. Only the remaining
endpoint outputs are arguments to the final wrapper. -/
namespace RectangularH3.LowDeficit127
open scoped Nat

/-- No endpoint witness or rank hypothesis is used in this verified band. -/
theorem actual_grid_through_penultimate {a b c : Nat} (h : Strict a b c)
    (hE : deficit a b c ≤ L a b + 1) :
    GridSpan a b c (expected a b c) :=
  Nodal.penultimate_grid h hE

/-- Residual proof interface: the witness may be at the true maximum
or, for example, the last point before THIRD's separately handled tail.
Its type is actual GridSpan at the fixed critical count. -/
def NeedWitnesses : Prop :=
  ∀ {a b c e : Nat}, 13 ≤ a → a ≤ b → L a b+1 < e → e ≤ 3*b →
    0 < a*b-e → liveLo a b e ≤ c → c ≤ liveHi a b e →
    ∃ d, c ≤ d ∧ d ≤ liveHi a b e ∧ GridSpan a b d (a*b-e)

theorem row3_of_actual_witnesses (H : NeedWitnesses) {a b c : Nat}
    (h : Strict a b c) (ha : 13 ≤ a) (hE : deficit a b c ≤ 3*b) :
    GridSpan a b c (expected a b c) := by
  by_cases hsmall : deficit a b c ≤ L a b+1
  · exact actual_grid_through_penultimate h hsmall
  let e := deficit a b c
  have hlong := long_of_low_deficit h ha hE
  have hL : 3 ≤ L a b := by
    unfold L
    have := h.ordered₁
    omega
  have hgap : L a b+5 ≤ c := by omega
  have he : 0 < e := by dsimp [e]; omega
  have hRpos := expected_pos h
  have hden : 0 < a+b+c-2 := by have := h.ordered₁; have := h.ordered₂; omega
  have r_le : expected a b c ≤ a*b := by
    unfold expected
    apply (_root_.ceilDiv_le_iff_le_mul hden).mpr
    rw [Nat.mul_comm (a+b+c-2)]
    exact Nat.mul_le_mul_left (a*b) (by have := h.ordered₁; omega)
  have hR : 0 < a*b-e := by unfold e deficit; omega
  obtain ⟨hl,hh⟩ := (live_iff ha h.ordered₁ he hR).mp ⟨h,hgap,rfl⟩
  obtain ⟨d,hcd,hd,hw⟩ := H ha h.ordered₁ (by omega) hE hR hl hh
  exact concrete_grid_from_live_point ha h.ordered₁ he hR hl hcd hd hw

/-- Convenient special case where all residual witnesses were stored at
the upper critical endpoint. -/
def NeedEndpoints : Prop :=
  ∀ {a b e : Nat}, 13 ≤ a → a ≤ b → L a b+1 < e → e ≤ 3*b →
    0 < a*b-e → liveLo a b e ≤ liveHi a b e →
    GridSpan a b (liveHi a b e) (a*b-e)

theorem row3_of_actual_endpoints (H : NeedEndpoints) {a b c : Nat}
    (h : Strict a b c) (ha : 13 ≤ a) (hE : deficit a b c ≤ 3*b) :
    GridSpan a b c (expected a b c) := by
  apply row3_of_actual_witnesses ?_ h ha hE
  intro a' b' c' e' ha' hab' hlow hhigh hR hlo hhi
  exact ⟨liveHi a' b' e',hhi,le_rfl,H ha' hab' hlow hhigh hR (hlo.trans hhi)⟩

#print axioms actual_grid_through_penultimate
#print axioms row3_of_actual_witnesses
#print axioms row3_of_actual_endpoints
end RectangularH3.LowDeficit127
```
