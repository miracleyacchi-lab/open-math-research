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
