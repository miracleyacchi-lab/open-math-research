# LARGEFIRST：全域の算術分岐と実配置の契約

本資料は長方形H3・第4版の非圧縮単体引継ぎです。

## 実装目標と状態
`LargeDispatchArithmetic.lean` の `RectangularH3.External.large_dispatch_arithmetic` は strict・独立カーネル合格で再実装不要。各枝を既存紙面の同一点の実配置へ接続する。第4版で要求する端点の型は `∀ {a b c}, Late tail P a b c → 48 ≤ a → Goal a b c`（研究 Parametric 版）；旧 `PaperInputs.largeFirst` は Strict の全域を取るので同一型ではない。an interval classifier だけで GridSpan を結論しない。
```lean
import LargeDispatchArithmetic
#check @RectangularH3.External.large_dispatch_arithmetic
-- 分岐の後、各枝の実点での全射／欠損排除を先に実装。
```


## 数学・前提の供給元

### paper/Integrated/Large/PROOF.md

```markdown
# Row 13: connecting the fixed large-first-axis proof to the exact H3 witness

**Scope.** Take integers \(48\le a\le b<c<(a-1)(b-1)\), put \(L=a+b-2\), \(R=\lceil abc/(L+c)\rceil\), \(E=ab-R\), \(D=c-L\), \(X=b/a\), and \(Q=E/L\). The strict master selector reaches this row only after \(D\le4\) and \(E\le3b\) have been handled. Thus \(D\ge5,\ E>3b\). This note gives the implication to the official H3 from the explicitly pinned paper lemmas, incorporating existing corrections/audits. “Inherited” means a dependency whose local proof remains at its fixed reference; it does **not** mark a new proved lemma or turn a scalar replay into a rank test.

## A. Ordered uses of the previously proved large-axis theorems

The original integration 406860f, PROOF §1 (TWENTYFIVE), calls FORTYEIGHT for \(a\ge48\). Its proof is equivalent to the following explicit dispatch; all positive constructions produce the full literal tangent sum, not a dimension bound for separate approximations.

1. If \(a\ge1000\), use [FIRST_1000](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/small-axis-and-width-free-reductions/FIRST_1000.md). Do not use the earlier non-effective first-axis cutoff or assume an upper bound on \(b/a\).
2. Otherwise \(48\le a\le999\). If \(b\ge4a\) and \(3D\le b\), use the first alternative of [HALL_WINDOW](https://github.com/miracleyacchi-lab/open-math-research/blob/58927f725f961e631b70391e5c009c50cb93fe14/Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows/HALL_WINDOW.md). Its hypotheses are \(a\ge25,\ b\ge4a,\ D\ge5\) and one of its two displayed (W) tests. No aspect or extra congruence condition is imported. The fixed application is the cyclic integer allocation plus its genuine split-ladder receiver completion; neither the allocation alone nor the outer-width conclusion of SEVEN_EIGHT is used as a premise. In particular we do not need a separate invocation of LINEAR_NEAR here.
3. Still with \(48\le a\le999\), define \(b_0=400a\) for \(a<100\) and \(b_0=100a\) for \(a\ge100\). If \(b\ge b_0\), then \(b\ge4a\), so step 2's failure gives \(3D>b\). The hypotheses of [LINEAR_MIXED (1)](https://github.com/miracleyacchi-lab/open-math-research/blob/b505b83240697dd4a9fd9153709471ad18f56122/Friedland/Workstreams/RECT-H3/2026-12-16/seven-eight-closure/LINEAR_MIXED.md) hold with exactly this \(b_0\). Its underlying branches are: \(Q\le a/4\) by FOLDED_CROSSES (use \(b\ge a^2\) if \(a<100\), and the separate finite criterion if \(a\ge100\)); \(Q>a/4,\ a\ge240\) by the WIDE_FREE size gate and TORUS_HIGH; \(Q>a/4,\ 48\le a\le239\) by the five-group estimate and the short selected contact comparison. The \(7\le a\le39\) long-selection branch is not used, and the \(a\ge1000\) preliminary citation is discharged by step 1, not by calling the outer aggregator back. [The same-configuration folded and finite-criterion supplements](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-FoldedAndUnsplit/README.md) supply the inspected folded handoffs without improperly assuming \(b\ge a^2\) in the second width range.
4. Otherwise \(b<b_0\). Use the original canonical equality/nonnegative-budget exits at their own hypotheses; on the remaining branch set
   \[
     s=\lfloor Q\rfloor,\quad Y=E-sL,\quad W=s(s-1).
   \]
   The original canonical split (BALANCED_HESSIAN, Inputs and reductions, and EFFECTIVE_FIRST_10000 §1) gives \(0<Y<L-s(s+1)\), once those exits have been applied. This is not a bound to apply before the exits. Also \(E=\lfloor abL/(L+c)\rfloor\), so \(Q<ab/(2L)<a/2\) (since \(L>b\)); then \(2s+1\le a\); and \(E>3b,\ L<2b\) ensure \(Q>3/2\). The original four finite comparison ranges then have precisely the following width and axis hypotheses.

| Strict first-axis band | Width after step 3 | Fixed local theorem, exits consumed |
|---|---|---|
| \(48\le a\le64\) | \(1\le X<400\) | [FORTYEIGHT §§1–4](https://github.com/miracleyacchi-lab/open-math-research/blob/58927f725f961e631b70391e5c009c50cb93fe14/Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows/FORTYEIGHT.md): width, folded, submersion, mixed, mixed-long, or empty. |
| \(65\le a\le99\) | \(1\le X<400\) | [SIXTYFIVE §§1–4](https://github.com/miracleyacchi-lab/open-math-research/blob/1660eff1a996e3ec08a68beabc19a621409667b0/Friedland/Workstreams/RECT-H3/2026-12-16/twelve-sixtyfive-and-seam-atlas/SIXTYFIVE.md): width and short-bin constructions; improved auxiliary submersion, and mixed growth using five nodal groups. |
| \(100\le a\le141\) | \(1\le X<100\) | [HUNDRED §§1–2](https://github.com/miracleyacchi-lab/open-math-research/blob/43bae3607abe7242e4c23cc53e7fd4f7fe8072a9/Friedland/Workstreams/RECT-H3/2026-12-16/eleven-hundred-and-fourth-gap/HUNDRED.md): smaller private-donor packet, width or submersion/mixed contradiction with the revised old-count fraction. |
| \(142\le a\le999\) | \(1\le X<100\) | [BALANCED_HESSIAN §§1–5](https://github.com/miracleyacchi-lab/open-math-research/blob/141001c10a68f0a6627a01fb447b7a6a893048dd/Friedland/Workstreams/RECT-H3/2026-12-16/balanced-hessian-and-third-gap/BALANCED_HESSIAN.md): cubic-width construction, or actual balanced graph incidence and compressed Hessian → submersion/mixed contradiction. |

The cuts \(a=64/65,99/100,141/142,999/1000\) are cuts on integers. The equality \(b=b_0\) enters step 2 or step 3, \(3D=b\) at \(b\ge4a\) enters step 2, and \(D=4\) belongs to an earlier master row. At \(b<4a\) no Hall condition is presumed. The revised ordering simply consumes a previously available HALL_WINDOW result before an outer theorem; it does not change any construction or rely on a certificate outside its stated range.

## B. Width, genuine contact and arithmetic have different jobs

On \(48\le a\le64\) the FORTYEIGHT rational boxes use \(a_-\le a\le a_+\), \(x\le X\le z\) and a ratio interval left-open/right-closed in \(Q\). In sub-boxes with \(x\ge4\), step 2 gives \(D>b/3\); otherwise use only \(D>0\). With \(D_0=1/3\) or 0 accordingly, set
\[
  E+\theta=\frac{abL}{2L+D},\quad 0\le\theta<1,\qquad
  Q+\theta/L=\frac{a}{2(1+(1-2/a)/X)+D/b}.
\]
This yields exactly the relevant upper cap \(Q\le a_+/(2(1+(1-2/a_-)/z)+D_0)\). The \(E>3b\) lower cap is strict, \(Q>3/(1+(1-2/a_+)/x)\). The width target \(Y^2+2WY\le MLW\) is certified by
\[
 (q-s)\big((q-s)[a_+(1+z)-2]+2W\big)\le MW
\]
when \(q\) is the box's upper bound on \(Q\). Indeed \(Y/L=Q-s\), \(L\le a_+(1+z)-2\). The comparison is **only** the input to the fixed construction: smaller \(Y\) invokes the short/private or multi-direction receiver constructions, and larger \(Y\) invokes the genuinely marked multi-exception width construction. The audited [higher width geometry](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LargeAxis/HighWidth/HIGH_WIDTH.md), [low width projections](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LargeAxis/Main/LOW-WIDTH-PROJECTION.ja.md) and actual allocations are the links from these slot comparisons to one full tangent witness.

On the contact exits argue by contradiction on the genuine generic contact bundle of the marked-pair configuration. The exact flag fixes the actual contact dimensions; graph/whole-plane auxiliary models are only used with their proved dominance or submersion links. Mixed exits use the actual selected contact lift and allow correlated cuts (not independent arbitrary planes). On mixed-long, use the corrected [stationary batch capacity](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3/StationaryGeometry/STATIONARY_48_REPLACEMENT.md), whenever the inherited stationary Fourier input occurs: its scope \(a\ge48,\ D>0\) holds throughout this row. In particular the old estimate \(L+c\le ab/\lfloor E/b\rfloor\) is not used: the valid numerator is \(aL\). The cap above combines with the audited [mixed selections and cuts](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LargeAxis/Main/MIXED-SELECTION-AND-CUTS.ja.md) and [submersion handoff](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LargeAxis/Main/SUBMERSION-CHECK.ja.md); neither an abstract flag bound alone nor a claim of no sampled defects substitutes for the geometry.

[The fixed comparison replays](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LargeAxis/LargeHandoff/HANDOFF.md) verify 695, 792 and 646 boxes in the respective 65–99, 100–141 and 142–999 windows. For 48–64 the [fixed classifier audit](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-LargeAxis/Main/LARGE-AXIS-DISPATCH.ja.md) expands 1,439 outer leaves to 7,384 terminal boxes (617 empty, 30 folded, 3,221 width, 2,578 submersion, 834 mixed, 104 mixed-long). These are exact rational comparisons, not separate rank checks or counts of disjoint integer formats. They assume the previous exits; restricting to one of the exact row-13 input sets only removes triples.

## C. The \(a\ge1000\) handoff

FIRST_1000 uses the short/diagonal, small-deficit/AXIS_SUM, equality/nonnegative and WIDE_FREE exits at their original hypotheses. Its “assume defect” argument has \(D>0,\ d=E-L\ge10,\ d>\sqrt b,\ 1<Q<a/2,\ R>ab/2\) and obtains its numerical inequalities (1) from LINEAR_50 and WIDE_FREE. Do not apply the post-exit inequalities on an earlier exit. In the residual domain its actual contacts and mixed tests split as follows.

* \(X\le6\): §§2–3 use the whole-plane Hessian test and actual pure-arm/rectangular estimates; the selected-count auxiliary contradiction uses genuinely independent old and selected lists, not separate generic contacts.
* \(X>6,\ Q\le .15a\): §§4–5 use the exact contact flag and old-contact graph/incidence bound; retain the negative overlap term and use the low-ratio actual construction at its stated gate.
* \(X>6,\ Q>.15a,\ aD\ge3L\): §6 uses the saturated nodal factors, the simultaneous rank-loss inequality, and the normalized outer-code dimension contradiction.
* \(X>6,\ Q>.15a,\ aD<3L\): §7 is the inherited near-diagonal construction at \(D<100\) and the integral cyclic Hall/SECTOR construction at \(D\ge100\), with actual divided columns and G52B local ranks before simultaneous ordinary completion. The fixed split-two-slot and later unsplit handoffs cover their respective local uses; the unsplit proof is not applied to multiple partial donors.

The seams \(X=6,\ Q=.15a,\ aD=3L,\ D=100\) are explicitly assigned above. Use the pinned [FIRST_1000 contact/terminal audit](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-ExteriorAndFirst1000/README.md), [nodal and local SECTOR audit](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-NodalAndLocalRank/README.md), and the folded/unsplit packet above for the inspected lifts. These audits are existing components, not assumptions of new dimension thresholds.

## D. One full literal minor is enough; scope of the integration

For each positive route, fix the actual \(R\) lists of marks supplied by its construction (or a point in the common nonempty open supplied by a generic-no-defect route). The third-arm images span \(W_0\otimes C\), where \(W_0=\langle x_i\otimes y_i\rangle\). Thus a proof of full span of the other two arms in \(((A\otimes B)/W_0)\otimes C\) proves actual full span in \(A\otimes B\otimes C\). If the source uses the value \(E\) for the quotient dimension, it has proved \(\dim W_0=R\) by its independent radials; the quotient equivalence itself needs no such equality. All three arms use the same marks. A maximal nonzero literal minor is an integer-coefficient polynomial of degree at most \(2abc\). Repeated univariate root bounds give one tuple of marks from \(\{0,\ldots,2abc\}\) with the same minor nonzero; at that **one** tuple the map from complex velocities is onto, for all target tensors. No generic-rank lower bound, inclusive upper equality, separate target-dependent marks or Lean computation is a premise.

**Audit boundary.** The implication from the fixed paper inputs to row 13 and its marks-first conclusion is the result of this note. The non-effective large-first-axis theorem and LINEAR_NEAR are not needed. Inherited local inputs include the canonical equality/nonnegative constructions, HALL_WINDOW's SIX_GATES/split-ladder receiver geometry, portions of the exact contact/rectangle and whole-plane comparisons, the literal width template allocations, the normalized TORUS/mixed and outer-code estimates, and the original named local hypotheses in the above supplements. No new failed row-13 hypothesis was identified here; the stationary Fourier defect is the already-known arithmetic error, and the corrected manuscript replaces only the step within its scope. The nonempty-box arithmetic does not independently re-prove the fixed geometry. A standalone proof must inline or retain these verifiable local references. No claim is made about the smaller-axis stationary uses, Lean, or official acceptance.
```

### paper/STATIONARY_48_REPLACEMENT.md

```markdown
# FORTYEIGHT §2: corrected pure-second batch capacity

**M, scope.** Strict rectangular H3, \(48\le a\le b<c<(a-1)(b-1)\)
and \(c>L:=a+b-2\). This replaces the capacity paragraph of
**STATIONARY_FOURIER**, fixed d6821a71, lines 72–81, **for this range only**.
Use its coded-arm construction, lines 3–66, with its audited common-mark
interpretation in GEOMETRY.md. No Lean or full H3 claim.

Put
\[
r=\left\lceil\frac{abc}{L+c}\right\rceil,\qquad
E=ab-r=\left\lfloor\frac{abL}{L+c}\right\rfloor,\qquad
\sigma=rL-cE=r(L+c)-abc,\qquad q=\lfloor E/b\rfloor .
\]
We have \(0\le\sigma<L+c\), \(r>ab/2>E\) since \(c>L\), and
\(L+c<ab<2r\) since \(c<(a-1)(b-1)=ab-L-1\). Thus
\(E\ge L\ge b\) and \(1\le q<a/2\). The required bound is
\[
 q\le E/b\le aL/(L+c)
 \quad\Longrightarrow\quad L+c\le aL/q,\qquad
 c\le(a/q-1)L.                                            \tag{A}
\]
The frozen text used \(L+c\le ab/q\), which is false: \((a,b,c)=(48,48,95)\)
gives \(L=94,r=1159,E=1145,q=23\), with
\(189\cdot23=4347>2304\). This refutes that estimate, not stationary
exclusion or H3.

A batch of third width \(1\le e\le b\) has capacity
\(t_e=\lfloor eE/b\rfloor\). Its quotient on division by \(e\) is \(q\);
also \(t_e b\le eE\) and \(t_e\le E<r\). The coded-arm construction applies
to that batch if
\[
 a\ge2q+3,\quad\text{or}\quad e<b,\ qe\le b,\ a\ge q+3.     \tag{B}
\]
A smaller load discards selected arm conditions, not any of the radials.

**First case.** If \(a\ge2q+3\), write \(c=sb+e\) with \(0\le e<b\).
Use \(s\) width-\(b\) batches and one final width-\(e\) batch if \(e>0\).
The capacity sums to \(\lfloor cE/b\rfloor\ge r\), since
\[
  cE/b-r=((a-2)r-\sigma)/b>0.                              \tag{C}
\]
This covers \(e=0\) without a zero-width batch.

**Second case.** Otherwise \(q\ge2\) since \(a\ge48\), and
\(a\ge2q+1\ge q+3\). Set \(e_0=\lfloor b/q\rfloor\).
We have \(e_0\ge2\), \(e_0<b\), \(q e_0\le b\), and
\(e_0>2b/(3q)\), because \(b/q<e_0+1\le3e_0/2\).
Use \(k=\lceil c/e_0\rceil\) positive widths \(e_j\le e_0\),
summing to \(c\). Each satisfies the second case of (B).
From (A) and \(L/b<2\),
\[
  k-1<c/e_0<3(a-q)L/(2b)<3(a-q).
\]
The strict middle inequality uses \(e_0>2b/(3q)\) and \(c>0\);
the bound in (A) need not be strict. On the other hand
\[
   cE/b-r>((a-4)r)/b>a(a-4)/2\ge3(a-q).
\]
The first two strict signs use \(\sigma<2r\) and \(r>ab/2\);
the final comparison uses \(a\ge48\). Consequently
\[
  \sum_{j=1}^k t_{e_j}>cE/b-k>r-1.
\]
The first inequality follows separately from
\(\lfloor s\rfloor>s-1\) even when \(s\) is integral. The sum is an integer,
so is at least \(r\). This covers all batches in the stated range.

**O, scope.** The small-first-axis dependencies listed in GEOMETRY.md
are not licensed by this restricted replacement. An all-axis arithmetic
correction, or proof that its own hypotheses cover the intended
smaller branches, is separate.
```

### Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-ActualIncidenceAndMaskDecoder/FRONTIER.md

```markdown
# Exact remaining interfaces

- FORTYEIGHT mixed: the checked packet-selection theorem for separate
  full labels and singletons constructs pointwise selected directions on a
  principal open. The new rank and cost theorems take fixed-label polynomial
  lifts with each lift still a true contact, independence modulo exactly the
  selected radials, and covariance under permutations of the exterior
  labels. This existence is not a consequence of merely selecting arbitrary
  pointwise witnesses. A potential route is a fixed maximal kernel-minor
  chart followed by interpolation on the free marking orbit and summation
  over its finite stabilizer, preserving the linear contact equations.
- FORTYEIGHT numerical dispatch: an accepted catalogue row must actually
  be tied to the intended geometric profile at every format. Its cut
  dimension, boundary gates and budget cannot be treated as inputs to
  the final theorem. The exact moving cost charges the rank of the projected
  genuine tangent at each retained lift. The uniform paper quantity (w)
  must be proved for the annihilator of the common projected contact sum,
  not substituted from an unrelated support-space codimension.
- Real-to-complex alternate path: on a fixed Jacobian pivot chart one can
  express the conormal via free parameters. On a common rank stratum,
  kernel pivots of the label and Hessian equations express lifts, moving
  preimage and relations by rational coordinates. A principal open with
  nonzero denominators and all certified rank identities transfers to
  complex parameters by clearing denominators. The checked transfer
  theorem does not construct the common rational witness chart or prove
  that the selected profile is appropriate.
- CENTERED: arbitrary valid raw mask decoder, capacity thresholds and
  delivered budget now produce GridSpan. Matching the paper's finite mask
  construction and its checks to these premises on every target format is
  still required.
- SIX_ONE and PROJECTIVE have separate local geometric inputs. Do not
  classify their local results as completed branches of PaperInputs.
```

### paper/original/balanced-hessian-and-third-gap/BALANCED_HESSIAN.md

```markdown
# Balanced graph blocks and compressed Hessian planes

**M+C.** Relative to the archived paper results, every strict rectangular H3 format with $a\ge142$ has the full actual critical tangent span and a bounded integer-grid witness, without a further width, aspect, gap, support or slack condition. The calculation is an exact rational interval proof, not a sample of ranks. This does not assert H3 below this threshold.

## Inputs and reductions

All paths below are under Friedland/Workstreams/RECT-H3 at e4a9da0519249347ba7059daf27d2121e06b2634. Write F1 for 2026-12-16/small-axis-and-width-free-reductions/FIRST_1000.md, F10 for 2026-12-16/inclusive-boundary-and-narrower-box/EFFECTIVE_FIRST_10000.md. Use their inputs on actual contacts and on the short, equality and nonnegative regions, and the following:
- 2026-12-16: first-gap-and-widthfree-third/PROOF.md, seven-eight-closure/{PROOF,MIXED_GROWTH,LINEAR_MIXED}.md, five-rows-and-third-width/TORUS.md, affine-fiber-and-split-global-ranks/GRAPH_QUOTIENTS.md and exact-contact-flags-and-additive-band/{MATCHED_GRAPHS,EXACT_CONTACT_FLAG}.md;
- 2026-12-15: bounded-gale-closure-and-extended-negative-routing/{FRACTIONAL_PURE_ARM,MULTICAST,SMALL_Y}.md, contact-planes-and-global-negative-peeling/NEGATIVE_BEYOND.md, all-c-coverage-and-mixed-hessian/{MIXED_HESSIAN,FREE_M}.md, linear-50-and-global-negative-packets/WIDE_FREE.md and non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md.

By F1 and the width theorems of seven-eight-closure we need only $142\le a\le999$, $1\le X=b/a<100$. By the remaining stated inputs take
$$
 A=a-1,\ B=b-1,\ L=A+B,\ D=c-L>0,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r>3b,\ Q=E/L.
$$
Nonnegative budgets and equality cases being removed, the canonical index $s$ satisfies
$$
 sL<E<(s+1)(L-s),\qquad s=\lfloor Q\rfloor,\qquad a\ge2s+1 .
$$
See F10 §1 and the adjacent-index bound used in NEGATIVE_BEYOND §1. Since $L<100899<38\cdot60\cdot59$, WIDE_FREE already removes $s\ge60$.

## 1. Extending the cubic width fallback

In fact at $c>L$ the WIDE_FREE conclusion $L\le(s-22)s(s-1)$ suffices from $s=30$. We detail the quantitative changes, keeping the actual templates, incidence arguments and notation in the cited papers. Let $W=s(s-1), Y=E-sL,\ \kappa=W+Y$. For $Y<W$ and $L\le2\kappa$, NEGATIVE_BEYOND applies as stated: $J=L-Y>W>Y$ gives $q=1,R=Y$ in that paper, $J-R\le2W$. Otherwise, throughout the remaining regimes $L>2W$ and $b>W$.

For $20\le Y<W$, use MULTICAST with one exception per cluster, $K=L/20+1$. Its actual packing, odd increments and pairing need only $L>2\kappa$, $W\ge870$, and more than ten clusters (here $c>L$). The forbidden-degree sum is at most $0.4L+19<c$. For $1\le Y<20$, use the concentration and chain assignment of SMALL_Y. Here $v/c<(Y+1)/L<.012$ and the fraction of active owners is at most $Y/\kappa+v/c<.035$. With $d_j$ the remainders there, each full cluster of budget $L$ has $d_j<L/3$ since $L>2\kappa$. In the last cluster of budget $b_v$ one has $d_v\le b_v/3+2\kappa/3$, since $d_v\le\min(b_v,\kappa)$. Thus $\sum d_j<c(Y+1)/3$. The chain length bound $\sum d_j/\rho+v$ is below $.346c$ for odd $Y$ ($\rho=Y+1$), below $.512c$ for even $Y$ ($\rho=Y\ge2$). The odd case has at least $.965c/2$ short templates; in the even case at most $.006c$ are short, leaving ample full templates and untouched inactive lists. Each remaining ordinary list has its original bound $W+19$ and every cluster is touched by at most four ordinary templates. The endpoint matching and source Hall estimates therefore apply with $K=L/W+1\le L/20+1$.

For both smaller-$Y$ arguments the fixed second-label bound is $s+1+v_i+5\le6s+6<b/4$, using $b>W$ and $s\ge30$. For the exterior count $N$ in MULTICAST, $r-N\le(2L/20+7)s+4$, $2aK\le.2ab+2a$. As $r>ab/2,\ ab/L\ge a/2\ge s+1/2,\ 2a\le L+2$, these imply $N-2aK>2L$ and $N>4a$. Also $f(2s)-E=sL-4s^2+2s-Y>(s-6)L>L+K+2$. These are precisely the needed exterior and fixed-space inequalities in MULTICAST §§3–5 with $m=1$. No several-exception hypothesis on the residual of the partial owner is needed.

For $Y\ge W$, $L>2s^2$. Use WIDE_FREE with $M_0=s-20$, $K=M_0L/Y+1$; the gate follows from $Y^2+2WY\le M_0LW$. The number of clusters is $>Y/(2M_0)>10$, and $8K+2Y/W+9<L/2$ since $K\le L/(s-1)+1$. The fixed-label counts for $m_0\le M_0$ exceptions are
$$
 r-N\le(2K+Y/W+4)s+m_0+3<2L,\qquad
 s+m_0+v_i+5\le6s-15+Y/(s-1)<5s-17+L/(s-1)<b/4.
$$
For the first bound, dividing by $L$ gives at most $(2s-39)/(s-1)+7/(s+1)<2$; for the second use $Y<L-s(s+1)$ and $L>2s^2$. The argument of FREE_M applies with $2v_i\le P_i$ since $10s\le W$. The homogeneous capacity is at least $21(3b/4)>r-N$; the support argument in WIDE_FREE uses $(m_0-1)(s+1-m_0)\ge2s$ for $4\le m_0\le s-20$, still true by the endpoints. For the exterior estimate put $\gamma=2M_0/Y+2/L\le2s/W+1/s^2<.071$. On $2s+1\le a\le W$, $aW/(a+W)-\gamma a$ is increasing, and at $2s+1$ exceeds $2s-11$, since $(2s+1)^2/(2s+1+W)<5$ and $\gamma(2s+1)<7$. For $a>W$, $(1/2-\gamma)a>2s$ suffices. Hence $ab/L-\gamma a>s+m_0+4$ just as required there; the $f(2s)-E$ estimate is unchanged. This verifies the width fallback using actual tangent columns in each branch.

## 2. Two quantitative contact bounds

Use the hypotheses of F1 §1 on a hypothetical generic defect, in characteristic zero. In particular
$$
 S=\sum J_i,\ H=\dim S,\ m=\dim J_i>0,\ p_Z=E-H,\ g=p_Z-w>0,\ m+w+j=L,\ w>0,\ j\ge0,
$$
and $n_1,n_2$ are the two projection ranks of the contact $m$-plane. Both support types are included since $c-w>1$. Write $y=m/L,\ K=\lceil E/B\rceil,\ \eta\ge L/D$. For $(E+1)/(ab)\le\xi<1/2$ we may use $\eta=\xi/(1-2\xi)$ by the exact floor formula. The replay maintains
$$
 H\le C Qm,\qquad p_Z\ge p Q(L-m),\qquad
 C=1+\eta(1/Q+(1-1/Q)(K-2)/B),\qquad
 p=\frac{1-\eta/Q}{1+\eta(K-2)/L}.
$$
Larger $C$ and smaller positive $p$ are allowed; one can also use $C=1+\eta$ by F10. Indeed the loss $\delta$ of EXACT_CONTACT_FLAG §3 satisfies $\delta\le K-2$ and $\delta/m\le (K-2)/B$ using $n_2\le\min(B,m)$. Since $g=E-L-H+m+j\le E-L$ (the tangent intersection has dimension $m+j\le H$), the first flag inequality gives $C$. The second, with $r-E\ge QD$, gives
$$
 (D+j+\delta)p_Z\ge (QD-m)(L-m)+Q(L-m)j .
$$
Here $rj\ge Q(D+L)j$ absorbs the extra term, and the contribution $\delta w$ can be discarded. Dividing proves the bound on $p$. Once $m\le B-K+2$, $\delta=0$ and one can use $C=1+\eta/Q,\ p=1-\eta y/Q$. In particular
$$
                         g\ge(pQ-1)(L-m).
$$

## 3. Balanced genuine graph blocks

Let $U_i$ be the pure second arm of dimension $B$, and $M=\dim(S\cap U_i)$ (constant by symmetry), so $n_1\ge m-M$, $M\ge m-A$. Divide $E$ into $d=\lceil E/(2B)\rceil$ nearly equal integral parts $u_i$ (floor and ceiling). Set $k=\lfloor a/d\rfloor$. We use this test only for $k\ge2,\ B<u_i\le2B$. In each part we can realize $k$ general test $B$-planes with $k$ rows, simultaneously on the actual rank-one quotient.

Indeed write that block as $W_0\oplus U\oplus V$ of dimensions $2B-u_i,u_i-B,u_i-B$. The first two row maps kill a common mark $y_0$ and identify a fixed complement with $W_0\oplus U$ and $W_0\oplus V$, respectively. Besides the marks their joint kernel is generated by the products of the row difference with the common $W_0$ basis. A general additional test plane is the graph of $T:W_0\oplus U\to V$. Use one private row mapping the complement by $T$ into $V$, killing $y_0$. Under the second row identification, the endomorphism with image in $V$ is diagonalizable for general $T$ (the square restriction to the last summand has distinct nonzero eigenvalues). For every eigenvector, the private row minus the eigenvalue times the second row gives a kernel product. The first row plus the private row at $y_0$ gives the test mark, its arm the desired graph. All these products are independent by the private coordinates and the initial two-row description, and exhaust the kernel. Unused rows are killed by products. This gives a genuine specialization on a radial basis; the closed intersection tests transfer as in GRAPH_QUOTIENTS. In particular no genericity of the unknown contact planes is imposed.

For each block choose an $h_i$-plane containing its intersection with $S$, with $\sum h_i=H$ (enlarge the intersections as necessary). The Grassmann incidence with the $k$ independent generic tests requires
$$
 kM(u_i-B-h_i+M)\le h_i(u_i-h_i).
$$
This is automatic if the bracket is negative; otherwise use the usual codimension of intersection dimension at least $M$. Put $x_0=M/B$, $\beta=k/2$, $1<\tau\le\min_i u_i/B$. After division by $u_i^2$ we may lower $kB/u_i$ to $\beta$ and $u_i/B$ to $\tau$ (negative final brackets require no comparison). Average with weights $u_i/E$ and use concavity on the right. With $v=H/E$ we get
$$
              \beta x_0\big(1-(1-x_0)/\tau-v\big)\le v(1-v).      \tag{B}
$$
Two consequences are used.

* Put $\gamma=L/B$. If $\beta(p-\gamma/\tau)>p$, then $x_0\le c_0=p/[\beta(p-\gamma/\tau)]$. Otherwise, under the contrary assumption $x_0>c_0$, one has $\beta x_0>1$, and the difference of the left and right of (B) is decreasing in $v\in[0,1]$. Substitute $v\le1-p(1-y)$ and $1-x_0\le\gamma(1-y)$; division by $1-y$ gives the contradiction. Thus $m\le A+B c_0$ and $y\le1-(1-c_0)/\gamma$.
* Suppose $y\le Y_0$ and $T_0=\min(Y_0,1/C)$. A proposed upper bound $b_*$ for $M/m$ is valid if with $u=b_*\gamma$,
$$
 \beta u\ge1,\quad \beta u(1-1/\tau)>C,\quad
 \beta u[1-1/\tau+(u/\tau-C)T_0]>C(1-CT_0).
$$
Indeed the latter two tests give the strict inequality throughout $[0,T_0]$ by affinity, and increasing $u$ preserves it since the bracket is then positive. If $Y_0\ge1/C$ the last test implies $u>C$, which already suffices when $y>1/C$ since $x_0\le1$. Otherwise for the actual $u'=x_0/y$ substitute $v\le Cy$ into (B), divide by $y$, and contradict this strict inequality if $u'\ge u$. To justify the substitution, the difference is decreasing in $v$: it has derivative $-1-\beta u'y+2v$, which need not be negative from $\beta u'\ge1$ alone. The test at zero gives the stronger $\beta u'>C$, hence $-1-\beta u'y+2v<-1+Cy\le0$.

Apply the projection estimate also after exchanging axes. Independently the fractional pure-arm lemma (5) gives $n_1/m\ge1-C/[(1-2/a)\gamma]$ and the exchanged version with $\gamma=L/A$ (weakening $1-2/b$ to $1-2/a$). The replay uses the stronger available lower bound on each projection. In its function blocks, for $\ell\le E/B\le u$, $d_0=\lceil\ell/2\rceil$, the lower bound on $\tau$ is $\ell/d_0$ or the minimum with $2d_0/(d_0+1)$ if $d$ may increase, minus $1/B$ for rounding; this follows from the increasing sequence $2j/(j+1)$. Bounds in the reverse orientation are identical.

## 4. Compressed Hessian incidence

For any $1\le h_1\le m$ take a general $h_1$-plane in $J_i$. Let $n_i'=\min(n_i,h_1)$ (here the subscript denotes projection axis), and
$$
 T'=n_1'n_2'-\binom{n_1'+n_2'-h_1}{2}.
$$
Whenever DUAL_SUBMERSION (3) holds at sizes $A,B$ on $r-1$ old pairs, with $1\le e\le r-1$ and $e\le T'-H+m+j$, one has
$$
                              eg\le h_1(L-m).
$$
Indeed the product dimension calculation and annihilation of F1 §2 apply to the smaller plane, since the Hessian vanishes on the entire $J_i$. If the intersection of this product space with the old radial span has dimension $l$, then $d'-T'+l\ge g$ for $d'=E-L$, exactly as there. Generic full spark of an $e$-plane of relations follows likewise by the permutation symmetry of the family enlarged by a Grassmann bundle of $h_1$-planes. The chosen plane costs $h_1(L-h_1)$ instead of $m(L-m)$; the fibre above the generic old pair tuple gains $h_1(m-h_1)$ by varying the plane in this same $J_i$, besides $e(l-e)$ for the coefficient choices. These are actual distinct incidence points since the small plane is recorded. On the common rank stratum the submersion count of F1 therefore gives $e(d'-T'+l)\le h_1(L-m)$ as claimed.

Write $G>0$ for a lower bound on $pQ-1$, $H/m\le h$, and $\lambda_i\le n_i/m$ for the nonnegative projection bounds. For any $h_1$ such that $e=\lfloor h_1/G\rfloor+1$ meets the submersion gate, the preceding conclusion is impossible. Thus necessarily
$$
             T'\le H-m-j+\lfloor h_1/G\rfloor\le(h-1+1/G)m .
$$
For the full plane $T'\ge Tm^2$ with $\lambda=\min(1/2,\lambda_1,\lambda_2)$ and
$$
 T=\begin{cases}\lambda(1-\lambda),&\lambda_1+\lambda_2<1,\\
 \lambda_1\lambda_2-(\lambda_1+\lambda_2-1)^2/2,&\text{otherwise}.\end{cases}
$$
This is the monotone continuous lower bound of F1 §2. For a smaller plane $T'\ge h_1\min(\lambda m,h_1)/2$: when $\lambda m/h_1\le1/2$ use the first case, and on $1/2\le t=\lambda m/h_1\le1$ use $t^2-(2t-1)^2/2\ge t/2$ by concavity. For $t\ge1$ both projections are full.

Suppose $m/a\le M_0$, and submersion holds for all integers $e\le D_* a$. If $M_0/G+1/a\le D_*$, the full plane can be used. Otherwise put $h_1=\lfloor(D_*a-1)G\rfloor$, so $h_1/a\ge h_*=(D_*-1/a)G-1/a$. When $h_*>0$ and
$$
 h_*\min(\lambda/2,h_* /(2M_0))>(h-1+1/G)/a,
$$
all $m\ge h_1$ are impossible by compression and the full plane is valid below $h_1$. Either way if $T>0$ update $M_0$ by the upper bound $(h-1+1/G)/(aT)$. The replay repeats only such justified tightenings, not a fixed-point assertion.

## 5. Exact interval comparisons and the two final exclusions

In the replay, local variables a,A denote the lower and upper endpoints $a_-,a_+$ of the actual first axis. Also $x\le X\le z$. The script uses
$$
 L_-=1+x-2/a_-,\quad L_+=1+z-2/a_+,\quad
 Q_0=\max\{s,3/(1+(1-2/a_+)/x)\}<Q<q=s+1-\frac{s(s+1)}{a_+L_+}.
$$
Indeed $L_-\le L/a\le L_+$ and $E>3b$. The first arm bound uses $1+(1-1/a_-)/z\le L/B\le1+1/x$; in reverse, $1+x\le L/A\le1+z+(z-1)/(a_--1)$. Set $K_*=\lceil q(1+1/x)\rceil$. The test for zero loss $M_0<x-(K_*-1)/a_-$ is stronger than $m\le B-K+2$.

For the old tuples of sizes $A,B$ on $r-1$ marks or $a,b$ on $r-t_0$ marks with $t_0\le a$, the count $R_0$ satisfies
$$
 R_0/(ab)\ge r_*=1-q(1+1/x)/a_- -1/(a_-x).
$$
Choose $0<t<1$ with $t(1+(1-t)/x)<r_*$. The minimum-rank number of DUAL_SUBMERSION then exceeds $ta$ in both applications. Thus the replay can use
$$
 D_*=\frac{2t(r_*-1/(a_-x))}{1+r_*}.
$$
Indeed for $1\le e\le D_* a<a$, divide the gate by $a(ab+R_0)$ and use that $(R_0/(ab)-1/(a_-x))/(1+R_0/(ab))$ increases with $R_0$. The old count exceeds $a$. The script chooses $t$ by an integer square root and checks its inequality exactly.

**Submersion exit.** Set $e_0=\lfloor (h/G)m\rfloor+1$. Then $e_0g>Hw$ and $t_0=\lceil(H+e_0)/m\rceil\le h+h/G+2$. If the replay certifies $e_0\le D_*a$, $t_0\le a$ and $m\le b-t_0$, the genuine selected-count variation of F1 §1 produces a nonzero annihilator of the auxiliary differential with full-spark coefficients on $r-t_0$ old labels. This contradicts submersion.

**Mixed exit.** Take $\rho=\lceil(a-h)m\rceil$, so $H+\rho\le am$ by integrality. When $h<a$ and $M_0\le x-1$, TORUS §1.1 applies, with $N_0=r-a$, $P_*=(H+\rho)w$. We have the bounds
$$
 N_0/a^2\ge n_0=r_*x,\quad \rho/a^2\le\rho_0=(1-h/a_+)M_0+1/a_-^2,\quad
 H/b\le H_0=hM_0/x,\quad
 P_* /(b\rho)\le U_*=(1+1/x)/(1-h/a_-).
$$
Check $n_0\ge2\rho_0$. Use MIXED_GROWTH (M) with $2\le n\le12$, $q_0=\lfloor\max(3,Q_0(1+(1-2/a_-)/z))\rfloor\le\lfloor E/b\rfloor$, $g_0=\min(n,\lfloor a_-/q_0\rfloor)$ blocks, $t_i=t'=\min(\lfloor a_-/g_0\rfloor,q_0)$, and positive multiplicities $n_i$ as equal as possible with sum $n$. Put
$$
 B_*=\prod_i\binom{t'+n_i-1}{n_i},\quad
 T_0=(1-nH_0/t')\min(B_*/a_+^2,n_0),\quad
 A_0=n(1+K_* H_0/a_-)/a_-,\quad
 \pi_0=1-\frac{n(n-1)}{2a_-x}.
$$
As in LINEAR_MIXED §3 the actual column sizes are at most $K_*$, so the moving cost divided by $a^2$ is at most $A_0$. The successful test for some $0<\epsilon<1$ is
$$
 \epsilon T_0>A_0,\quad\pi_0>0,\quad
 \rho_0\left(\frac{U_*}{1-A_0/(\epsilon T_0)}\right)^n
              <(1-\epsilon)\pi_0T_0 .
$$
Indeed take $d_*^n=(1-\epsilon)\pi_0 T_0/\rho_0$ in (M). Since the true distinct-column probability $\pi\ge\pi_0$, the denominator of the cost there is at least $\epsilon\pi T_0a^2$, giving a strict contradiction. There is no independence assumption on the unknown coefficients or moving quotient.

**C.** Run python3 balanced_hessian.py with assertions enabled. The recursion splits only integer first-axis intervals or real aspect intervals, always covering the parent. It verifies 646 leaves: 39 empty, 169 covered by §1, 403 by submersion and 35 by mixed growth. These are boxes, not tensor formats. No random test is used.

The generic defect is thus impossible. A full minor of the actual tangent matrix is a nonzero integer polynomial of degree at most $2abc$, so successive univariate interpolation gives the official grid witness. **O:** This proof alone does not dispose of smaller first axes. No Lean or official-verifier acceptance is claimed.
```

### paper/original/eleven-hundred-and-fourth-gap/HUNDRED.md

```markdown
# Single private donor and the first-axis cutoff 100

**M+C.** With the same hypotheses, notation and frozen dependencies as BALANCED_HESSIAN.md, strict rectangular H3 holds for all $a\ge100$. This extends that proof through $100\le a\le141$. By its input seven-eight-closure we again only need $b<100a$. The following are the only changes to its interval argument.

## 1. A smaller packet threshold with one private donor

Use the negative-budget notation $Y=E-sL>0,\ W=s(s-1)$. For $20\le s<30$ and
$$
          L\le2s(s+1)+1,\qquad L-2Y\le2W                         \tag{1}
$$
we can apply the construction of NEGATIVE_BEYOND without its $s\ge30$ hypothesis. Here $J=L-Y>s(s+1)$, so $J>L/2$ by integrality. In the notation of that manuscript the quotient is $q=1$, the remainder is $R=Y$, and $G=J-R\le2W$. The letter $R$ here is not the critical rank. In particular each low group has at most one private high donor. We verify the new incidence estimates, retaining all actual packet and normalized shared-edge constructions.

Use §§1–3 of NEGATIVE_BEYOND with $T=W-2,\ W\ge380$. The weight construction and the two-piece split need only the subset sums of $2,\ldots,s-1$ with the two exceptional end holes handled by disjoint pairs. We claim each target meets at most **14** ordinary templates, counting the free units. If there is no initial positive residual below $T$ after distributing free units, just tile: $d_i\le W+s(s+1)+1$ since $Y\le s(s+1)$, so $z_i\le3$ and each list touches at most four tiles. Zero lists do not count as active.

Otherwise $G>W$, whence $R<(L-W)/2<W$ by (1). Each list has $d_i\le2W$, $z_i\le2$. We use the tiny-list algorithm of §3. Recall $m$ and $n$ count the bins of the two types, $u=m+n$; $n>0$, $m/n\le(R+3)/(G-3)$ since $J/u<3$. Write $D'=G-W$. For $R\ge16$ the initial excess in each last-list bin is at least
$$
 Y'=R-3-2(R+1)/W\ge .8R,\quad
 \frac{m(D'+1)}{nY'}\le
 \frac{W+1}{2W-3}\frac{R+3}{.8 R}<\frac34 .
$$
For the ratio use that $(G-W+1)/(G-3)$ increases up to $G=2W$. Therefore, by the shortfall accounting in §3, more than $n/4$ last bins stay available. Choosing the least used gives at most $1+4u/n<10$ complementary pieces in any bin, using $u/n\le1+(W+2)/(W-2)$. For $R<16$ a bin initially holds at most $T+18$ so receives at most ten such pieces (each of size at least two); after ten it is below $T$ and can need only one final piece. In either case a bin with at most two complements meets at most four further tiles. A bin with three to nine complements has remaining length at most $2W-6<2T$ and meets at most three further tiles. Including at most two ordinary free units proves the claim.

Thus the greedy placement of shared units works since $p-B\ge u/2>(J-3)/4>28$ (here $B$ is the number of pairs and $p$ the number of templates of NEGATIVE_BEYOND). The forbidden degrees for actual source assignment are at most $10$ and $29$, with sum below $c$. The normalized pair specialization in §5 is unchanged. For the exterior count $N$ there, the critical label count $r$ satisfies
$$
 r-N\le s+(s+1)+14s+3=16s+4\le L-4s
$$
by $L>s(s+1)$ and $s\ge20$. Since $a\ge100\ge3s+2$ the same sum-of-squares rectangle test works; more explicitly the total size is at most $r-N\le L-4s\le2(b-s)$ and each size at most $s+1\le(a-s)/2$. Also $N>ab/2-2b>\max(4a-6,2b+4)$, while $\delta<J<L\le2b$. With at most one private lift there is no varying-ratio relation of size at least two; proportionality is excluded as in §5 by $f(s+1)-E\ge1$. All other fixed-label tests, incidence, genuine divided columns and interpolation of that proof now apply. This proves (1), not just its numerical budgets.

## 2. Sharper interval exits

For $20\le s<30$ and $L\le2s(s+1)+1$, the remaining cases must therefore have $Q<s+1/2-W/L$. For $s\ge30$, BALANCED_HESSIAN §1 actually verified the WIDE_FREE criterion $Y^2+2WY\le(s-20)LW$ (and all smaller $Y<W$). Apply it with $Y<L-s(s+1)$, evaluated at the upper endpoint of $L$: the function
$$
 \frac{(L-s(s+1))(L-s(s+1)+2W)}{L}
$$
is increasing for $L>s(s+1)$ since it is the product of the two increasing nonnegative factors $1-s(s+1)/L$ and $L-s(s+1)+2W$.

In the final submersion exit only, replace the lower old-count fraction $r_*$ by
$$
 r_1=1-\frac{q(1+1/x)}{a_-}-\frac{h+h/G+2}{a_-^2x}.
$$
Indeed the selected count is at most $h+h/G+2$ by BALANCED_HESSIAN §5. Recompute the auxiliary rank test with this fraction and the same positive square-root lower bound. The earlier compressed Hessian bound is unchanged, as are all mixed growth tests.

**C.** Run python3 hundred.py with assertions enabled. In one box the interval $1<Q<2$ is split at $8/5$ (test both $Q<8/5$ and $Q\ge8/5$). The replay verifies 792 boxes: 151 empty, 119 width exits, 56 short-bin exits, 330 submersion exits, 135 mixed-growth exits and the one split. Together with BALANCED_HESSIAN these imply the full critical tangent and integer-grid statements from $a=100$. **O:** Smaller first axes remain for separate arguments. No general H3 or official-checker claim follows from this addendum.

The frozen companion BALANCED_HESSIAN.md is at `141001c10a68f0a6627a01fb447b7a6a893048dd`, `Friedland/Workstreams/RECT-H3/2026-12-16/balanced-hessian-and-third-gap/BALANCED_HESSIAN.md`.
```

### paper/original/fortyeight-and-hall-windows/FORTYEIGHT.md

```markdown
# A mixed long selection and the unconditional first-axis cutoff 48

**M+C.** At every strict rectangular H3 format with $a\ge48$, the critical tangent span is full, hence the grid witness exists. This extends BALANCED_HESSIAN, HUNDRED and SIXTYFIVE and uses their frozen inputs. In addition use HALL_WINDOW for $a\ge48,b\ge4a,0<c-L\le b/3$ (its first four gaps are already closed), and at e4a9da0519249347ba7059daf27d2121e06b2634 under Friedland/Workstreams/RECT-H3/2026-12-16 use half-billion-and-middle-strips/FOLDED_CROSSES and fixed-axis-and-finite-exception-reduction/OLD_CODE_GROWTH §1.

The already established reductions leave
$$
48\le a\le64,\quad 1\le X=b/a<400,\quad c>L=a+b-2,\quad
r=\lceil abc/(L+c)\rceil,\quad E=ab-r>3b,\quad Q=E/L.
$$
Here $r>ab/2$; after canonical equality and nonnegative budgets the integer $s=\lfloor Q\rfloor$ has $2s+1\le a$ and $0<Y=E-sL<L-s(s+1)$. Write $W=s(s-1)$, $\kappa=W+Y$, $f(z)=z(L-z+1)$. We prove two new tools and spell out all quantitative changes in the exact rational replay. The proof does not infer generic rank from an integer routing count.

## 1. A width criterion beginning at six

For $s\ge6$ we use
$$
 Y^2+2WY\le M LW,\qquad
 M=\begin{cases}
 3&6\le s\le9,\\
 7&10\le s\le14,\\
 13&s=15,\\
 10&16\le s\le19,\\
 s-9&s\ge20 .
 \end{cases}
$$
We verify the hypotheses actually used in NEGATIVE_BEYOND, SMALL_Y, MULTICAST, FREE_M and WIDE_FREE. Their tangent columns, shared-edge normalizations, exterior-label incidence arguments and common finite intersection of opens are retained.

### 1.1. $Y<W$, $L\le2\kappa$

In NEGATIVE_BEYOND notation $J=L-Y>W>Y$, quotient $q=1$, remainder $R=Y$, $G=J-R\le2W$. Here $R$ is not $r$. At $s\ge20$ use SIXTYFIVE §2: its 14-template proof for $20\le s<30$ still works, since $r-N\le16s+4\le L-4s$, using the second-vector test whenever $a<3s+2$, and $ab/2-2b>\max(4a-6,2b+4)$.

Suppose $6\le s\le19$. Let $m,n$ be the two bin counts, $u=m+n$. Since $u>(J-1)c/L-1>J-2$, $J/u<2$. The weight construction and arbitrary two-piece split of NEGATIVE_BEYOND §2 still apply ($s-1\ge5$). Here every adjusted demand $d_i\le2W$, and the number $z_i$ of free units on that target is at most two. The final tiling by length $T=W-2$ meets at most four templates per bin. For initial tiny bins $G>W$, the excess and available-bin bounds of NEGATIVE_BEYOND §3 give
$$
 Y'=R-3-2(R+1)/W,\qquad
 \frac mn\le\frac{R+2}{G-2},\qquad
 \frac{m(G-W+1)}{nY'}\le\frac{W+1}{2W-2}\frac{R+2}{Y'}
$$
when $R\ge16$. If the last quotient is at most $\theta<1$, at least $(1-\theta)n$ last-list bins remain available and the least-used choice gives at most $1+(u/n)/(1-\theta)$ complementary pieces.

For $6\le s\le7$ one has $W\ge30,\ Y'\ge.74R$, so $\theta=.82$ works and $u/n\le1+32/28$. Thus there are at most 13 complementary pieces. For $R<16$ the bound is ten as in NEGATIVE_BEYOND. Including free units and final tiles, 19 templates suffice.

For $s\ge8$ we have $W\ge56$. When $16\le R\le30$, use $Y'\ge.76R$, $\theta=.77$, $u/n\le1+32/54$; when $R\ge31$ use $Y'\ge.86R$, $\theta=.65$, $u/n\le1+58/54$. In each case there are at most seven complementary pieces. With three or more such pieces the remaining length is below $2T$ so at most three final tiles suffice; otherwise four suffice. If $R<16$, the initial $d_i$ is at most $W+16=T+18$. With $h$ complements, $h+z_i\le9$ if the residual is at least $T$, followed by at most three tiles. Otherwise $h+z_i\le10$ (just before the last complement the residual was at least $T$), followed by at most one tile. Thus **12** ordinary templates suffice in this range. Moreover a target with a private donor receives at most six templates: with no initial tiny bin this follows from direct tiling; with a tiny bin, a private-demand list is at most $W$ since $G>W$, so at most two complements can be received before the residual falls below $T$. If a complement is received, the residual is at most $T$ afterwards and at most two final tiles suffice.

Write $d_*=19$ or $12$ respectively. Greedy bridge placement needs $p-B>2d_*$ in the notation of NEGATIVE_BEYOND. Here $p-B\ge u/2$, and $c/L>24/(s+1)-1$ since $ab/L\ge a/2$ and $E+1\le(s+1)L$. Thus $u>76$ through $s=7$ and $u>48$ afterwards by $J>s(s+1)$. The forbidden-degree sum is at most $10+2d_*+1<c$.

For projected rectangles, $b\ge b_{\min}=\max(a,s(s+1)+3-a)$. When $a\ge3s+2$ verify $(s+1)^2+d_*s^2+9\le(a-s)(b_{\min}-s)$ to use the sum-of-squares test. Otherwise verify $b_{\min}-s\ge\max(d_*s+3,s+1+6s+3)$ using the private improvement above; this is the independent second-vector test. In both cases $r-N\le(d_*+2)s+4$ gives $N>\max(4a-6,2b+4)$, checked at $b_{\min}$ by monotonicity. There is at most one private lift, so no multi-lift relation remains. The proof of genuine normalized rank in HUNDRED §1 now applies.

### 1.2. $Y<W$, $L>2\kappa$

Use $K=L/15+1$. When $Y\ge15$ apply the single-exception construction of MULTICAST; there are $v=\lceil cY/L\rceil>Y$ clusters and the even increments with one optional odd are available by the inequality in its §1. All owner and tiling bounds in §§1–3 hold with this $K$.

For $1\le Y\le14$ take the concentration in SMALL_Y, including inactive singleton owners. We detail a refinement allowing $W=30$. There are $v=\lceil cY/L\rceil$ active clusters with budgets $L,\ldots,L,b_v$, $b_v\in[1,L]$, remainders $d_j$ modulo $\kappa$. Write $P=\sum_j d_j$. A full budget has remainder $<L/3$ as $L>2\kappa$. The last remainder is at most $b_v/3+2\kappa/3$, so
$$
 P<c(Y+1)/3,\qquad v/c<(Y+1)/L .
$$
The number of active owners is at most $(cY-P)/\kappa+v$. Reserve the same parity bridges as in SMALL_Y. Each inactive owner's adjusted list is $W+Y-(Y\bmod2)$.

For even $Y$ use full templates of length $W$ for the shortfall chains; for $Y=1$ use short ones of length $W-2$. For odd $Y\ge3$ either type can be used. Put $\rho=Y,2,Y-1$ respectively. A positive adjusted partial list below the chosen template length is filled from one template and the complement given to a fresh inactive owner. The initial shortfall is at most $d_j$. The next shortfall drops by at least $\rho$, even upon changing template lengths, since the inactive list exceeds every permitted next length by at least $\rho$. A list at least the next template length is left for final tiling. The number of chain templates and fresh owners used is at most $P/\rho+v$.

Set $\ell=\max(2a-2,2\kappa+1)$ and $v_0=(Y+1)/\ell$. The replay checks
$$
 Y/\kappa+2v_0+(1/\rho-1/\kappa)(Y+1)/3+
 \mathbf1_{Y\ {\rm even}}v_0/2<1 .
$$
Thus enough inactive owners exist; for even $Y$ this also leaves at least $B$ untouched inactive owners since the number of bridges $B\le v/2$, and leaves enough full templates. For odd $Y$, $B\ge c(1-Y/\kappa-v_0)/2>4$. For $Y=1$ the replay checks this last fraction exceeds $1/3+v_0$, ensuring enough short templates. The other odd cases need no specified type count.

The remaining positive lists are at least $W-2$. Concatenate and tile as in SMALL_Y; for even $Y$ put untouched inactive owners first and the short templates first. Every template reaches at most two lists. Since each list has length at most $W+14\le2(W-2)$, each cluster touches at most three tiling templates plus at most one prior incoming piece. Thus the same bridge Hall argument works. Cluster size is at most $L/W+1\le K$.

For all these $Y<W$ the following checks are made with $\ell=\max(2a-2,2W+3)$, $b_0=1-(a-2)/\ell\le b/L$, $C_*=\max(1,ab_0/(s+1)-1)<c/L$. Use $K/L\le1/15+1/\ell$, $8K+11<c$, $6s+6\le b$, and
$$
 r-N\le(2L/15+7)s+4,\qquad
 N-2aK>2L,\qquad f(2s)-E>L+K+2.
$$
The first follows from MULTICAST and the remaining gates use $r>ab-(s+1)L$ and $f(2s)-E>sL-4s^2+2s-W$. As in SIXTYFIVE, $s+1+v_i+5\le6s+6\le b$ suffices for each individual rank, with equality allowed for the size of an independent list. No three-owner test is needed.

### 1.3. $Y\ge W$

At $s=15$ first use $M=10$; use $M=13$ only if the former gate fails. In that case $Y>8W$ by $L>Y$. In all other cases use $M$ as displayed. Let $Y_0=8W$ in the second step at 15 and $Y_0=W$ otherwise. Take $K=ML/Y+1$ and use FREE_M with $M$ exceptions per cluster except for its one optional remainder. The gate gives $ML/Y\ge Y/W+2$, so the required residue bound holds. The number of clusters is at least $v/M>Y/M\ge10$. Use the same ordinary list allocation, two-face templates and clean matching as MULTICAST.

Each cluster has at most two short templates intersecting its ordinary lists. A positive demand $P_i$ is at least $W$ and at most $\kappa$. The adjusted length is at most $P_i+1$. Dropping the two boundary templates and allowing total discounts of four gives this bound on ordinary incident labels, also valid with $v_i=0$ for a zero list:
$$
             v_i\le s(2+(P_i+5)/W)\le 3s+(Y+5)/(s-1).
$$
Put $\ell=\max(2a-2,Y_0+s(s+1)+1)$, $b_0=1-(a-2)/\ell$, $C_*=\max(1,ab_0/(s+1)-1)$, $\widehat K=M/Y_0+1/\ell$. Below $m_0$ denotes the actual cluster exception count. The replay checks the following comparisons:
$$
 \begin{gathered}
 (r-N)/L\le\Delta=s(2M/Y_0+1/W)+(6s+M+3)/\ell,\\
 C_*>8\widehat K+2/W+9/\ell,\qquad
 ab_0-(s+1)-\Delta-2a\widehat K>M+1,\qquad
 s-1-(3W+2)/\ell>M+\widehat K,\\
 (b-s-m_0-v_i-5)/L\ge B_0
 :=b_0-(4s+M+5+(5-s(s+1))/(s-1))/\ell-1/(s-1)>0 .
 \end{gathered}
$$
Here the first inequality follows from $r-N\le(2K+Y/W+4)s+m_0+3$. The inequalities guarantee the clean source Hall bound and $N>m_0L+2aK+b,\ N>4a,\ f(2s)-E>m_0L+K+2$, using $f(2s)-E>(s-1)L-3W$ and $K>2$. The last uses $Y<L-s(s+1)$.

**The projected two-owner test.** For $6\le s\le19$ we have $a\ge2s+M$. The image of one owner under all its $m_0$ exceptional restrictions is then the entire compatible space in MULTICAST (2) with the restriction $q_j(B_i)=0$ **removed**. Indeed the original fixed-label space has dimension $N+d_i$, $d_i=\kappa-P_i$, as there. Killing all exceptional rows and columns amounts to projecting out $m_0$ further independent marks in each axis. The first quotient still contains $a-s-m_0\ge s$ dimensions, sufficient for each ordinary group and the at most three special first vectors. All active and special second vectors remain jointly independent by $B_0>0$. Consequently the fixed ordinary and normalized cells retain their ranks. Exactly the $m_0$ exceptional radial equations become automatic; the remaining scalar tests still have generic rank up to capacity, with positive space left since $N>m_0 L$. The dimension drop is
$$
 (a-s)(b-s)-(a-s-m_0)(b-s-m_0)-m_0
 =m_0(L-2s-m_0+1),
$$
exactly the compatible space dimension. For any two owners both pairs of marked spans are independent modulo the corresponding exceptional spans. Hence as in MULTICAST §4 a common annihilator is represented on each axis by combinations of exceptions only. Its off-diagonal coefficients vanish by the two-by-two minors of the weight matrix. Thus **every support of at least two owners** gives the full joint rank $m_0L$; this includes a support on which some $d_i$ are zero. Singleton support is excluded as in MULTICAST.

For $s\ge20$ the same replay checks
$$
 3(s+v_i)+M<b,\qquad (a-s-M)B_0>\Delta,\qquad
 2s+v_i+M-1<L/2,
$$
in the first inequality using the uniform upper bound for $v_i$, and $(m_0-1)(s+1-m_0)\ge2s$ on $4\le m_0\le M$. Also $2v_i\le P_i$ by the displayed incident count and $P_i\ge W$ whenever positive. These are the fixed-space, homogeneous prescription and small/large support gates of SIXTYFIVE and WIDE_FREE. For $m_0=1$ the single-exception computation suffices. For $m_0=2,3$, use the two-owner lower bound in FREE_M from $2v_i\le P_i$ and three-owner spanning as in WIDE_FREE; the $(m_0-1)(s+1-m_0)$ comparison is needed only from four onwards. This finishes all changed numerical and geometric checks, and MULTICAST §5 now proves the actual simultaneous rank. No exterior or sharing condition is left as an assumption of the width criterion.

## 2. Simultaneous full planes and long singleton selections

We next sharpen the moving-quotient test of TORUS §1.1. Use its genuine defect notation, in particular $J_i\subset S\cap T_i,\ m=\dim J_i>0,\ H=\dim S,\ w\le L$. Assume $m\le b-a$. Choose $a-2$ marked indices bearing their entire $m$-planes $J_i$, and $k$ further marked indices bearing one general contact direction each, with
$$
                        a-2+2(k-1)< b.
$$
Every singleton has nonzero first velocity by the true-dependence and STATIONARY_FOURIER argument of OLD_CODE_GROWTH §1, using the same hypotheses as there. Assume the labels outside the selected sets span both axes; it suffices that $N=r-a+2-k\ge b$.

The selected tangent lifts are independent modulo the **selected** radials. In a relation, project the first axis by the span of the $a-2$ full first marks. For any singleton, its first velocity remains nonzero modulo its own first mark in this quotient. Indeed its nonzero projective first velocity can be fixed before choosing the full labels; outside first marks span modulo its first mark and velocity, and every prescribed subset of $a-2$ has the same generic rank by permutation symmetry. Next its second mark avoids the span of the $a-2$ full second marks and the other $k-1$ singleton second marks and velocities. Fix the latter choices first. The spanning assertion and symmetry on the remaining indices give the avoidance since the displayed dimension bound is strict. These finite generic conditions coexist by irreducibility, as in OLD_CODE_GROWTH.

Now test the projected relation by a second functional killing just this span and nonzero on the singleton mark. The unprojected first velocities from full indices have second factors among the full marks, so their terms vanish. Modulo the singleton first mark the only remaining term forces its coefficient to vanish. Do this for all singletons. Their radial coefficients also vanish, by the same test and the nonzero projected first marks. The full batch alone is independent modulo its radials by the selected-plane argument of TORUS §1.1: first marks are independent, second velocities projectively span dimension at most $m\le b-a$ at any one mark, and the other selected second marks are independent modulo that velocity space and its mark. This proves the assertion.

Consequently, in addition to its original case, TORUS (1) holds for
$$
 N=r-a+2-k,\quad P_*=(H+\rho)w,\qquad
                 H+\rho\le(a-2)m+k .
$$
Indeed retain a basis of the projected image and $\rho$ extra lifts, form scalar relations and apply the moving-subspace correction just as there. Independence of selected lifts modulo selected radials makes the outside coefficient rank $\rho$; outside permutation symmetry makes it full spark. The moving cost is at most $(H+\rho)w$. No assumption of general contact planes is introduced.

## 3. Ordered products after arbitrary moving cuts

Use the setting, balancing, notation and proof of MIXED_GROWTH §§1–3, in particular $N\ge2\rho$. Here $q_0\le\lfloor E/b\rfloor$, $a_-\le a$, and $K_*\ge\lceil E/b\rceil$ are positive integer bounds. Define
$$
 B_n=\#\{(j_1,\ldots,j_n)\in\{0,\dots,q_0-1\}^n:\ \textstyle\sum j_i<a_-\}.
$$
In each ordered tuple of $n$ distinct columns choose $q_0$ forms per parent plane in joint linear general position. As in MIXED_GROWTH §4 this is simultaneous for generic owners, with separate choices for each tuple. The $B_n$ indexed products are independent by its triangular evaluation: annihilate the earlier forms in each slot, not the selected ones, and order by total index.

After arbitrary cuts of codimensions $h_i'$ as in MIXED_GROWTH §2, inside each chosen list span take a basis of the surviving subspace in echelon form with **last** nonzero index as pivot. At most $h_i'$ indices are unavailable. For tuples of surviving pivots of total $<a_-$ the products of basis elements are again independent: each expands into its own nonzero pivot product and products of strictly smaller total, all in the previous independent set. Missing any one index loses at most $B_{n-1}$ tuples. Thus the cut product rank $B'$ is at least
$$
 B_n\left(1-\frac{B_{n-1}}{B_n}\sum_i h_i'\right)_+ .
$$
This bound covers correlated cuts; a choice of pivots does not add parameters to the evaluation estimate (8) of MIXED_GROWTH, which concerns the whole product of the cut planes.

There is also a saving in the old-label support loss. Let $W'$ be the fixed minimizing subcode of dimension $v$ in that proof, and $S_0$ the support size of a general word of $W'$, so $Nv/\rho\le S_0\le N$. Conditioned on distinctness, each of these supported labels is lost to a chosen owner column with probability $n/b$; the label belongs to exactly one owner column. Evaluation (8), the product bound and $\mathbb E h_i'=H/b$ therefore give conditional expected dimension at least
$$
 \left(1-\frac{nH B_{n-1}}{b B_n}\right)\min(B_n,S_0)
              -nS_0/b-n K_* H/b .
$$
Put $T_*=(1-nH B_{n-1}/(b B_n))\min(B_n,N)-nN/b$. If $T_*>0$, the preceding lower bound is at least $T_*v/\rho-n K_* H/b$, since $\min(B_n,S_0)\ge(S_0/N)\min(B_n,N)$. This also holds at $v=0$. The averaging, iteration and minimization of MIXED_GROWTH now give for every $d>0$ with $d^n\rho<\pi T_*$,
$$
 d\left(1-\frac{\pi n K_* H/b}{\pi T_*-d^n\rho}\right)
 \le \frac{P_*}{b\rho} ,
$$
where $\pi$ is the distinct-tuple probability. Thus losses at supported owners are not charged a second time as a fixed cost.

## 4. Exact rational intervals

Use the contact flag, balanced graph projection, compressed Hessian and submersion steps of BALANCED_HESSIAN, HUNDRED and SIXTYFIVE. The following lists all modifications to their interval proof; local variables in fortyeight.py use a,A for $a_-,a_+$, x,z for the aspect bounds $x\le X\le z$, and Q,q for the lower and upper ratio bounds $Q_0\le Q\le q$.

* By HALL_WINDOW and the already closed small gaps, $D=c-L>D_0 b$ where $D_0=1/3$ for $x\ge4$ and $0$ otherwise. Thus also impose $q\le a_+/(2(1+(1-2/a_-)/z)+D_0)$ and $\xi=(E+\theta)/(ab)\le1/(2+D_0/(1+1/x))$, where $0\le\theta<1$ and $E+\theta=abL/(L+c)$. These caps preserve the bound $\eta\ge L/D$ in the earlier estimates. Any discarded zero-width ratio box is empty under the strict natural bounds or is just an excluded left endpoint when the splits use intervals open on the left and closed on the right. The test of §1 is $(q-s)((q-s)a_+L_++2W)\le MW$ since $Y/L=Q-s$, $L_+=1+z-2/a_+$. Apply FOLDED_CROSSES at $x\ge a_+$ and $q\le a_-/4$.
* In each balanced graph decomposition with $\ell\le E/B\le h_*$ and $B\ge B_*$, the largest block divided by $B$ is at most $\min(2,h_*/\lceil\ell/2\rceil+1/B_*)$. Therefore use $k$ divided by this upper bound in place of $k/2$ in (B) of BALANCED_HESSIAN. Both orientations use the same refinement.
* In the nodal calculation of SIXTYFIVE §4, allow every group count $t=2,\ldots,\lfloor V/2\rfloor$, distributing the same $V=\lfloor Q_0\rfloor+1$ nodes evenly. Then $g_0=V-t$, and replace $4-\beta_+$ by $t-1-\beta_+$ and $\lceil V/5\rceil$ by $\lceil V/t\rceil$. Indeed each group still has size at least two, all nodes are freely evaluable before sample conditions, and the endpoint at $b$ in LINEAR_MIXED (7) costs at least $(g_0-1-\beta-\sum_i(s_i-1))b=(t-1-\beta)b$. The replay clips a negative additive upper correction in $m/a$ to zero, so using $a_-$ as denominator is valid.
* In the mixed exit write $M_0$ for an upper bound on $m/a$, $h$ for $H/m$ as an upper bound. Require $M_0\le x-1$. Try $(u,k_*)=(0,0)$ or $(2,(x-1)/2)$ with $a_->h+u$. Choose
$$
                 \rho=\lceil (a-u-h)m+k_*a\rceil .
$$
In the first case use TORUS with $a$ full planes. In the second use §2 with $k=\lceil k_*a\rceil$, since $a-2+2(k-1)<b$, $H+\rho\le(a-2)m+k$, and $N\ge b$ by $r>ab/2$. With $r_*,\gamma,K_*$ as in BALANCED_HESSIAN (§5 uses $\gamma=1+1/x$ here), take
$$
 \begin{split}
 N/a^2&\ge n_*=r_* x-k_*/a_-,\\
 \rho/a^2&\le\rho_*=(1-(h+u)/a_+)M_0+k_*/a_-+1/a_-^2,\\
 H/b&\le H_0=hM_0/x,\qquad
 P_* /(b\rho)\le U_*=\gamma\left(1+\frac{hM_0}{(a_--u-h)M_0+k_*}\right).
 \end{split}
$$
Require $n_*\ge2\rho_*$. Take $q_0$ and $\pi_0$ as before. Compute $B_n$ by inclusion-exclusion, and use in the same strict $\epsilon$ test
$$
 T_0=(1-nH_0 B_{n-1}/B_n)\min(B_n/a_+^2,n_*)-n/a_-,
 \qquad A_0=n K_* H_0/a_-^2 .
$$
At a successful test these bound $T_*/a^2$ below (use $N<ab$) and $nK_*H/(ba^2)$ above. The contradiction follows from §3 by taking $d^n=(1-\epsilon)\pi_0T_0/\rho_*$ as in BALANCED_HESSIAN.

**C.** Run python3 fortyeight.py with assertions enabled. The construction comparison loops check 395 parameter groups including the second step at 15. The cover has 1,439 aspect/axis leaves; the 396 marked Q_split each check 16 successive subintervals and the five low_split leaves split the first layer at $8/5$. Thus this is an exact verification of analytic comparisons, not tensor sampling. No defect can occur on any of the boxes. Full actual critical rank yields the integer-grid witness by the nonzero literal-minor interpolation in the earlier proofs. **O:** This manuscript alone does not establish the smaller first axes or formal verification.

Frozen integration inputs: [HALL_WINDOW](HALL_WINDOW.md) of this packet, SIXTYFIVE at `1660eff1a996e3ec08a68beabc19a621409667b0`, HUNDRED at `43bae3607abe7242e4c23cc53e7fd4f7fe8072a9` and BALANCED_HESSIAN at `141001c10a68f0a6627a01fb447b7a6a893048dd`.
```

### paper/original/fortyeight-and-hall-windows/HALL_WINDOW.md

```markdown
# Cyclic Hall windows and a width-free first third

**M.** In strict H3 write
\[
 4\le a\le b<c<(a-1)(b-1),\quad L=a+b-2,\quad t=c-L,
 \quad R=\left\lceil\frac{abc}{L+c}\right\rceil,\quad
 E=ab-R,\quad \sigma=RL-cE .
\]
If \(a\ge25,\ b\ge4a,\ t\ge5\), then **either** of the conditions
\[
      3t\le b \qquad\text{or}\qquad
      t^2+(a+3)t\le 2(a-7)L                                      \tag{W}
\]
suffices for actual full tangent rank and the integer H3 conclusion. In particular the second test includes \(t^2\le ab\): with \(x=\sqrt{b/a}\), the difference between right and left after division by \(a^2\) is at least
\( .44 x^2-1.12 x+1.3248>0\).
The lower shifts \(1,\ldots,4\) are separate inputs, not needed below.

Dependencies: under 2026-12-16 at e4a9da0519249347ba7059daf27d2121e06b2634, use the cyclic discrepancy method of SEVEN_EIGHT §1 (with the binary primitive fixed by direct difference below) and SIX_GATES §§1–2 (the mixed construction and its integer-rank conclusion, not a numerical width threshold). For §1 use the companion split-ladder geometry, slot placement and anchored arbitrary-margin theorems, in particular the sharper arbitrary-margin and automatic packet-length statements §§3–4. We distinguish the raw discrepancy \(X_g\) below from the slack-adjusted one denoted \(X_g\) in SIX_GATES.

## 1. A sufficient cyclic Hall test

Use cyclic indices modulo \(a\), and put
\[
 M_i=\lfloor (i+1)R/a\rfloor-\lfloor iR/a\rfloor,\quad
 K_i=b-M_i,\quad d_i=M_i+M_{i+1}-b,\quad S_i=M_id_i,
\]
\[
 e_g=c-M_g-M_{g-1},\quad N_g=R-M_g-M_{g-1},\quad
 X_g=K_ge_g-N_g .
\]
Assume \(M_i,K_i,d_i,e_i\ge1\), and \(\min M_i\ge\max K_i\). Choose integers \(Z_g\ge\max(0,X_g)\) with \(\sum_gZ_g=\sum_i S_i\). In fact \(\sum_i S_i-\sum_g X_g=\sigma\) by expansion. Fix \(2\le h\le a-2\), \(2\le k\le a-h\), allow sender \(i\) to use \(i+k,\ldots,i+k+h-1\), and denote the \(h\) possible visiting senders at \(g\) by \(J_g\). Suppose:

1. For each \(i\),
\[
 M_i\ge(h-1)(d_i+2),\quad n_i^*=\left\lfloor\frac{M_i-h+1}{d_i+1}\right\rfloor,\quad
 \lceil M_i/n_i^*\rceil\le\min_g e_g .
\]
The last test is automatic for \(a\ge4h+12\) by the companion anchored theorem.
2. For every \(g\),
\[
 \sum_{i\in J_g}M_i+Z_g+(e_g-1)\max_{i\in J_g}d_i\le K_ge_g .         \tag{1}
\]
3. For every cyclic interval \([p,q]\) of length between \(1\) and \(a-h\),
\[
 \sum_{i=p}^q Z_{i+k}\le\sum_{i=p-h+1}^{q}S_i .                     \tag{2}
\]

Then H3 holds. To see integral transport, replace the recipients by \(Z_g\) copies, senders by \(S_i\) copies; Hall reduces to testing whole recipient sets. Index recipients by \(i=g-k\), so the sender neighborhood of \(i\) is \([i-h+1,i]\). If the union of neighborhoods is the whole cycle, use equality of totals. Otherwise cut at a missing sender, and consider each connected component of the union, thus an interval \([p-h+1,q]\) where \(p,q\) are the extreme recipient indices belonging to that component. Filling recipient holes only increases demand, so (2) suffices after summing over components.

Now split each sender's margins by the sharper arbitrary-margin theorem. Its lengths fit every receiver, its full-kernel dimension is \(d_i\), and its targets are exterior (distinct from the sender and successor). Each receiver can reserve the whole of every visiting group, hence at most \(\sum_{i\in J_g} M_i\) labels. Since \(\delta_g=Z_g-X_g\ge0\), (1) is exactly the sufficient slot-load bound with this conservative count. The unguarded construction applies by the balanced successor inequality \(M_{i+1}\ge K_g\); the split-ladder proof realizes these rows simultaneously in the true tangent degeneration. This is not an assertion based solely on the integer transportation.

For \(k=2\), let \(C_i-C_{i-1}=S_i-Z_{i+2}\) with integral \(C_i\). A sufficient test for (2) is
\[
 \operatorname{osc} C=\max C-\min C\le(h-1)\min_i S_i              \tag{3}
\]
by summing differences on each interval.

## 2. Counts and discrepancy

For the remainder take \(a\ge25,b\ge4a,t\ge5\), and set
\[
 \mu=R/a,\quad\kappa=b-\mu,\quad m=\lfloor\mu\rfloor,\quad
 D=2m-b,\quad \bar d=2\mu-b,\quad d_0'=bt/(2L+t),\quad
 \mu_0=(b+d_0')/2 .
\]
The prime on \(d_0'\) denotes the unrounded value, not the class at vertex zero. Then
\[
 d_0'\le\bar d<d_0'+2/a,\qquad d_0'-2<D<d_0'+2/a,\qquad
 d_i\in\{\lfloor\bar d\rfloor,\lceil\bar d\rceil\}
\]
by consecutive flooring. In particular \(r=\min_i d_i=\lfloor\bar d\rfloor\ge2\): indeed
\(d_0'\ge5b/(2a+2b+1)\ge 2-2/(10a+1)\).
The unrounded \(R\) is thus at least \(a(b+2)/2-a/(10a+1)\), whose ceiling is at least \(a(b+2)/2\) since the latter benchmark is integral or half-integral. It follows \(D\ge1,\ m\ge b/2\). Also \(2D\le t\) by integrality and \(D<t/2+2/a\).

Set \(s_g=\lfloor(g+1)\sigma/a\rfloor-\lfloor g\sigma/a\rfloor\), \(Z_g=X_g+s_g\), \(k=2\). For \(u_i=M_i-m,\ \omega_i=-\{(i+1)R/a\}\), the discrepancy method of SEVEN_EIGHT (1) gives, up to a common constant,
\[
 C_i=(m+D)\omega_i+(2m-D-1)\omega_{i+1}
 +(m+t-2D+a-3)\omega_{i+2}
 -u_{i+1}-u_{i+2}-u_{i+1} u_{i+2}+\{(i+3)\sigma/a\}.
\]
Here the indexing and sign of the binary primitive are fixed directly: its difference is \(u_i+u_iu_{i+1}-u_{i+2}-u_{i+1}u_{i+2}\), exactly the quadratic terms after using \(u_j^2=u_j\) in \(S_i-X_{i+2}\). The identity is dimension-free; the remaining terms follow by taking differences using \(\omega_i-\omega_{i-1}=u_i-\{\mu\}\) and the zero sum of increments. The three coefficients are nonnegative with sum \(2b+a+t-4\); the binary and final fractional terms contribute oscillation at most four. Thus
\[
               \operatorname{osc} C\le2b+a+t.                      \tag{4}
\]

## 3. Quadratic branch

Assume \(t^2+(a+3)t\le2(a-7)L\). Then \(t<.7 b\): at \(t=.7b\), after division by \(ab\) the left is at least \(.49 b/a+.7\), exceeding \(2+2a/b\) for \(b/a\ge4\). Thus \(K_i\ge2\) by \(\bar d<.35b+.08,\ b\ge100\). Also
\[
 0< e_g=a-2+t-d_{g-1}<.95b,\qquad
 s_g\le(2L+t)/a+1\le3.2b/a+1 .
\]
With \(v=d_{g-1}-\bar d,\ u=M_g-\mu\) one has
\[
 Z_g=\mu\bar d-(\kappa-1)v-e_g u+(s_g-\sigma/a)
       >\mu\bar d-\kappa-e_g,
\]
using \(|v|,|u|<1\). For \(r\ge3\), \(\mu\bar d-\kappa\ge b\). For \(r=2\), \(d_0'<3\) implies \(t<3(2a+2b-4)/(b-3)<8\); then \(e_g\le a+3<b/2\le\mu\bar d-\kappa\). Hence \(Z_g\ge0\) in all cases.

If \(2\le r\le5\), take \(h=4\). By (4), \(\operatorname{osc} C<3b\le3\min S_i\). Also \(\max d_i\le6,\ \min M_i\ge50\), so the group lengths are at most \(2\max d_i+2\le14\le\min e_g\) by the anchored margin theorem and \(e_g\ge a-2+5-6\). For (1) use
\[
 N_g-\sum_{i\in J_g}M_i-s_g
 \ge(a-6)m-s_g\ge(a-6)b/2-3.2b/a-1>6(.95b).
\]
Here and below the \(h\) candidate visitors are disjoint from the two excluded owners.

If \(r\ge6\), take \(h=2\). Now \(\min S_i\ge3b\), \(M_i=d_i+K_{i+1}\ge d_i+2\); lengths are automatic since \(a\ge20\). Put \(e_0'=a-2+t-d_0'\). Then \(e_g-1\le e_0'<.95b\) and \(d_i\le d_0'+1+2/a\). The crucial exact identity is
\[
 \frac{e_0'd_0'}{\mu_0}=\frac{t(2a-4+t)}{2L+t}\le a-7 ,
\]
where the last inequality is equivalent to this branch. To prove (1), it suffices that \((e_g-1)\max d_i\le (a-4)m-s_g\). As \(m\ge\mu_0-1\), the needed rounding allowance is covered by
\[
 (a-4)+s_g+(1+2/a)e_0'
 \le(.25+.128+.01+1.08\cdot.95)b<1.5b\le3\mu_0 .
\]
This completes the cyclic Hall tests for the quadratic branch.

## 4. First-third complement

Suppose \(3t\le b\) but the quadratic test fails. Then \(b>10a\): otherwise
\[
 \frac{t^2+(a+3)t}{ab}\le10/9+1.12/3<
 1.44(1+.92/10)\le\frac{2(a-7)L}{ab}.
\]
Consequently \(t>10a/3\) by \(t^2+(a+3)t>1.44aL>1.44\cdot10.92a^2\). In particular \(b>250,\ m\ge125\). Since \(2L+t\le38b/15\),
\[
 D>d_0'-2>(10a/3)/(38/15)-2>30,\qquad
 7D<7b^2/(7b+6(a-2))+14/a\le b-16.
\]
For the last step the gap is at least \(138\cdot250/(7\cdot250+138)-14/25>16\). Hence \(D+2\le m/4,\ K_g\ge3m/4+1\), and all pairwise intersection dimensions \(M_i+M_j-b\le m/4\). This gives the triple and double intersection requirements of SIX_GATES §2.1.

Use the integer shift \(y_i=C_i+\lambda\) for which the midpoint of the extreme \(y_i\)'s differs by at most one from \((r+1/2)m/2\). In the notation of SIX_GATES,
\[
 q_i=\lfloor y_i/d_i\rfloor,\quad r_i=y_i-q_id_i,\quad
 \epsilon_i=\mathbf1_{r_i>0},\quad p_i=M_i-q_i-\epsilon_i,\quad n_i=d_i+1 .
\]
By (4), \(\operatorname{osc} C\le(73/15)m\). For each regular size \(P=p_i,q_i\) this gives
\[
 |P-m/2|\le ((73/30+1/4)m+1)/31+1<.10m .
\]
Indeed the shift contributes at most one before division, \(d_i\) differs by at most \(1/2\) from \(r+1/2\), and for \(p_i\) the single extra owner unit minus the upward rounding is of absolute value at most one. Thus \(.4m\le P\le.6m\), \(P-d_i\ge.15m,\ n_i\le P\le K_g\). Also \(e_g-2-n_i\ge a-9+t-2D\ge16\).

At target \(g\) write \(i=g-2,j=g-3,\ K=K_g,\ e=e_g,\ P=p_i,\ Q=q_j,\ n=n_i,\ n'=n_j\), and
\[
 T=Pn+Qn',\quad s=\epsilon_i(n-r_i),\quad u=\epsilon_j(r_j+1),\quad H_0=T+s+u .
\]
Each of \(s,u\) is at most \(m/4\). The recurrence gives
\(H_0=Ke-N_g+s_g+P+Q+\epsilon_i+\epsilon_j\le Ke\)
since \(N_g\ge(a-2)m,\ s_g\le(2L+t)/a+1\le.203m+1\).

Here are lower bounds for the joint regular rank \(\operatorname{reg}(K',l)\) of SIX_GATES §2.2, allowing \(l=e,e-1,e-2\) and any projected dimension \(0\le K'\le K\).

* If \(P,Q\ge l\), then \(P-\lceil Pn/l\rceil\ge l-n\ge16\), and likewise for \(Q\). Private widths and fractional pooling therefore give \(\min(T,K'l)\).
* Otherwise \(l\ge.4m\). Give each short cluster (\(P<l\), or \(Q<l\)) its own private width \(n\) or \(n'\), and a long cluster its own \(\lceil Pn/l\rceil\) or \(\lceil Qn'/l\rceil\). This realizes all \(T\) regular dimensions by the elementary and CUBE tests of SIX_GATES §2.2. The combined width \(U\) is at most \(2.5(m/4+1)+1\) since at least one is short and \(P,Q\le.6m\). In particular \(K-U\ge.125m-2.5\ge.105m\). Deleting middle coordinates from this witness loses at most \(l\) dimensions per coordinate, and padding loses none. Thus the regular rank is at least
\[
                 T-l\max(U-K',0).
\]
This is a minor bound for the projected regular family; projection and coordinate deletion act on the ordinary cluster matrices, so a witness also gives a generic bound by openness.

In both cases \(\operatorname{reg}(K,l)\ge\min(T,Kl)\), giving the three whole-slot tests of SIX_GATES §2.3 by \(H_0\le Ke,\ K\ge\max(s,u)\). For a nonempty subset of \(\nu\) ordinary regular blocks write \(w\) for total size, \(v\) for total size minus marked dimensions. Then \(w\le.6m\nu,\ v\ge.15m\nu\). Assume \(v<K\), since otherwise completion is automatic. If both active clusters are long at \(l=e\), then
\[
 ve+\operatorname{reg}(K-v,e)\ge\min(Ke,T+ve)\ge\min(Ke,H_0+w)
\]
since \(e\ge16\). Otherwise \(\nu\le6\) by \(K\le m\), and
\[
 ve+\operatorname{reg}(K-v,e)\ge T+e\min(v,K-U)
      \ge T+.4m\cdot.105m\ge T+5.25m>H_0+w .
\]
The last inequality uses \(s+u\le.5m\) and \(w\le3.6m\). This proves every ordinary-subset test, hence the actual mixed tangent rank.

Both branches use the genuine simultaneous specialization and nonzero minor conclusion of their geometric inputs. In particular some \(abc\)-row square minor of the tangent matrix is a nonzero polynomial in the original factors, of total degree at most \(2abc\) since each column is bilinear. Integer grid interpolation on \(\{0,\ldots,2abc\}\) in each coordinate yields the H3 witness; the dimension lower bound gives the claimed generic rank. No threshold on \(b/a\) beyond \(b\ge4a\) occurs in (W).

Use [ANCHOR_SPLIT](ANCHOR_SPLIT.md) §§3–4 for the sharper margin theorem and automatic packet-length estimates, and the fixed SPLIT_LADDER.md geometry it cites. The corrected cyclic primitive appears in SEVEN_EIGHT.md §1 at `b505b83240697dd4a9fd9153709471ad18f56122`.
```

### paper/original/seven-eight-closure/LINEAR_MIXED.md

```markdown
# The outer third-axis region at linear middle width

**M, with exact scalar replay C.** In strict rectangular H3 let $L=a+b-2,\ D=c-L,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ Q=E/L$. The literal tangent space at the critical number of points has full span, and the H3 grid witness exists, whenever
$$
 D\ge b/3,\qquad b\ge b_0(a):=
 \begin{cases}
 1000a&7\le a<25,\\
 400a&25\le a<100,\\
 100a&a\ge100 .
 \end{cases}                                                   \tag{1}
$$
The script checks a finite list of **interval inequalities** for the proof, not ranks on sampled formats. Each interval in the argument below covers the entire indicated half-line of widths. No lower bound on the support rank or assumption on the budget slack is made.

Inputs: MIXED_GROWTH in this package; and in Friedland/Workstreams/RECT-H3 at 770ee67351d44ac9d36489d8f7579c205863e9e1, the 2026-12-16 directories five-rows-and-third-width/{TORUS,TORUS_HIGH}.md, linear-outer-width/LINEAR_OUTER.md §§1–3, fixed-axis-and-finite-exception-reduction/{LINEAR_NODAL,ASYMMETRIC_NODAL,OLD_CODE_GROWTH}.md, exact-contact-flags-and-additive-band/EXACT_CONTACT_FLAG.md §3, half-billion-and-middle-strips/FOLDED_CROSSES.md, and the first-axis, second-width and quadratic-width closures in small-axis-and-width-free-reductions, full-second-width-and-small-axis-closure and five-rows-and-third-width, respectively. We use 2026-12-15/linear-50-and-global-negative-packets/WIDE_FREE.md at its own gate, together with the canonical equality and nonnegative-budget theorems. All conormal and growth tests are in characteristic zero.

## 1. The part that does not require a nodal test

Suppose there is a generic defect. We may assume $a<1000,\ E>2b$ by the cited closures. For $Q\ge60$ the canonical index $s\ge\lfloor Q\rfloor$ satisfies $sL<E<(s+1)(L-s)$ after equality and nonnegative budgets. Hence WIDE_FREE gives
$$
                 L>(s-22)s(s-1)>(Q-23)(Q-2)^2.                  \tag{2}
$$

First let $a\ge40,\ Q\le a/4$. For $40\le a<100$ we already have $b\ge a^2$, so apply FOLDED_CROSSES. For $a\ge100$, $b\ge100a$, we apply the finite criterion in §§2–4 of that paper. Put $Y=E/b,\ h=\lceil Y\rceil,\ U=L/D,\ W_0=a+k-3$ where $k$ will be chosen below. As $L/b\le1.01$,
$$
 1.98<Q,\quad Q\le Y\le1.01Q,\quad
 U=\frac{Y+\theta/b}{a-2Y-2\theta/b}<.512,\qquad c>2.95b,
 \quad E+\theta=\frac{abL}{L+c},\quad0\le\theta<1.
$$
Here $(Y+\theta/b)/a\le.252501$. The required slot count follows if
$$
 (a-k)\left(1-\frac{k(h+1)+h}{b}\right)\ge h(k-1-Y)
$$
and $b\ge k(h+1),\ h+1\le k\le a$. We must also have $b>2k-2,\ c>W_0,\ k>\max(C_s,C_b)$ in their notation.

For $Q\le7$ take $k=9$. We have $h\le8,\ U<.083$, so the slot comparison follows from $91(1-89/10000)>48$. By convexity at $Q=1.98,7$,
$C_0=Q+(1+U)Q/(Q-1)<8.264$; the additional $C_1$ only enters for $2<Q<2+U$, where $C_1<4.4$. Also $W_0\le1.06a$ and
$$
 C_b<1.001\left(8.264+\frac{6(1.06)}{295-1.06}\right)<9 .
$$

For $Q\ge7$ take $k=h+2$, so $h\le.2625a,\ k\le.2825a$. The overhead $(h^2+4h+2)/b$ is less than $.18$: for $Q<60$, use $h\le61,\ h/a\le.2625,\ b\ge100a$; for $Q\ge60$, (2) gives $b>(Q-23)(Q-2)^2-1000>30Q^2$ and $h\le1.01Q+1$. Thus the slots fit since $.82(a-k)>2h>h(k-1-Y)$. We have
$$
 C_s=C_0\le Q+1.764,\qquad W_0\le1.253a,\qquad
 \frac{(Q-1)W_0}{c-W_0}\le .427\,Qa/b .
$$
Indeed $1.512\cdot7/6=1.764$. In $C_b$ the extra cost from the prefactor $(b-k+1)/(b-2k+2)$ is at most $.42\,Qa/b$: use $k-1\le1.01Q+2\le1.296Q\le.324a$, $b-2k+2\ge.9935b$, and $Q+1.764+.427Qa/b\le1.257Q$. Hence $C_b\le Q+1.764+.847Qa/b<h+2$ by $h-Q\ge Q(a-2)/b$. The remaining size tests are immediate. This finishes every such low ratio.

If $a\ge240$ and $Q>a/4$, (2) implies $b>a^2$ by substitution at $a=240$ and monotonicity of $(a/4-23)(a/4-2)^2/a^2$. Invoke TORUS_HIGH. We are left with
$$
 7\le a\le39,\quad Y>2,\qquad\text{or}\qquad
 40\le a\le239,\quad Q>a/4.                                   \tag{3}
$$

## 2. Intervals and the genuine contact bound

Use $Y\in(l,h]$ with successive half-integer endpoints starting at $l=2$ in the first range of (3), and successive integer endpoints starting at $l=\lfloor a/4\rfloor$ in the second. Here $h$ no longer denotes a ceiling. Since $D\ge b/3$, writing $A=1+(a-2)/b_0$, we have
$$
 Y\le\frac{a A}{2 A+1/3}<a/2,
 \qquad \beta_-\le\beta=c/b-1\le\beta_+ ,
$$
$$
 \beta_-=\max(1/3,a/(h+1/b_0)-2),\qquad
 \beta_+=aA/l-2 ,
$$
and in the second range we may replace $\beta_+$ by $\min(\beta_+,2)$ since $Q>a/4$ implies $c<3b-a+2$. The assertions follow from $c/b=(L/b)(a/(Y+\theta/b)-1)$. The replay discards only intervals with impossible lower endpoint or disjoint bounds on $\beta$.

Write $m,H,w$ for the actual contacts of TORUS §1.1; in particular $m>0,\ w\le L$, and $m\le L-z$ for the generic first-mark slice rank $z$. We will prove an integer bound $m\le W$ on each interval. The replay checks $1\le W\le b_0+1-\lceil h b_0/(b_0-1)\rceil$, so $m\le b+1-\lceil E/(b-1)\rceil$ for every $b\ge b_0$. By EXACT_CONTACT_FLAG,
$$
 H\le(Q+L/D)m\le Zm,\qquad Z=h+3A .                            \tag{4}
$$
This uses either type of support, with $c-w>1$. The parameter $Z$ in (4) is a scalar, not an annihilator.

### 2.1. A single asymmetric group, $7\le a\le39$

We apply exactly the finite construction of LINEAR_OUTER §§1–3, not its numerical width assumption. Put
$$
 s=\lfloor r/b\rfloor=a-\lceil h\rceil,\quad t=a-1-s=\lfloor l\rfloor\ge2,
 \quad F=r/b-s,\quad N_1=a+s-1,\quad
 C_0=(a-2)(a-l)+N_1,\quad C=C_0/b_0 .
$$
Thus $1-F=Y-t>l-t$. Let $k$ be the normal polynomial rank and put $\lambda=(b-k)/b,\ K=k/b,\ y=(s-1)\lambda$. For $s+1$ nodes, let $\ell$ be the common product corank divided by $k$, $\tau$ the proportion of left degrees $d_i\ge a-1$, and $d_0$ the mean of $\min(d_i-s,t)$. The finite inequalities including the maximal-minor sample loss in LINEAR_OUTER are
$$
 \ell+\tau\le1,\quad d_0\ge t\tau,\quad d_0\ge1-(1-F)/K,\quad
 k-z\le N_1 k/r,\qquad
 \Psi=y(1-\ell-\tau)+\beta(\ell+d_0-F)+K\ell^2<C_0/b .
$$
An additional codimension cost $P$ contributes $P/(kb)$ to the left side.

If $y\le\beta$, then
$$
 \Psi\ge\lambda\min(s-1-\beta,(s-1)(1-1/t)).
$$
Indeed $\Psi\ge y(1-d_0/t)+\beta(d_0-F)$. For $0\le d_0\le1$ use $d_0-F\ge-\lambda(1-d_0)$ and compare the endpoints; for $d_0\ge1$ use $F\le1$ and $\beta\ge y$. The denominator below is checked positive, giving
$$
 W=a-3+\left\lceil\frac{C_0}{\min(s-1-\beta_+,(s-1)(1-1/t))}\right\rceil
                  +\left\lfloor\frac{N_1}{a-h}\right\rfloor .    \tag{5}
$$

For exclusion of $y>\beta$, use the exact rearrangement
$$
 \Psi=(y-\beta)(1-\ell-\tau)+\beta(1-F+d_0-\tau)+K\ell^2 .
$$
Write $X=C/\beta_-<1/2$. Thus $1-F<X$, excluding this case already if $l-t\ge X$. Further $K<X$: if $d_0\le1$, $1-F+d_0-\tau\ge K(1-d_0)+(1-1/t)d_0$, and if $d_0\ge1$ this expression is at least $1-1/t$. Define
$$
 G=(s-1)(1-X)-\beta_+,\quad
 \delta=C/G+X/(t-1),\quad \chi=1-2(s+1)\delta,\quad f=C/(a-h).
$$
The tests on these remaining intervals are
$$
 G>0,\quad X+a^2/b_0<1/2,\quad 0<\delta<1,\quad \chi>f,\quad
 \lfloor f C_0/(1-\delta)^2\rfloor+1\le s ,
$$
$$
                   (1-(1+f)X)(\chi-f)-f/b_0>C .               \tag{6}
$$
We give the details connecting the tests to LINEAR_OUTER §3. We have $1-\ell<\delta$ by bounding $1-\ell-\tau$ and $\tau$ separately, and $k<C_0/(1-\delta)^2$ by $K\ell^2<C_0/b$. In the saturated factors $M(T)=U(T)V(T)$, the constant row combinations of $V$ killing all nodes have dimension at least $k(1-(s+1)\delta)$. Dividing by the node polynomial gives independent rows in the degree-$(t-1)$ sample interpolation space. Its dimension is $tc-r$ and $(tc-r)/c\le1-F+a^2/b<1/2$, as $r/b+r/c\ge a(b+c)/(L+c)$. The two-point disjoint-image result of ASYMMETRIC_NODAL §3 therefore shows that the combinations evaluated at each fresh parameter modulo the row space of $V$ at each sample have dimension at least $\chi k$.

Now take $q'=\lfloor fk\rfloor+1\le s$ fresh parameters. Failure of minimum rank $q'$ for a nonzero combination of the restricted first-arm matrices at any sample costs at least
$$
 (b-k-q'+1)(\chi k-q'+1)-(q'-1)
 \ \ge\ bk[(1-(1+f)X)(\chi-f)-f/b_0] .
$$
Indeed with $V$ and the value of $U$ at that sample fixed, the degree-$s$ increments of $U$ with rows in the node-killing combination space preserve node products and can vary independently at the $q'$ parameters. A fixed active combination therefore gives the determinantal cost on the indicated restricted row space. The projective combination subtracts at most $q'-1$. As in LINEAR_OUTER §3 this is in the ambient factor chart before sample constraints, preserves the gauge subtraction, and the sample bound still holds. By (6) the loss contradicts $\Psi<C_0/b\le C$. Otherwise the true first-arm equations cost $q'$ per sample by the bilinear incidence of that section, also impossible since $q'r/(kb)>f(a-h)=C$. This proves (5) in all cases.

### 2.2. Five simultaneous groups, $40\le a\le239$

Set
$$
 V=\lfloor\max(a/4,l/A)\rfloor+1,\quad g=V-5,\quad N_1=a+g-1,\quad
 C_0=(a-2)(a-l)+N_1 .
$$
Here $V$ is a number of nodes, $10\le V\le\lfloor r/c\rfloor+1$, since $r/c\ge Q$. Divide them as evenly as possible among five groups, writing $s_i+1$ for the respective sizes, so $s_i\ge1,\ \sum_i s_i=g$. Use the degree-$N_1$ polynomial space with equal values within each group, of dimension $a$. The proof of TORUS_HIGH §1 applies without changing the count: all factor degrees or allowances are at least $\lfloor r/c\rfloor$, so evaluations at these $V$ nodes are independent in the factor space before the sample constraints. For normal rank $k$, $u=b-k$ and mean left degree $\bar d$, (2) there gives
$$
 (g-1)u+\sum_{i=1}^{5}\min(0,\beta b-(s_i-1)u)
                  < C_0+\beta b(r/b-\bar d) .                \tag{7}
$$
Indeed each group contribution is its corank proportion times the quantity in the minimum plus a nonnegative correction. We also have $k-z\le N_1k/r$.

A useful sharpening is $r/b-\bar d\le u/b$. Put $s=\lfloor r/b\rfloor,\ F=r/b-s$. All degrees are at least $s$ and at most $(1-F)b$ columns can have degree $s$ by sample interpolation. Thus $r/b-\bar d\le\min(F,(1-F)u/k)\le u/b$.

The replay checks $g-1>\beta_+$ and
$$
 u_0=\left\lceil C_0/(g-1-\beta_+)\right\rceil\in[1,b_0],
 \qquad (\lceil V/5\rceil-2)u_0\le\beta_- b_0,\quad
 (4-\beta_+)b_0\ge C_0 .
$$
Subtract $\beta u$ from the left of (7). This gives a concave function of $u$ which must be $<C_0$. At $u_0$ every minimum is zero and the value is at least $C_0$. At $u=b$ it is at least $(g-1-\beta-\sum_i(s_i-1))b=(4-\beta)b\ge C_0$. Thus $u<u_0$, so one may take
$$
                   W=a-3+u_0+\lfloor N_1/(a-h)\rfloor .         \tag{8}
$$

## 3. Excluding the remaining contact ranks

Below $\pi_0=1-n(n-1)/(2b_0)$ is a lower bound on the probability of distinct columns by a union bound. Put $q_0=\lfloor l\rfloor,\ H_0=ZW$ with $Z$ as in (4). The column dimensions before moving cuts are between $q_0$ and $\lceil h\rceil$ inclusive. The latter bound, valid even at an integral endpoint $Y=h$, replaces $q+1$ in MIXED_GROWTH (M): only the actual bound $q_j$ on each cut dimension cost was used. Likewise the ordered-pivot variant may use just $q_0$ forms at each position.

For (5) use the long selection of MIXED_GROWTH §4 with
$$
  \rho=\lfloor b_0/2-H_0\rfloor>0,\qquad N_0=(a-h)b_0-b_0/2 .
$$
Then $H+\rho\le\lfloor b/2\rfloor$ and $N=r-H-\rho\ge (a-h)b-b_0/2\ge\max(b,2\rho)$; the last comparison holds at $b_0$ by replay and then by $a-h>1$. With $B$ the ordered-pivot sum at $q_0$, the replay finds $n\in[1,32]$ and $\epsilon\in\{1/5,2/5,1/10\}$ for which, putting $T=\min(B,(1-\epsilon)N_0)$,
$$
 \pi_0>0,\qquad
 d=(\pi_0 T/\rho)^{1/n},\qquad
 d\left(1-\frac{na}{N_0-T}\right)>
                 A(1+H_0/\rho)+H_0/b_0 .                      \tag{9}
$$
This contradicts (A), since for $d'<d$ the strict size condition holds and $N-(d')^n\rho/\pi\ge N_0-T$. Let $d'\uparrow d$.

For (8) choose $\rho=\lceil(a-Z)m\rceil$, so $H+\rho\le am$ by integrality. The replay verifies $Z<a,\ W\le b_0-a$ and
$$
 \rho\le\rho_0=\lceil(a-Z)W\rceil,\qquad
 N=r-a\ge N_0=(a-h)b_0-a\ge2\rho_0 .
$$
Therefore the genuine short selection of TORUS §1.1 applies, with $P_*=(H+\rho)w$ and $P_*/(b\rho)\le Aa/(a-Z)$.

Take **four** product-form blocks, unrelated to the five nodal groups. For $i=0,1,2,3$ set
$$
  t_i=\min(q_0,\lfloor(a+3-i)/4\rfloor),\qquad
  n_i=\lfloor(n+3-i)/4\rfloor .
$$
Their dimensions sum to at most $a$ and their multiplicities sum to $n$. Put
$$
 z_0=1-\frac{H_0}{b_0}\sum_i\frac{n_i}{t_i},\quad
 T=z_0\min\left(\prod_i\binom{t_i+n_i-1}{n_i},N_0\right),\quad
 A_0=n(a+\lceil h\rceil H_0/b_0).
$$
For each interval the replay finds $4\le n\le8$ with
$$
 z_0>0,\qquad
 d=\left(\frac{9\pi_0 T}{10\rho_0}\right)^{1/n},\qquad
 d\left(1-\frac{10 A_0}{T}\right)>\frac{Aa}{a-Z}.              \tag{10}
$$
Here $\gamma\min(B_*,N)-d^n\rho\ge\pi T/10>0$, $A_*\le A_0$ in the notation of MIXED_GROWTH with the actual column upper bound. Thus (10) contradicts (M).

Both comparisons are tested by positive rational powers after rearranging, with no approximate roots. The accompanying replay verifies (5)–(10) and their gates on 537 half-unit and 5,172 unit intervals. All branches of (3) are thereby excluded. This proves (1); a nonzero full minor of the literal tangent map has integer coefficients and degree at most $2abc$, so repeated univariate interpolation supplies the required integer-grid witness on $\{0,\dots,2abc\}$.

**O.** No claim about smaller widths or the strip $0<D<b/3$ follows from this proof alone.
```

### paper/original/small-axis-and-width-free-reductions/FIRST_1000.md

```markdown
# Whole-plane Hessian incidence and the 1,000 first-axis bound

**M.** In the strict rectangular H3 range, every $a\ge1000$ has actual full critical tangent rank and the required bounded integer witness. No further width, third-axis, ratio, parity, support or slack gate is imposed. This does not assert the unrestricted theorem below that threshold.

All input paths lie under Friedland/Workstreams/RECT-H3 at c4d230998d81df0fa3472ba8ca5e3970793d72d1. Write **F10** for 2026-12-16/inclusive-boundary-and-narrower-box/EFFECTIVE_FIRST_10000.md. We use its notation and finite constructions (including the references in its introduction), not its numerical threshold. Additional references under 2026-12-15 are all-c-coverage-and-mixed-hessian/MIXED_HESSIAN.md, linear-50-and-global-negative-packets/LINEAR_50.md, bounded-gale-closure-and-extended-negative-routing/FRACTIONAL_PURE_ARM.md, non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md and normal-eight-nine-and-coupled-cauchy-modules/AXIS_SUM.md.

## 1. Setup and genuine tests

Suppose a generic defect. Use
$$
  A=a-1,\quad B=b-1,\quad L=A+B,\quad N=ab,\quad r=R,\quad
  X=b/a,\quad D=c-L,\quad Q=E/L,\quad d=E-L .
$$
The archived short, diagonal and small-deficit theorems imply $D\ge1$, $d\ge10$; AXIS_SUM gives $d>\sqrt b$. We have $1<Q<a/2$, $r>N/2$. By LINEAR_50 and the exact floor, and by the equality, nonnegative-budget and WIDE_FREE results as in F10 §1,
$$
 Q+1/L> a/(52X),\qquad
 L>(Q-23)(Q-2)^2\quad\text{if }Q\ge60 .                       \tag{1}
$$
In particular for $Q>.06a$,
$$
 X>\frac{(Q-23)(Q-2)^2}{a}-1>123 .
$$
For $Q>.15a,.30a,.47a$ respectively, the same bound gives $X>2780,24590,97900$. To check each substitute the respective lower bound for $Q$ and $a=1000$; the expression increases with $a$ at each such ratio. Thus $X\le6$ implies $3.1<Q\le.06a$.

Write $S=\sum_i J_i,\ H=\dim S,\ m=\dim J_i>0,\ Z=S^\perp,\ p_Z=E-H,\ g=\dim(Z\cap K_i)=p_Z-w$, with $m+w+j=L,\ w>0,\ j\ge0$. Let $M=\dim(S\cap U_i)$ for the pure second arm $U_i$, $z=B-M$. In either support case, $M\ge m-A$, $z\le w$ and F10 (4) gives
$$
 H\le(1+\eta)Qm,\qquad p_Z\ge(1-\eta)Qw,\qquad
 \eta=\frac{\xi}{1-2\xi},\quad \xi=(E+1)/N                       \tag{2}
$$
when $\xi<1/2$. Whenever $m\le B-\lceil E/B\rceil+2$, the exact flag also gives
$$
 H\le(1+L/(QD))Qm,\qquad p_Z\ge(1-m/(QD))Qw .                  \tag{3}
$$
Here $c-w\ge D+1>1$ ensures the full-support refinement. All incidence tests are on generic actual contacts; only the specified auxiliary tests use specialized models.

We recall an important consequence of the genuine plane selection in F10 §§3,5. If an integer $e_0$ satisfies
$$
 H+e_0\le a(m+j),\quad
 \lceil(H+e_0)/a\rceil\le b-a,\quad e_0g>Hw,                    \tag{4}
$$
then on $r-a$ generic old pairs there are full-spark scalar coefficient vectors $\alpha_i\in\mathbb C^{e_0}$ and a nonzero map $F:\mathbb C^{e_0}\to Z$ with each $F(\alpha_i)$ separately singular at its own pair. Indeed retain a projected basis of the selected directions and $e_0$ extra. Take the entire space of scalar relations, with the selected lifts independent modulo selected radials. Its outside coefficient functionals are full spark by permutation symmetry as in GOLDEN_RATIO §1. Before applying the moving-radial correction the map $F$ is restricted at the retained directions by at most $(H+e_0)w<e_0p_Z$ conditions. The correction gives the stated old singularities. Such an $F$ also kills every radial pair in every component, so **it annihilates the full differential in DUAL_SUBMERSION at the old pairs and coefficients**. We will use this for $X>6$ when useful; for $X$ near $1$ the next variation is needed.

**Selected-count variation.** Replace the selected count $a$ by $t\le a$ in the first two conditions of (4), replacing $b-a$ by $b-t$. The same conclusion holds on $r-t$ old pairs. Indeed the $t$ selected first and second lists are independent. At each selected label the generic chosen second projection, of dimension at most $b-t$, is disjoint modulo the own mark from the other $t-1$ selected second marks. As in F10, first use permutation symmetry fixing this label for the rank of other marks modulo the entire second projected space; then take a general subspace of the indicated size. Projection of a relation modulo the selected second span now forces every projective second velocity to vanish, after which independence of the second list forces every first velocity to vanish. This proves precisely the required independence. Outside permutations remain available throughout. No arbitrary independence of the contact planes is being used.

## 2. Whole-plane Hessian test

Let $n_i$ for $i=1,2$ denote the two projective projection ranks of the $m$-plane $J$ at one mark (not label indices in this paragraph). Put
$$
          \ell=n_1+n_2-m,\qquad T=n_1n_2-\binom{\ell}{2}.
$$
Then, whenever the DUAL_SUBMERSION condition (3) there holds at sizes $A,B$ on $r-1$ old pairs with $1\le e\le r-1$ and $e\le T-H+m+j$, one necessarily has
$$
                             e g\le m(L-m).                   \tag{5}
$$
In contrast to a rectangle of velocities, this test retains all the mixed symmetric products of one plane.

Indeed split $J$ as its two pure kernels and a complement of dimension $\ell$ mapping injectively to both factors modulo the pure projections. In those bases the products $v_1\otimes u_2+u_1\otimes v_2$ fill all three rectangles involving a pure projection and the symmetric square of the complementary block. Their exact dimension is $T$. By MIXED_HESSIAN Step 1 every element of $Z\cap K_i$ annihilates this product space also at full support. In the pair quotient $A\times B$, let $l$ be the dimension of the intersection of the product space with the span of the $r-1$ other generic radials. Since $AB-(r-1)=d$,
$$
                d-T+l\ge g=d-H+m+j,\qquad l\ge T-H+m+j .
$$
A general $e$-plane of the corresponding old coefficients has every $e$ columns independent by permutation symmetry as in MIXED_HESSIAN Step 3. Impose its sums modulo the product space. Submersion in the old variables and coefficients gives $e(AB-T)$ independent constraints, with the $m$-plane held fixed. Formally one may stratify its Grassmannian by projection ranks and work on charts for the product space of constant dimension $T$; the submersion does not require a derivative in that Grassmannian. The plane costs at most $m(L-m)$ and the coefficient plane $e(r-1-e)$. The incidence dominates the old pairs with fiber dimension at least $e(l-e)$ by varying the last plane alone. Therefore $e(d-T+l)\le m(L-m)$, proving (5).

If both $n_i\ge\lambda m$ with $0\le\lambda\le1/2$, then
$$
                            T\ge\lambda(1-\lambda)m^2 .        \tag{6}
$$
For fixed $n_1$, decreasing $n_2$ by one while $n_1+n_2>m$ decreases $T$ by $n_1-\ell+1>0$, and likewise after exchange. Reduce to sum $m$ and use the product minimum at the endpoints (or use the continuous lower bound $n_1n_2-\ell^2/2$, nondecreasing in both coordinates on this region).

## 3. All $X\le6$

Here $3.1<Q\le.06a$. In this section the auxiliary submersion holds both at $A,B$ on $r-1$ marks and at $a,b$ on $r-t$ marks, $t\le a$, up to $e\le.60a$. Indeed the old count $R_0$ satisfies $R_0\ge .879N$ and the minimum-rank number $K_0$ of DUAL_SUBMERSION exceeds $.65a$ since $.65(1+.35/X)\le.8775$. Thus
$$
 2K_0(R_0-e+1)>1.30a(R_0-.0006N)>.60a(N+R_0).
$$
For $Q<16$ even $.70a$ is allowed: $R_0>.966N$, $K_0>.8a$. Also, directly from $(c-w)H\le cQm$, $w\le L-m$ and $L/D<\eta$,
$$
 g\ge (Q-1)(L-m)\left(1-\frac{Q}{Q-1}\eta\right).             \tag{7}
$$
By FRACTIONAL_PURE_ARM in both orientations, as in LINEAR_50 (1), whenever $H\le C Qm$,
$$
        n_1/m\ge1-\frac{C}{1-2/a}\frac B L,\qquad
        n_2/m\ge1-\frac{C}{1-2/a}\frac A L .                   \tag{8}
$$

First take $Q\ge16$. Here $\eta<.159$ and for $X>2$ even $\eta<.111$. Thus $g>.83(Q-1)(L-m)$ by (7). Take $e=\lfloor .58a\rfloor$. Since $.579\cdot.83\cdot15>7$ and $m<L\le7a$, (5) is impossible, so $T-H+m+j<e$.

* If $X\le2$, then $B/L\le .667$. By (8) with $C=1.159$, both projections exceed $.22m$, so $T>.17m^2$. Hence $m<.42a$: otherwise $T-H+m\ge (.17m-1.159Q+1)m>.58a$.
* If $2<X\le6$, $B/L<.858$. Using $C=1.111$ with the more precise $B/L\le(6a-1)/(7a-2)<.85725$, both projections exceed $.045m$. Hence $T>.042m^2$ and $m<1.6a$, since $.042(1.6)>1.111(.06)$.

Both cases now have $m\le B-\lceil E/B\rceil+2$ (use $E/B<.121a$), so (3) replaces $C$ by $1.003$: indeed
$$
 L/(QD)<\eta/Q=\frac{L/N+1/(QN)}{1-2\xi}<.003 .
$$
Applying (8) **again** gives both projections greater than $.137m$, so $T>.117m^2$. Hence $m<.52a$ since $(.117\cdot.52a-1.003\cdot.06a+1)(.52a)>.58a$. Now $m/D\le(.52a/L).159<.042$. Set $e_0=\lceil1.13m\rceil$. By (3) we have
$e_0g>Hw$ since $1.13(1-.042-1/16)>1.003$. Moreover $e_0<.60a$.

For $3.1<Q<16$ we have $\eta<.035$, $g>.94(Q-1)(L-m)$ and $n_1>.11m$, $n_2>.48m$ by (7)–(8). If $m\ge .42a$, use the mixed-rectangle test (M) with the gates of LINEAR_50:
$$
       x=\lceil .10m\rceil,\qquad y=\lceil 11Q\rceil,
       \qquad e=\lfloor .48a\rfloor .
$$
Then $x\le n_1$, $y\le n_2$, $x+y\le .10m+178\le m$, and $xy-H+m+j\ge(1+.065Q)m>.48a$. But (M) would give $.479\cdot .94\cdot 2.1a<x+y\le.70a+178$, impossible. Thus $m<.42a$. Take $e_0=\lceil1.65m\rceil<.70a$. Then $e_0g>Hw$ by (2) since $1.65(.965-1/3.1)>1.035$.

To apply the selected-count variation in both cases set $t=\lceil (H+e_0)/m\rceil$. We have $H/m\le1.159(.06a)$, $e_0/m\le2.65$, hence $t\le .074a$ for $a\ge1000$. Each local size is at most $m<.52a<b-t$. The asserted full-spark old tuple contradicts the proved auxiliary submersion. This completes $X\le6$.

## 4. Contact bounds at $X>6$

If $1<Q<1.5$, then $X>12.8$ by (1), $E<c$, $\alpha=1-L/c>.998$ and $d/a>.113$ since $d>\sqrt b$ and $X>a/(52\cdot1.501)$. Use F10 (5) and its actual Kronecker batches ($b<E<2b$). With $y=Q-1$ their number of tests $k$ satisfies
$$
 ky\ge ((a-6)/4)(B/L)d/(A+d)>23.3,\quad
 ky(M/m)\alpha\le(1+y/\alpha)(1+y\alpha)<2.26 .
$$
Consequently $m<1.11a$.

If $1.5\le Q<15$, use the following rows. Here $\eta_*$ bounds $\eta$ in (2), and $k$ is the number of genuine generic tests in GRAPH_QUOTIENTS.
$$
\begin{array}{c|c|c|c|c}
 Q& X>&\eta_*& k & m/a<\\ \hline
 [1.5,2)&9.6&.0023&330&1.02\\
 [2,4)&6&.005&199&1.031\\
 [4,15)&6&.019&54&1.45
\end{array}                                                    \tag{9}
$$
Indeed $(k+1)\lceil E/b\rceil\le a$ by bounding the ceiling by $3,5,18$ respectively. The bounds on $m$ follow from $M\ge m-A$ and
$$
     M/m\le (1+\eta_*)Q/[k(1-1/((1-\eta_*)Q))],
$$
using convexity to check both endpoints. For $X>9.6$ use (1).

For the next intervals use the variable paired-block construction in F10 §2.2 with **one fewer base block reserved at the end**. Specifically $q=\lfloor E/B\rfloor=2n+h$ with $h\in\{1,2\}$, so the last block is of size in $[B,3B)$. Its sixteen arbitrary tests cost at most $51$ rows by GRAPH_QUOTIENTS (if the block has dimension $B$, use the same rank-$B$ image and independent test radials). Its codimension is at most $2z$ when $M>B/2$, exactly as in F10 by $16M(p_*-z)\le3B p_*$. Each pair realizes $k$ generic tests on $k$ rows as there; thus the row cost is $\le kQL/(2B)+51$. Use the following constants:
$$
 \begin{array}{c|r|r|r|r|r}
 Q& x=B/a\ge x_0& k & C & \beta & u_0\\ \hline
 [15,30)        &5.999&50&1.038&.80&.35\\
 [30,.06a]      &5.999&25&1.082&.90&.35\\
 (.06a,.15a]    &123&12&1.22&.95&1\\
 (.15a,.30a]    &2780&6&1.006&.98&2.3
 \end{array}                                                    \tag{10}
$$
In the last two lines, (1) actually gives $X>123.46,2780.80$ respectively. Each row cost is $\le a$, using $L/B\le1+1/x_0$. Here $H\le C Qm$ and $p_Z\ge (2-C)Qw$. For the first three rows this follows from (2). In the fourth $D/L>1.32$ by the exact floor. In addition to (3), if $m>B-\lceil E/B\rceil+2$ use the general flag of EXACT_CONTACT_FLAG and ADDITIVE_BAND:
$$
 H\le Qm(1+L/(QD)+Ln_1/(mD)),\qquad
 p_Z\ge Qw(1-(n_1+m/Q)/D).
$$
Here $m>b-a$, $n_1\le a$, $X>2780$, $Q>150$, giving the asserted constants.

The case $M>B/2$ contradicts (7) of F10, since
$(1+4/k)(1+1/x_0)/2+2/Q<2-C$ in each row. Assume $M\le B/2$. Then $2n>QL/B-3\ge Q(\beta+.999/x)$. Put $u=M/a$. If $u\ge u_0$, (6) of F10 gives
$$
 (\beta+.999/x)\left(u+\frac{(k-4)u(x-u)}{2((k-4)u+2x)}\right)
               \le C(1+u).                                     \tag{11}
$$
In each row this fails throughout $u_0\le u\le x/2$. Here are details so the check needs no dimension search. The left minus right is concave in $u$. At $u=x/2$ it is
$(\beta x+.999)(1.5-2/k)/2-C(1+x/2)$,
an increasing affine function positive at $x_0$. At $u=u_0$ the left is
$$
       (u_0/2)(\beta+.999/x)\frac{kx+(k-4)u_0}{2x+(k-4)u_0}.
$$
Its derivative has the sign of
$[\beta(k-2)v-1.998k]x^2-3.996vx-.999v^2$ with $v=(k-4)u_0$. In each row this quadratic has positive leading coefficient and is positive at $x_0$, hence remains positive. At $x_0$ the left of (11) exceeds the right by more than $.05$ in every row, by substitution. Thus
$$
                         m<(1+u_0)a .                          \tag{12}
$$

## 5. Optimized old incidence, $X>6$ and $Q\le.15a$

We use the old-coefficient proof of F10 §3 with its retained overlap term. The following bounds suffice. Here $T_0$ bounds $e/a$ for the actual old span, $\epsilon_*$ bounds $(N-R_0+a)/N$ with $R_0$ old labels, and $M_*$ is a lower bound for $a^{-2}\sum_{i=1}^a\min(i-1,k')$ at their common coefficient rank $k'$.
$$
 \begin{array}{c|c|c|c|c|c|c}
 Q &e_0& T_0&\epsilon_*&X>& k'/a>&M_*\\ \hline
 (1,1.5)&\text{lines}&3.7&.0021&12.8&.97&.499\\
 [1.5,2)&\lceil3.04m\rceil&3.102&.0027&9.6&.97&.499\\
 [2,4)&\lceil2.13m\rceil&2.198&.0051&6&.97&.499\\
 [4,15)&\lceil1.4m\rceil&2.031&.018&6&.97&.499\\
 [15,.06a]&\lceil1.09m\rceil&1.473&.0704&6&.91&.495\\
 (.06a,.15a]&\lceil1.04m\rceil&2.081&.1513&123&.84&.486
 \end{array}                                                    \tag{13}
$$
Here is a justification of all input choices. In the first row use the long selection of F10 §3 with $u=H-m<dm/(\alpha L)$. If $u=0$, COMMON_TANGENT applies since $r>5L+11$. Otherwise $g=d-u+j>.918d$, so
$t_*=\lfloor(u+1)p/g\rfloor+1\le 2(1.5)m/(.998\cdot.918)+1<3.7a$. Thus $2t_*<b$, $r-t_*\ge b$, $r>3t_*$ and $R_0=r-t_*$. The identical moving-radial argument, using STATIONARY_FOURIER as in F10, gives $e\le t_*$.

In all other rows use (4), $R_0=r-a$. For the three rows from (9) use $g\ge((1-\eta_*)Q-1)w$ to check $e_0g>Hw$. In the last two rows (12) gives $m<1.35a,2a$ respectively, so (3) holds. In the penultimate row $D/L>12$ gives $H\le1.006Qm$, $p_Z\ge.998Qw$; in the last $D/L>4.5$ gives $H\le1.004Qm$, $p_Z\ge.999Qw$. Again $e_0g>Hw$. Throughout, $H+e_0\le a(m+j)$ and $\lceil(H+e_0)/a\rceil\le .31a+5<b-a$ by the displayed estimates. Hence the irreducible old-label construction gives $e\le e_0$ and (13) follows from the bounds on $m$. For the rank column use $(1-h)(1-h/X)>\epsilon_*$ for the indicated $h$; the triangular-tail estimate gives a lower bound $(1-(1-h)^2)/2-1/(2a)$ on the normalized sum, rounded down to $M_*$.

Finally (9) of F10 implies
$$
        (M_*-\epsilon_*(T_0+1))X\le (1+T_0)^2/4 ,
$$
whereas in every row the coefficient is positive and the reverse strict inequality already holds at the tabulated lower endpoint of $X$. The tightest of those six arithmetic margins is $123(.486-.1513\cdot3.081)-3.081^2/4>.067$. This completes $Q\le.15a$.


## 6. High ratios: nodal and outer-code estimates

Here $Q>.15a$. For $Q\le.30a$, §4 gives $m<3.3a$ and $H\le1.006Qm$. For $Q>.30a$ use the saturated two-node incidence proved in F10 §4. In its notation $J\ge Q/2-1$, $N_1<1.5a$, $u=b-k$, $k-z_1<3$, $m<a+u+3$. The full coefficient, gauge and sample calculation there gives both
$$
 (J-1)u<a^2+3a+(c-b),\qquad
 (J-1-(c-b)/k)u<a^2+3a .
$$
Here $X>24590$, $Q>300$ and $c/b<a/Q-1<2.334$. Also $a^2/b<.041$ by $X>(.30a-23)(.30a-2)^2/a-1$ and $a\ge1000$ (the latter lower bound divided by $a$ increases). Thus $u/b<(.041+.001+1.334)/148<.01$. The second coefficient now exceeds $.488Q$ and $m<8a$. If $c<1.1b$, then $Q>.47a$ by (1)'s width and the exact floor, giving $m<6a$.

First suppose $D\ge3L/a$. As in F10 §5, take all scalar relations with the indicated nullity $\rho$ to get an outside full-spark code. The table records $H\le C Qm$, lower bounds for $X$ and $N_0/N=(r-a)/N$, and the chosen comparison rank fraction $\lambda$:
$$
 \begin{array}{c|c|c|c|c|c}
    & C&\rho&X>&N_0/N>&\lambda\\ \hline
 .15a<Q\le.30a&1.006&8m&2780&.699&.135\\
 Q>.30a,\ c\ge1.1b&1.035&8m&24590&.49&.135\\
 c<1.1b&1.71&12m&97900&.49&.15
 \end{array}                                                    \tag{14}
$$
In all rows $m<8a$ so (3) applies. For the second row use $D>.099b$, for the last use $H\le(Q+a/3)m$. We have $H+\rho\le a(m+j)$ and $\lceil(H+\rho)/a\rceil\le 8a+1<b-a$. Thus the normalized tested rank, by GOLDEN_RATIO §1, is at most
$$
                  Cm/\rho+1/Q+Cm/L <\lambda ,
$$
using respectively $m/a<3.3,8,6$.

But for each column of OUTER_CODE the dimension $q'$ is at least $150$ and at least $.149a$. Suppose the column product rank is $<\lambda q'\rho$. In the isotropic limit, counting components with first projection dimension $\ge3q'/4$ exactly as in F10 §5, the number of discarded labels (including owners and the chosen product basis) is at most
$$
            a+\lambda q'\rho+\lambda\rho^2/(1/4-1/150).
$$
With $q'\le a$ and $\rho/a\le26.4,64,72$ this is below $.21N_0$ in the first two rows and $.09N_0$ in the third by direct substitution. The remaining code span has fractional dimension at least $.79,.79,.91$ respectively. The degree-three germ argument is allowed since $h\ge3q'/4>.11a$ implies $\binom{h+3}3\ge72a$. It gives fractional product rank at least $.79(3/16)>.135$ in the first two rows and $.91(3/16)>.15$ in the third. This contradiction in every column and the direct summation argument of F10 exclude this regime.

## 7. Near the diagonal: charging crossing edges by gaps

Now $1\le D<3L/a$, still with $Q>.15a$, so $X>2780$ gives $Q>.498a$ by the floor. Thus $b>.11a^3$ by (1), and $b\ge310(a+D)$ since $310a/b+930L/(ab)<1$. If $D<100$, then $(aD-1)(2a-4+D)<2b$ by $a\ge1000$, so NEAR_DIAGONAL applies.

For $D\ge100$ repeat the actual cycle of F10 §6, keeping $D_0=2m_0-b$ for $m_0=\lfloor r/a\rfloor$. Here
$$
           m_0\ge154(a+D),\qquad 32\le D_0\le D/2 .
$$
The four offsets and their complements used there have at least $a/8$ donors in each class: substitute $n=\lfloor a/5-h/4\rfloor$, $v=\lfloor a/14\rfloor$, $0\le h\le a/2$ in $2n,a-3n-h-v,2v,n+h-v$, using $a\ge1000$. The receiver tests $1\le d_i\le D_0+3$, $d_i+2\le\ell_g\le a+D$ hold unchanged. The equal-mean demand and change estimates of F10 §6 still give $(D_0-6)m_0\le X_g\le(D_0+12)m_0$ because $m_0\ge154(a+D)$ and $\sigma\le5m_0$. Thus before residue rounding the fractional class counts are between $.09m_0$ and $1.45m_0$ by the $a/8$ donor lower bound and $D_0\ge32$. The change by at most $D_0+4$ in the same exact residue argument leaves integral target counts between $.08m_0$ and $1.5m_0$, with unchanged class sums and exact weighted demands.

We prove that the assignment to actual donors remains possible. Fix one class of $n'\ge a/8$ donors and again arrange the target intervals consecutively on the circle of circumference equal to the class sum. The provisional starts are equally spaced as in F10. Require distance $>1.55m_0$ to each of the two forbidden target intervals. At most $12$ positions are forbidden per donor by spacing $\ge m_0-1$; at most $82$ donors are forbidden per position by counting intervals of length $\ge.08m_0$ intersecting an arc of length $3.1m_0$, each excluding at most two donors. Since $12+82<n'$, Hall applies (sets up to $n'-12$ see at least that many positions, larger sets see all). Move to the actual consecutive donor intervals in this order, with starting errors at most $3a$. All edges at circular distance $\le m_0/2$ avoid forbidden targets since $3a+m_0+2+m_0/2<1.55m_0$. Their degrees are at most $28$ per donor and $4$ per target by the interval lengths (for a target the integer degree is at most $2+2.5m_0/(m_0-1)<5$). Put a lower bound $p_0=3(a+D)\le 3m_0/154$ on every allowed edge. Residual margins are nonnegative.

For the Hall slack, consider a nonempty proper set of donors with union $U$ and target neighbors of union $V$. The original slack $S=|V|-|U|$ is at least the sum of $\min(G,m_0)$ over the complementary gaps of lengths $G$ in $U$, hence at least $m_0-1$ per gap. We charge only the **crossing edges**, from outside donors into $V$, rather than the full degree of each nearby donor.

Lift a gap to $(0,G)$ on the real line. For any such edge in the gap take a lift of the target interval meeting the $m_0/2$-neighborhood of its outside donor. This lift also meets the periodic $m_0/2$-neighborhood of $U$, so its start is at most $m_0/2$ or its end is at least $G-m_0/2$. Charge the first possibility to the left, the other to the right. For the $j$-th outside donor from the left, a target charged left must end at or beyond $(j-1)(m_0-1)-m_0/2$. No $j\ge4$ is possible because its start is $\le m_0/2$ and its length $\le1.5m_0$. For $j=1$ these targets meet an interval of length $m_0$ so there are at most $15$; for $j=2$ they meet an interval of length $1$, at most three; for $j=3$ they contain the point $m_0/2$, at most two. The same applies from the right. Thus each gap has at most $40$ crossing edges and its charge $40p_0\le120m_0/154<m_0-1$. This proves all residual Hall inequalities (empty and full donor sets are automatic). Restore the lower bounds after integral flow and apply the genuine cycle realization of SECTOR §§1–3, just as in F10 §6.

The resulting nonzero full minor of the actual tangent map has integer coefficients and total degree at most $2abc$. Repeated interpolation supplies a nonzero value on the official integer grid $\{0,\ldots,2abc\}$.

**O.** The bound here leaves $5\le a<1000$ to be combined with other theorems and further arguments. The proof uses finite rational inequalities, not a finite rank scan or an unstated threshold.
```

### paper/original/twelve-sixtyfive-and-seam-atlas/SIXTYFIVE.md

```markdown
# Low-rank pivots, larger clusters and the first-axis cutoff 65

**M+C.** In strict rectangular H3 every $a\ge65$ gives full genuine critical tangent span and the integer-grid witness. This extends BALANCED_HESSIAN and HUNDRED, with all their inputs at e4a9da0519249347ba7059daf27d2121e06b2634. Additional paths under Friedland/Workstreams/RECT-H3 there: 2026-12-15/all-equality-and-negative-transfer/NEGATIVE_TRANSFER.md and 2026-12-16/five-rows-and-third-width/TORUS_HIGH.md, together with 2026-12-16/seven-eight-closure/LINEAR_MIXED.md §2.2.

Only $65\le a\le99,\ b<400a$ remains by the prior first-axis and outer-width theorems. Retain the reductions and notation of BALANCED_HESSIAN, notably $c>L,\ sL<E<(s+1)(L-s),\ 2s+1\le a,\ s\le49,\ W=s(s-1),\ Y=E-sL,\ r>ab/2$. We give all changes needed to the exact replay.

## 1. A stronger universal submersion lemma

Consider the auxiliary map of DUAL_SUBMERSION on $R_0$ generic marked pairs of sizes $d_1\le d_2$, $R_0<d_1d_2$. Let $k_0\in[0,d_1)$ be the real solution of $k_0(d_1+d_2-k_0)=R_0$. For every positive integer $e\le k_0$ the differential is surjective at **every** full-spark list of coefficients of dimension $e$.

If not, a nonzero annihilator $F$ sends each coefficient to a bilinear form vanishing at every marked pair and separately singular at its paired mark. Every nonzero such form has rank $>k_0$ by the scalar incidence in DUAL_SUBMERSION. Order the coefficients by nondecreasing image rank; the first $e$ form a basis by full spark. Their last rank $k$ exceeds $k_0$ since the map is nonzero. In this basis the first $e$ image matrices specify the map. The cost per pivot matrix of rank $h$ is at most $h(d_1+d_2-h)-2h$ relative to its mark, since its paired mark belongs to the product of kernels. This also holds for rank zero. Rank $d_1$ cannot occur by separate singularity. Thus $0\le h\le k\le d_1-1$ and this cost is at most $k(d_1+d_2-k-2)$ by monotonicity. On each remaining mark the projective coefficients cost $e-1$ and the singularity costs at least $2k$. We may ignore all further radial constraints after retaining the rank bound. For precision, stratify by the ranks and the finite orderings; the incidence uses the pivot image matrices and remaining projective coefficients as variables, so no cost for a basis of the original coefficient space is needed. Dominance requires
$$
 (R_0-e)(2k-e+1)\le e\,k(d_1+d_2-k-2),\quad\text{i.e.}\quad
 R_0(2k-e+1)\le e[k(d_1+d_2-k)-e+1].
$$
The difference of left and right in the last inequality is strictly positive already at $k=k_0$ and increasing thereafter, since $2R_0-e(d_1+d_2-2k_0)>0$. This is impossible.

Consequently in the replay both old-count tests may take the lower bound $t$ on $k_0/a$ itself as the submersion coefficient $D_*$, with the corresponding old-count fractions in BALANCED_HESSIAN and HUNDRED. Indeed $ta$ is below the smaller axis if needed: in the reduced sizes $(a-1,b-1)$, the smaller root is below $a-1$ since $r-1<(a-1)(b-1)$, and $t$ comes from $ta(a+b-ta)<r-1$ with $0<t<1$.

In the compressed Hessian step retain the sharper error $\lfloor h_1/G\rfloor\le D_* a$ for a small plane of dimension $h_1$. The two sufficient comparisons for excluding $m\ge h_1$ become
$$
 \frac{h_*\lambda}{2}>\frac{h-1+1/G}{a},\qquad
 \frac{h_*^2}{2}>\frac{(h-1)M_0+D_*}{a}.
$$
Use the former if $\lambda m\le h_1$, the latter otherwise, in the lower bound $T'\ge h_1\min(\lambda m,h_1)/2$. The corresponding full-plane estimate is unchanged.

## 2. One private donor down to eight

Use the $q=1$ construction in HUNDRED §1 when
$$
 s\ge8,\quad J=L-Y>Y,\quad R=Y\le s(s+1),\quad G=J-R\le2W .
$$
Here $R$ again denotes the remainder, not the critical rank. For $s\ge30$ this is NEGATIVE_BEYOND itself. For $20\le s<30$ the 14-template proof in HUNDRED applies provided that, when there are tiny bins, $R<W$. We will only invoke this statement when $L\le2s(s+1)+1$ or $Y<W$; either ensures that implication since $G>W$ for a tiny bin. If $a<3s+2$ use the other rectangle test of NEGATIVE_BEYOND §5 as there: $b>L-3s$, and all the projected second vectors fit by $r-N\le L-4s$.

For $8\le s\le19$ one has $W\ge56$ and $a\ge3s+2$. The same genuine template argument works with **19** ordinary templates per target. Without tiny bins the placement is immediate as in HUNDRED: $W+s(s+1)+1\le 3W$, with at most three free units, and at most five ordinary tiles. With tiny bins $R<W$, $z_i\le2$ and $d_i\le2W$. For $R\ge16$ the excess $Y'=R-3-2(R+1)/W$ is at least $.76R$, and the ratio of consumed excess to the available last-bin bound in HUNDRED is at most
$$
 \frac{57}{109}\cdot\frac{19}{16\cdot .76}<.83.
$$
As $u/n\le1+(W+2)/(W-2)\le1+58/54$, there are at most $1+(1+58/54)/.17<14$ complementary pieces at any bin. For $R<16$ there are still at most ten. Adding at most four final tiles and two free units gives the claimed bound. Greedy bridge placement needs $p-B>38$ in the notation there. Since $u>J-2$, $p-B\ge u/2$ suffices from $s=9$; for $s=8$ use $c/L=ab/(E+\theta)-1>2$ with $0\le\theta<1,\ ab/L\ge a/2$ and $E<9L$ to get $u>2(J-1)-1$. The sum of forbidden degrees for actual sources is at most $10+39<c$.

Here we need not bound $r-N$ by $L-4s$. In the projected first and second axes the **sum of squares** of rectangle sizes is at most
$$
          (s+1)^2+19s^2+9\le(a-s)(b-s).
$$
Indeed through $s=11$ use $54^2$ on the right. From $s=12$ use $a+b\ge s(s+1)+3,\ 65\le a\le b$ to bound the right below by $(65-s)(s^2-62)\ge46(1-62/144)s^2$. Each rectangle size is at most $(a-s)/2$ so NEGATIVE_TRANSFER's independent-rectangle criterion applies directly. The count $r-N\le21s+4$ still gives $N>ab/2-21s-4>\max(4a-6,2b+4)$; there is at most one private lift. The rest of the normalized proof and its actual-rank conclusion apply without alteration.

## 3. Reopening the width criterion

For the present $65\le a\le99$, $s\ge13$, the WIDE_FREE proof gives H3 under
$$
   Y^2+2WY\le M LW,\qquad
   M=\begin{cases}s-8&13\le s\le15,\\s-6&16\le s\le24,\\s-2&25\le s\le49.\end{cases}
$$
We check all changed gates; the actual columns and the exterior incidence are those of MULTICAST, FREE_M and WIDE_FREE as used in BALANCED_HESSIAN §1.

**Smaller residuals.** When $Y<W$ and $L\le2(W+Y)$ use §2 above (indeed $J>W>Y$). Otherwise $L>2(W+Y)$, $W\ge156$, $b>W$. Use the same one-exception packing. For $1\le Y<20$, $v/c<(Y+1)/(2(W+Y))\le20/350$ and the active fraction is below $29/175$. The shortfall chains consume less than $(1/3+20/350)c$ templates in the odd case, less than $(1/2+20/350)c$ in the even case. Thus the bounds for short templates in the odd case and full templates and untouched inactive owners in the even case still hold. The clean assignments for both $Y<20$ and $20\le Y<W$ hold since $8(L/20+1)+11<c$. For one exception only, the fixed vectors of each owner need to be independent in the second axis, with at most $s+1+v_i+5\le6s+6<b$ of them; two owner spans modulo the exception are independent since $2s+1\le a\le b$. The stronger $b/4$ bound in MULTICAST is not needed for §4's single-exception projection (there is no three-owner test). The same exterior estimate $N-2aK>2L$ follows from
$$
 N-2aK>.3ab-2a-(.1L+7)s-4,\qquad ab/L\ge\max(65/2,s+1/2),\quad L>2W,\quad 2a\le L+2 .
$$
Also $K>2$ may be taken as $L/20+1$, and $f(2s)-E>(s-6)L>L+K+2$.

**Main cap.** Take $Y\ge W$ so $L>2s^2,\ b\ge L-97$. First use the indicated cap for $s\le24$ and $M=s-9$ for $s\ge25$. Let $1\le m_0\le M$ be the actual cluster exception count and $K=ML/Y+1$. The residue condition of FREE_M follows at the chosen cap by $ML/Y\ge Y/W+2$, with the optional remainder placed first as in FREE_M. The cluster count is $>Y/(2M)>10$, and the forbidden sum $8K+2Y/W+9<L<c$ follows from $K\le L/(s-1)+1$. As in WIDE_FREE,
$$
 (r-N)/L\le[(2K+Y/W+4)s+m_0+3]/L
 \le (2s-11)/(s-1)+7s/(2s^2)<2,
$$
using $M\le s-6$. For the joint image, a fixed owner's active ordinary groups have at most $v_i\le(4+Y/W)s$ labels. Since $Y<L-s(s+1)$,
$$
 s+m_0+v_i+5 \le 6s-1+Y/(s-1)<5s-3+L/(s-1)< b/2 .
$$
The homogeneous capacity is at least $7b/2>2L$. The union of three owners' second lists and all exceptions takes at most
$$
 3(s+(4+Y/W)s)+M\le16s-e+3Y/(s-1)<13s-e-6+3L/(s-1)<b,\qquad e=s-M.
$$
For the last comparison use $L>2s^2,\ b\ge L-97$, $e=8$ at $13\le s\le15$ and $e\ge6$ thereafter. Thus the same three-owner independence test works. Also $2s+v_i+m_0-1<L/2$ by $2s+v_i+m_0-1\le7s-7+Y/(s-1)<6s-9+L/(s-1)$, and $2v_i\le P_i$ as in FREE_M. The small-support and large-support tests work because $(m_0-1)(s+1-m_0)\ge2s$ for $4\le m_0\le s-6$. All of these are the actual inequalities used in place of the convenient $b/4$ sizing bound.

For the exterior test it suffices, exactly as in WIDE_FREE, that
$$
                  ab/L-a(2M/Y+2/L)>s+M+4.
$$
For $13\le s\le15$ the left exceeds $65(1-97/338-14/156-2/338)>26$. For $16\le s\le24$ it exceeds $65(1-97/512-1/12-2/512)>46$ using $2(s-6)/W\le1/12$. For $s\ge25$, use $ab/L=a(1-(a-2)/L)$ and $2M/Y\le2(s-9)/W$; the lower comparison $a(1-a/L-2(s-9)/W)$ increases from $a=2s+1$ to $99$. Its loss from $2s+1$ at the left endpoint is at most
$$
          (2s+1)^2/(2s^2)+2(2s+1)(s-9)/W<6.
$$
This gives the required strict bound $2s-5$. Finally $f(2s)-E=sL-4s^2+2s-Y>(s-3)L>m_0L+K+2$.

**Raising the last cap.** Suppose now $s\ge25$ and the previous criterion at $s-9$ fails. Then $L>Y>(s-11)W\ge8400$ by $L>Y$ and $Y^2+2WY>(s-9)LW$. With $M=s-2$ we have $K\le2L/W+1$, and
$$
  (r-N)/L\le5/(s-1)+(7s+1)/L<.23 .
$$
The cluster count and clean matching follow as before. Now $s+m_0+v_i+5\le6s+3+L/(s-1)< b/4$, the homogeneous capacity is at least $3(3b/4)>r-N$ since $a-s-m_0\ge3$, and $(m_0-1)(s+1-m_0)\ge2s$ still holds up to $s-2$ by the endpoints. The support and fixed-space arguments thus persist. Also $f(2s)-E-M L>L-4s^2>K+2$.

For the tighter exterior count we need $N>m_0L+2aK+b$. The function $a(1-(a-2)/L-2K/L)$ increases over $2s+1\le a\le99$. At $2s+1$ the two losses are at most
$$
 \frac{(2s+1)(2s-1)}{L}<.30,\qquad
 (2s+1)(4/W+2/L)<.353
$$
by $L>(s-11)W$. Thus $ab/L-2aK/L>2s+.347$. Since $E/L<s+1,\ (r-N)/L<.23,\ m_0\le s-2,\ b/L\le1$, this proves the required estimate. In both cap arguments $N>4a$ follows from $K>2$. This completes the width proof.

## 4. Five nodal groups at variable width

Use LINEAR_MIXED §2.2 and TORUS_HIGH §1, without assuming their numerical ranges. In the notation of BALANCED_HESSIAN §5, take $V=\lfloor Q_0\rfloor+1$ whenever $V\ge10$. Divide these nodes evenly among five groups. Here $V\le\lfloor r/c\rfloor+1$, so the same symmetric saturation and sample arguments apply. Set $g_0=V-5$, $N_1=a_++g_0-1$,
$$
 C_0=(a_+-2)(a_+-Q_0(1+(1-2/a_-)/z))+N_1,\quad
 \beta_-=\max(0,a_-/(q+1/(a_-L_-))-2-1/x),\quad
 \beta_+=a_+/Q_0-2-(1-2/a_-)/z.
$$
The bounds on $\beta=c/b-1$ follow from $c/b=a/(Q+\theta/L)-L/b$. The quantities $N_1,C_0$ are upper bounds for their counterparts there. With $u=b-k$ for the polynomial normal rank $k$, the concavity argument of (7) in LINEAR_MIXED bounds
$$
 u<U=\frac{C_0}{g_0-1-\beta_+}
$$
provided $g_0-1>\beta_+$, $(4-\beta_+)a_-x\ge C_0$, $U<a_-x$, and $(\lceil V/5\rceil-2)U\le\beta_-a_-x$. Indeed the minima vanish at $U$ and the endpoint $b$ costs at least $(4-\beta)b$, just as there; $U$ need not be rounded. Since the actual slice rank $z_1$ has $k-z_1\le N_1 k/r$ and $m\le L-z_1$, the additional initial bound on $m/a$ is
$$
                1+\big(U+N_1/(a_--q(1+1/x))-2\big)/a_- .
$$
The numerator in the correction is positive (already $U>2$ from $V\le50$ and the old-count bounds). No assumption on a generic configuration of the actual contact planes is made.

**C.** Run python3 sixtyfive.py with assertions enabled. In addition to the earlier tests it applies the width gate as in HUNDRED §2, now with §3's cap, and the §2 short-bin gate for $s\ge8$ when $L\le2s(s+1)+1$. On $65\le a\le99,\ 1\le X\le400$ there are 695 successful boxes: 98 empty, 230 width, 10 short-bin, 177 submersion, 179 mixed and one $Q$ split. Together with the archived outer width and the first-axis results above, this proves the full tangent conclusion from $a=65$ and hence the grid statement by the same literal-minor interpolation. **O:** Smaller first axes are not covered by this manuscript alone.

Frozen companion files: BALANCED_HESSIAN.md at `141001c10a68f0a6627a01fb447b7a6a893048dd`, HUNDRED.md at `43bae3607abe7242e4c23cc53e7fd4f7fe8072a9`.
```

## 実配置への契約照合（確認済みの範囲と、外部AIの次の小課題）

元証明の正確な分岐は先に収録した §A–C。まず個々の固定履歴版の終端へ、算術仮定が成立する帯だけを接続する。HALL_WINDOW / LINEAR_MIXED / FIRST_1000 の実配置を、区間表の検査だけで置換しない。

| 既存の無条件終端 | 今回照合した条件（すべて Strict も必要、L=a+b−2、E=deficit） | 固定版の import 閉包 |
|---|---|---|
| horizon_grid36 | 16≤K, 16K≤a, L≤2K², E+B=K(L+1−K), 192B≤b | AspectTerminal36、192ローカルモジュール、入力ハッシュをすべて照合 |
| whole_layer36 | 16≤K, 16K≤a, 192(L−K(K−1))≤b, (K−1)L<E<K(L+1−K) | 同上 |
| balanced_grid40 | 800≤q, 1000q≤a, b≤2a, qL≤E≤(q+1)(L+1−(q+1)) | MixedTerminal40、220ローカルモジュール、入力ハッシュをすべて照合。履歴ログは16の差分再生（固定親204あり） |
| tall_layers40 | 3000≤q, b≤2a, qL≤E≤(q+1)(L+1−(q+1)) | 同上 |
| pencil_grid39 | 17≤K, (K−1)L<E, E+B=K(L+1−K), 3L²≤(c−L)K², 20BL≤aK² | PencilGrid39、214ローカルモジュールを照合 |
| balanced_pencil39 | 24≤K, b≤2a, (K−1)L<E, E+B=K(L+1−K), 60B≤K² | 同上 |
| strip_grid34 | 6a≤b, 3L≤c, 5L≤(E/L+1)² | FlagBand34、186ローカルモジュールを照合 |
| ratio_grid34 | 6a≤b, 2000L≤a², 3L≤c≤8L | 同上 |

すべての正確な宣言を下の「履歴の契約ソース」で全文確認できる。巨大な検証済み依存は再実装せず、固定版ごとのキャッシュに含まれる部品として扱う。上の4閉包を一つの src/ に混ぜない。名前が同じでも RankOpen/Target/FortyEightOwnerProjector などの異版がある。同名のまま import すると別型を読み得る。依存の物理的な再構築を要する場合だけ、対象履歴版の INPUT_SHA256 と ORDER で同じバイト列を選ぶ。

### 残る入力と実装の完了基準

- 最優先は、固定ラベルの多項式 lift が原証明の真の contact を与えること、選択した radial だけで割った商における独立性、外側の置換共変性、保持した行の full-spark、同じ配置の annihilator budget。入力箇所は末尾収録の FRONTIER.md。これらを補題の仮定に残して全域を閉じたことにしない。
- Fourier の stationary_fourier_code_open131 は 10≤a、Strict、L<c の下で一つの開条件を返す。long_strict_actual_first_word132 はさらに ¬GridSpan を取る欠損解析中の出口であって、GridSpan そのものではない。訂正済み aL/q の適用閾値を変更しない。
- 今すぐ開始可能な小課題は既存の数値帯がどの終端の必要条件を満たすかの分類と、固定済みの算術出口に接続するコード。物理プロファイルの供給は第4版の未照合 D。紙面上の既存証明と型の供給を区別し、未照合の実配置を新しい仮定として全域へ昇格させない。

## 履歴の契約ソース（全文・同時 import しない）

### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave36/Final/Large/aspect-terminal/AspectTerminal36.lean

```lean
import PaidTerminal35
import AspectExit36
import StarDouble35

/-! Exact broad-contact payment and full-contact squeeze, with no aspect cut. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c K B H M r E Q t g : ℕ}

theorem horizon36 (hs : Strict a b c) (hk : 16 ≤ K)
    (hK : 16*K ≤ a) (he : deficit a b c ≤ K*L a b) :
    7*L a b ≤ c := by
  let t := L a b
  let r := expected a b c
  let E := deficit a b c
  have hb := hs.ordered₁
  have ht : 8*t+16 ≤ 16*b ∧ 1 ≤ t := by unfold t L;omega
  have hab : r+E = a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have h₁ := Nat.mul_le_mul_left K ht.1
  have h₂ := Nat.mul_le_mul_right b hK
  change E ≤ K*t at he
  have hr : 7*(K*t)+16*K ≤ r := by linarith only [h₁,h₂,hab,he]
  by_contra! hc
  change c < 7*t at hc
  have h₃ := Nat.mul_le_mul_right t hr
  have h₄ := Nat.mul_le_mul_right c he
  have h₅ := Nat.mul_le_mul_left (K*t) hc.le
  have h₆ := Nat.mul_le_mul_right t hk
  have hsl : r*t < E*c+t+c := slack34 hs
  linarith only [hsl,h₃,h₄,h₅,h₆,hc,ht.2]

theorem horizon_area36 (ht : L a b ≤ 2*(K*K)) (hk : 16 ≤ K)
    (hb : a ≤ b) : 3*(a*b) ≤ 4*K^4 := by
  have hk' := Nat.mul_le_mul hk hk
  have h : 4*(a+b) ≤ 9*(K*K) := by unfold L at ht;omega
  have hh := Nat.mul_le_mul h h
  have hs : 4*(a*b) ≤ (a+b)*(a+b) := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hb
    rw [hu]
    linarith only [Nat.zero_le (u*u)]
  linarith only [hh,hs,Nat.zero_le (K^4)]

theorem horizon_gap36 (ht : 40 ≤ t) (hq : 6*t ≤ Q) (hc : c=t+Q)
    (hK : 16 ≤ K) (hD : t ≤ 2*(K*K))
    (he : E+B+K*K=K*t+K) (hg : 4*g ≤ Q) (hsl : r*t<E*c+t+c) :
    r+t+g ≤ K*Q+E := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<t)
  have hk := Nat.mul_le_mul_left K hK
  rw [Nat.mul_comm K 16] at hk
  have h₁ := Nat.mul_le_mul_left Q (show 15*t+32*E ≤ 32*(K*t) by omega)
  have h₂ := Nat.mul_le_mul_left t hq
  have h₃ := Nat.mul_le_mul_left Q ht
  have h₄ := Nat.mul_le_mul_left t hg
  rw [hc] at hsl
  linarith only [hsl,h₁,h₂,h₃,h₄,hq,Nat.zero_le Q]

theorem horizon_exit36 (hs : Strict a b c) (hc : 7*L a b ≤ c) (hk : 16 ≤ K)
    (hK : 16*K ≤ a) (ht : L a b ≤ 2*(K*K))
    (he : deficit a b c + B = K*(L a b+1-K)) (hB : 192*B ≤ b)
    (hgap : expected a b c+L a b+g ≤ K*(c-L a b)+deficit a b c)
    (hpay : B*(c-L a b) ≤ M*g)
    (hv : GenuineMax33 a b c H M) (h : SharpWindow33 a b c H M) : False := by
  have hb := hs.ordered₁
  have hx := h.2.2.1
  have hlm := h.1.2.2.2.2.1
  have hsaturate : deficit a b c ≤ K*(L a b+1-K) := by omega
  have hka : K ≤ a := by omega
  by_cases hsmall : K+M ≤ b
  · have hF := strict_flag34 (d:=M) hs hv h.1 hka hsaturate
      (fun p hp => Or.inl (le_min le_rfl (by omega)))
    have hP := paid_local35 hs hv hka hsmall he
    exact paid_impossible35 (Nat.sub_add_cancel hlm) hx.le (by omega) hF hP hgap hpay le_rfl
  have hcost := h.2.2.2.2.2.1
  have hwidth : K ≤ M ∧ 32*(L a b-M) ≤ 17*L a b ∧ 24*K ≤ L a b ∧ b ≤ L a b := by
    unfold L at *
    omega
  have hh : 96*(K*L a b) ≤ 96*deficit a b c+97*(K*K) := by
    have h' : K*(L a b+1-K)+K*K = K*L a b+K := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : K≤L a b+1),Nat.mul_add,Nat.mul_one]
    omega
  have hroom : 2*(a+b) < expected a b c := by
    apply lt_trans _ (strict_labels28 hs)
    unfold L at hc
    omega
  have hF := strict_flag34 (d:=M-K) hs hv h.1 hka hsaturate
    (fun p hp => Or.inr (by omega))
  exact aspect_exit35 (by omega : 0 < L a b) hc
    (Nat.add_sub_of_le (show H ≤ deficit a b c by omega))
    (Nat.add_sub_of_le hlm) hwidth.1 hcost (by omega) hwidth.2.1
    hk hwidth.2.2.1 ht hh (critical34 hs) (slack34 hs) hF (actual_double35 hs hv hka hsaturate hroom)

theorem horizon_grid36 (hs : Strict a b c) (hk : 16 ≤ K) (hK : 16*K ≤ a)
    (ht : L a b ≤ 2*(K*K))
    (he : deficit a b c + B = K*(L a b+1-K))
    (hB : 192*B ≤ b) : GridSpan a b c (expected a b c) := by
  let t := L a b
  let Q := c-t
  let g := Q/4
  have hb := hs.ordered₁
  have ht' : 40 ≤ t ∧ K ≤ t ∧ b+1 ≤ t := by unfold t L;omega
  have hElo : K ≤ deficit a b c / b := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
    have h' := Nat.mul_le_mul_left K (show b+K ≤ L a b+1-K by unfold L;omega)
    rw [Nat.mul_add] at h'
    omega
  have hEhi : deficit a b c ≤ K*L a b := by
    have h' := Nat.mul_le_mul_left K (show L a b+1-K ≤ L a b by omega)
    omega
  have hc := horizon36 hs hk hK hEhi
  have hq : 6*t ≤ Q := by unfold Q t;omega
  have hs' : deficit a b c+B+K*K=K*t+K := by
    rw [he,← Nat.mul_add,Nat.sub_add_cancel (by omega : K≤L a b+1),Nat.mul_add,Nat.mul_one]
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,M,hv,h,_⟩ := all_depths33 hs (by omega) hf
  have hfloor := aspect_mixed_floor35 hs hc hk hK (horizon_area36 ht hk hb) hElo hEhi hv h.1
  have hpay : B*Q ≤ M*g := by
    have hx := Nat.mul_le_mul_left B (show Q ≤ 4*g+3 by unfold g;omega)
    have hy : 3*B ≤ g := by unfold g;omega
    have hz := Nat.mul_le_mul_right g (show 4*B+1 ≤ M by omega)
    linarith only [hx,hy,hz]
  have hgap := horizon_gap36 (g:=g) (c:=c) ht'.1 hq (by omega) hk ht hs'
    (by unfold g;omega) (slack34 hs)
  exact horizon_exit36 hs hc hk hK ht he hB hgap hpay hv h

theorem whole_layer36 (hs : Strict a b c)
    (hk : 16 ≤ K) (hK : 16*K ≤ a)
    (hw : 192*(L a b-K*(K-1)) ≤ b)
    (hl : (K-1)*L a b < deficit a b c)
    (hu : deficit a b c < K*(L a b+1-K)) :
    GridSpan a b c (expected a b c) := by
  let B := K*(L a b+1-K)-deficit a b c
  have he : deficit a b c + B = K*(L a b+1-K) := Nat.add_sub_of_le hu.le
  have ht : b ≤ L a b ∧ K ≤ L a b := by unfold L;omega
  have h₀ : (K-1)*L a b+L a b = K*L a b := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (show L a b ≤ K*L a b from Nat.le_mul_of_pos_left _ (by omega))]
  have h₁ : K*(K-1)+K=K*K := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (show K ≤ K*K from Nat.le_mul_of_pos_left _ (by omega))]
  have h₂ : deficit a b c+B+K*K=K*L a b+K := by
    rw [he,← Nat.mul_add,Nat.sub_add_cancel (by omega : K≤L a b+1),Nat.mul_add,Nat.mul_one]
  exact horizon_grid36 hs hk hK (by omega) he (by omega)

#print axioms horizon36
#print axioms horizon_area36
#print axioms horizon_gap36
#print axioms horizon_exit36
#print axioms horizon_grid36
#print axioms whole_layer36
end
end RectangularH3.FortyEight
```

### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave36/Final/Large/flag-band/FlagBand34.lean

```lean
import FlagAssembly34
import FlagCuts34

/-! All genuine Jacobian obstructions in the deep high-aspect strip are
    impossible, by the estimated local-plane differential and the
    strict drop of the crossed costs up to saturation. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c r H M p L₀ E w : ℕ}

theorem strip_large_plane34 (hs : Strict a b c)
    (hl : 3*L a b ≤ c) (hd : deep34 a b c)
    (hv : GenuineMax33 a b c H M) (h : SharpWindow33 a b c H M) :
    b < widthGate34 a + M := by
  by_contra! hsmall
  obtain ⟨hp,hK,h₁,h₂,h₃⟩ := strip_cuts34 hs hl hd
  have he := h.2.2.1
  have hm := h.1.2.2.2.2.1
  have hflag := strict_flag34 (d:=M) hs hv h.1 hK h₂
    (fun k hk => Or.inl (le_min le_rfl (by omega)))
  have hlo := local_lower34 hs hv (hp.trans hK) (by omega) h₁
  exact flag_collision34 (Nat.sub_add_cancel hm) he.le (by omega) hflag hlo h₃

theorem strip_excludes34 (hs : Strict a b c) (hwide : 6*a ≤ b)
    (hl : 3*L a b ≤ c) (hd : deep34 a b c)
    (hv : GenuineMax33 a b c H M) (h : SharpWindow33 a b c H M) : False := by
  obtain ⟨K,_,h₀,h₁,h₂,h₃,h₄,h₅⟩ := gate_minima34 hs hl hd
  have hlarge := strip_large_plane34 hs hl hd hv h
  have ha := hs.first
  have hcost := h.2.2.2.2.2.1
  have htri := h.2.2.2.2.1
  have he := h.2.2.1
  have hm := h.1.2.2.2.2.1
  have hK : K ≤ a ∧ K ≤ M ∧ 5*(L a b-M) ≤ L a b := by
    unfold L widthGate34 at *
    omega
  have hflag := strict_flag34 (d:=M-K) hs hv h.1 hK.1 h₅
    (fun p hp => Or.inr (by omega))
  exact large_flag_impossible34 (by unfold L;omega : 0 < L a b) hl
    (Nat.add_sub_of_le (show H ≤ deficit a b c by omega))
    (Nat.add_sub_of_le hm) hK.2.1 hcost (by omega) hK.2.2
    h₀ h₂ h₃ h₄ (critical34 hs) (slack34 hs) hflag htri (actual_clip34 hs hv hK.1 h₅)

theorem strip_spans34 (hs : Strict a b c) (hb : 6*a ≤ b)
    (hl : 3*L a b ≤ c) (hd : deep34 a b c) : SpanAt a b c := by
  by_contra hf
  obtain ⟨_,_,hv,h,_⟩ := all_depths33 hs (by omega) hf
  exact strip_excludes34 hs hb hl hd hv h

theorem strip_grid34 (hs : Strict a b c) (hb : 6*a ≤ b)
    (hl : 3*L a b ≤ c) (hd : 5*L a b ≤ (deficit a b c / L a b+1)*(deficit a b c / L a b+1)) :
    GridSpan a b c (expected a b c) :=
  grid_of_complex (strip_spans34 hs hb hl hd)

theorem ratio_grid34 (hs : Strict a b c) (hb : 6*a ≤ b)
    (hsz : 2000*L a b ≤ a*a) (hl : 3*L a b ≤ c) (hu : c ≤ 8*L a b) :
    GridSpan a b c (expected a b c) := by
  have hf := hs.first
  have ha : 1000 ≤ a := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right h (show 0 < a by omega)
    unfold L at hsz
    omega
  exact grid_of_complex (strip_spans34 hs hb hl (deep_band34 hs ha hsz hl hu))

#print axioms strip_large_plane34
#print axioms strip_excludes34
#print axioms strip_spans34
#print axioms strip_grid34
#print axioms ratio_grid34
end
end RectangularH3.FortyEight
```

### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave39/LongPencil/pencil-grid/PencilGrid39.lean

```lean
import PencilExit39
import ChargedStars39

/-! Low-contact elimination via auxiliary pencils together with the
exact charged-star bound gives a true integral-grid spanning result. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c K B : ℕ}

theorem pencil_grid39 (hs : Strict a b c) (hk : 17≤K)
    (hlo : (K-1)*L a b < deficit a b c)
    (he : deficit a b c+B=K*(L a b+1-K))
    (hQ : 3*L a b*L a b ≤ (c-L a b)*(K*K))
    (hB : 20*B*L a b ≤ a*(K*K)) :
    GridSpan a b c (expected a b c) := by
  let t := L a b
  have ha := hs.first
  have hb := hs.ordered₁
  have ht : 0<t ∧ a≤t := by unfold t L;omega
  have h₁ : (K-1)*t+t=K*t := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega : 0<K))]
  have hK₀ : K≤t+1 := by
    by_contra! hn
    change deficit a b c+B=K*(t+1-K) at he
    rw [Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero] at he
    omega
  have he' : deficit a b c+B+K*K=K*t+K := by
    change deficit a b c+B=K*(t+1-K) at he
    rw [he,← Nat.mul_add,Nat.sub_add_cancel hK₀,Nat.mul_add,Nat.mul_one]
  have h₀ := Nat.mul_le_mul_left K hk
  rw [Nat.mul_comm K 17] at h₀
  change (K-1)*t<deficit a b c at hlo
  have ht' : 16*(K*K)≤17*t := by omega
  have hQ' : 3*t*t ≤ (c-t)*(K*K) := hQ
  have hc : 3*L a b ≤ c := by
    have hc' : 5*t≤2*(c-t) := by
      apply Nat.le_of_mul_le_mul_right _ ht.1
      linarith only [hQ',Nat.mul_le_mul_left (c-t) ht',Nat.zero_le (t*t)]
    change 3*t≤c
    omega
  have hB' : 20*B≤K*K := by
    apply Nat.le_of_mul_le_mul_right _ ht.1
    rw [Nat.mul_comm (K*K) t]
    exact hB.trans (Nat.mul_le_mul_right _ ht.2)
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,M,hj,h,_,hbad,_⟩ := charged_survivor39 hs hk hlo he hQ hB' hf
  have hE : 19*L a b≤7*deficit a b c := by
    change 19*t≤7*deficit a b c
    have := Nat.mul_le_mul_right t (show 16≤K-1 by omega)
    omega
  have hM := pencil_ten39 hs hc hf hj h hE
  linarith only [hbad,hB,Nat.mul_le_mul_right (K*K) hM.le]

theorem pencil_slope39 (hs : Strict a b c) (hk : 17≤K)
    (he : deficit a b c+B=K*(L a b+1-K))
    (hwide : 3*L a b*L a b + 2*L a b*(K*K) ≤ a*b*K) :
    3*L a b*L a b ≤ (c-L a b)*(K*K) := by
  let t := L a b
  let r := expected a b c
  let E := deficit a b c
  have ha := hs.first
  have hb := hs.ordered₁
  have hE : E+1 ≤ K*t := by
    have hE₀ : 0<E := Nat.sub_pos_of_lt (expected_pos_lt_product hs).2
    change E+B=K*(t+1-K) at he
    have hK₀ : K≤t+1 := by
      by_contra! hn
      rw [Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero] at he
      omega
    have he' : E+B+K*K=K*t+K := by
      rw [he,← Nat.mul_add,Nat.sub_add_cancel hK₀,Nat.mul_add,Nat.mul_one]
    have h₀ := Nat.mul_le_mul_left K hk
    rw [Nat.mul_comm K 17] at h₀
    omega
  have hr : r+E=a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have h₁ : a*b < K*(t+c) := by
    suffices hh : a*b*t < K*(t+c)*t from Nat.lt_of_mul_lt_mul_right hh
    have hsl : r*t < E*c+t+c := slack34 hs
    rw [← hr]
    linarith only [hsl,Nat.mul_le_mul_right (t+c) hE]
  change 3*t*t + 2*t*(K*K) ≤ a*b*K at hwide
  change 3*t*t ≤ (c-t)*(K*K)
  linarith only [hwide,Nat.mul_le_mul_right K h₁.le,
    Nat.mul_le_mul_right (K*K) (show c≤c-t+t by omega)]

theorem balanced_pencil39 (hs : Strict a b c) (hk : 24≤K) (hb : b≤2*a)
    (hlo : (K-1)*L a b < deficit a b c)
    (he : deficit a b c+B=K*(L a b+1-K))
    (hB : 60*B ≤ K*K) :
    GridSpan a b c (expected a b c) := by
  let t := L a b
  have ha := hs.first
  have hb' := hs.ordered₁
  have ht : t ≤ a+b ∧ t≤3*a := by unfold t L;omega
  have hm : 2*t*t ≤ 9*(a*b) := by
    have h₀ := Nat.mul_le_mul ht.1 ht.1
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hb'
    have h₁ := Nat.mul_le_mul_left x (show x≤a by omega)
    have h₂ := Nat.mul_le_mul_left a (show x≤a by omega)
    rw [hx] at h₀ ⊢
    linarith only [h₀,h₁,h₂]
  have h₁ : (K-1)*t+t=K*t := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega : 0<K))]
  change (K-1)*t<deficit a b c at hlo
  change deficit a b c+B=K*(t+1-K) at he
  have hK₀ : K≤t+1 := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero] at he
    omega
  have he' : deficit a b c+B+K*K=K*t+K := by
    rw [he,← Nat.mul_add,Nat.sub_add_cancel hK₀,Nat.mul_add,Nat.mul_one]
  have h₀ := Nat.mul_le_mul_left K hk
  rw [Nat.mul_comm K 24] at h₀
  have ht' : 23*(K*K)≤24*t := by omega
  have hwide : 3*t*t+2*t*(K*K) ≤ a*b*K := by
    linarith only [Nat.mul_le_mul_left t ht', Nat.mul_le_mul_left (a*b) hk,hm,
      Nat.zero_le (t*t)]
  apply pencil_grid39 hs (by omega) hlo he (pencil_slope39 hs (by omega) he hwide)
  change 20*B*t≤a*(K*K)
  linarith only [Nat.mul_le_mul_left a hB,Nat.mul_le_mul_left B ht.2]

#print axioms pencil_grid39
#print axioms pencil_slope39
#print axioms balanced_pencil39
end
end RectangularH3.FortyEight

/-! A uniform floor for every first-excess scale. Here E−L is
untruncated when E≥L. The cutoff in the earlier fixed multiples
of L is not used. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c H M : ℕ}

theorem pencil_all39 (hs : Strict a b c) (hc : 3*L a b ≤ c) (hf : ¬SpanAt a b c)
    (hv : JointGenuine36 a b c H M) (h : SharpWindow33 a b c H M)
    (hE : L a b ≤ deficit a b c) : a*(deficit a b c-L a b) < 12*deficit a b c*M := by
  let t := L a b
  let E := deficit a b c
  have hM := h.1.2.2.1
  have ha := hs.first
  have hb := hs.ordered₁
  have ht : 0<t := by unfold t L;omega
  change t≤E at hE
  change a*(E-t)<12*E*M
  by_cases hn : a≤12*M
  · have h₁ := Nat.mul_lt_mul_of_pos_left (show E-t<E by omega) (show 0<a by omega)
    linarith only [h₁,Nat.mul_le_mul_right E hn]
  let K := (a+1)/2
  let ρ := 2*K/5
  let p := a-ρ
  have hr := pencil_scale39 hs hc
  have h₀ : 0<ρ ∧ 5*ρ≤2*K ∧ a≤7*ρ ∧ 9*ρ≤t ∧ M≤ρ := by
    unfold ρ K t L
    omega
  have hp : p≤a ∧ p+M≤b := by unfold p;omega
  obtain ⟨hh,hsize⟩ := charged_slope39 hs hc hf hv h (by omega)
  have hslot : H+ρ≤p*M := by
    have h₁ := Nat.mul_le_mul_right M (show a+2+4*ρ≤4*p by unfold p ρ K;omega)
    linarith only [hsize,h₁,Nat.le_mul_of_pos_right ρ hM]
  have hg : PencilGate39 a b c (expected a b c-p) ρ K := by
    refine ⟨h₀.1,fun j hj he => ?_,?_⟩
    · have := gate_min39 hb hr he hj
      unfold K
      omega
    · have h₁ := Nat.mul_lt_mul_of_pos_right (gate_count39 (by omega : 12≤b) hr) h₀.1
      rw [show expected a b c-p-ρ+1=expected a b c-a+1 by unfold p;omega]
      have h₂ := Nat.mul_le_mul_left (expected a b c-a+1) (show 3*ρ≤2*(K-ρ) by omega)
      linarith only [h₁,h₂]
  have hpencil := pencil_genuine39 hs hv.basic hp.1 hp.2 le_rfl hslot hg
  change ρ*(E-H)≤(H+ρ)*(t-M) at hpencil
  change 2*H*t<(2*E+t)*M at hh
  have hx : 9*(ρ*(E-t))≤10*H*t := by
    have h₁ := Nat.mul_le_mul_left ρ (show E≤E-H+H by omega)
    have h₂ := Nat.mul_le_mul_left (H+ρ) (Nat.sub_le t M)
    have h₃ := Nat.mul_le_mul_left H h₀.2.2.2.1
    have h₄ := congrArg (fun x : ℕ => ρ*x) (Nat.sub_add_cancel hE)
    linarith only [hpencil,h₁,h₂,h₃,h₄]
  linarith only [hx,hh,Nat.mul_le_mul_right (E-t) h₀.2.2.1,
    Nat.mul_le_mul_right M hE,Nat.zero_le (E*M)]

#print axioms pencil_all39
end
end RectangularH3.FortyEight
```

### Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave42/Long/mixed-delta40/Sources/MixedTerminal40.lean

```lean
import ProductLower40
import BalancedWindow40

/-! A balanced, all-offset route through a canonical mixed record.
The label need not be equivariantly selected. Instead the upper
estimate is simultaneous at every label and the lower estimate is
chosen only after all opens have been intersected. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c H M q p v e K g : ℕ}

theorem mixed_impossible40 (hs : Strict a b c) (hf : ¬SpanAt a b c)
    (hc : 3*L a b≤c) (hq : 16≤q)
    (hlo : q*L a b≤deficit a b c) (he : deficit a b c < (q+1)*L a b)
    (hneg : deficit a b c ≤ (q+1)*(L a b+1-(q+1)))
    (hj : JointGenuine36 a b c H M) (h : SharpWindow33 a b c H M)
    (s : MixedWindow40 a b c H M p v e K g) : False := by
  refine joint_demand49 hs hf hj h s.owners s.horizontal s.vertical s.seats
    s.outside s.thickness s.height ?_ ?_
  · intro δ hδ
    exact negative_fraction38 hq hc (Nat.add_sub_of_le h.1.2.2.2.2.1) (ceil_scale38 hs he)
      (negative_height38 hs hc hq hlo hneg hj.basic h.1) hδ
  · exact fun u hu i hi => mixed_bound40 u hu i hi s.gate s.records s.cost

theorem balanced_grid40 (hs : Strict a b c) (hq : 800≤q)
    (ha : 1000*q≤a) (hb : b≤2*a)
    (hlo : q*L a b ≤ deficit a b c) (hneg : deficit a b c ≤ (q+1)*(L a b+1-(q+1))) :
    GridSpan a b c (expected a b c) := by
  have hab := hs.ordered₁
  have ht : 0<L a b ∧ L a b≤2*b := by unfold L;omega
  have he : deficit a b c < (q+1)*L a b :=
    hneg.trans_lt (Nat.mul_lt_mul_of_pos_left (show L a b+1-(q+1)<L a b by omega) (by omega))
  have hr : expected a b c+deficit a b c=a*b :=
    Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have hc := scale_sign40 hq ha ht.1 ht.2 hr he (slack34 hs)
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,M,hj,h⟩ := charged_sharp36 hs (by omega) hf
  exact mixed_impossible40 hs hf (by omega) (by omega) hlo he hneg hj h
    (balanced_window40 hs hf hq ha hb hc hlo he hneg hj h)

theorem tall_layers40 (hs : Strict a b c) (hq : 3000≤q) (hb : b≤2*a)
    (hlo : q*L a b ≤ deficit a b c) (hneg : deficit a b c ≤ (q+1)*(L a b+1-(q+1))) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have ht : 0<L a b ∧ L a b≤3*a := by unfold L;omega
  have hq₀ : q≤L a b := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le (by omega : L a b+1≤q+1),Nat.mul_zero] at hneg
    have h₀ : 0<q*L a b := Nat.mul_pos (by omega) ht.1
    omega
  have hsq : q*q+q ≤ L a b := by
    have h₀ := congrArg (fun x : ℕ => (q+1)*x) (Nat.sub_add_cancel
      (show q+1≤L a b+1 by omega))
    linarith only [h₀,hlo,hneg]
  have h₁ := Nat.mul_le_mul_right q hq
  exact balanced_grid40 hs (by omega) (by omega) hb hlo hneg

#print axioms mixed_impossible40
#print axioms balanced_grid40
#print axioms tall_layers40
end
end RectangularH3.FortyEight
```

### Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-ActualIncidenceAndMaskDecoder/Checked/FortyEightActualProfileExit139.lean

```lean
import FortyEightActualProfile139
import FortyEightActualFullIncidence139

namespace RectangularH3.FortyEight
open Matrix Set Module Mixed
noncomputable section

theorem no_actual_profile_catalog139
    {I : Type*} [Finite I] {a a₀ a₁ b c₃ r n q q₀ Q E u : ℕ}
    {x h M k QB : ℝ} {c : MixedRow134}
    (hb : 0<b) (hnb : n+1≤b)
    (roster : Fin b → ℕ) (e : Roster136 roster ≃ Fin r)
    (hroster : ∀ j, roster j+q≤a) (hQ : ∀ j, a-roster j≤Q)
    (ha₀ : 0<a₀) (ha : a₀≤a) (ha₁ : a≤a₁) (hq : q₀≤q) (hq₀ : 0<q₀)
    (hx : 0<x) (hbx : x*(a:ℝ)≤b)
    (hh : 0≤h) (hh0 : h+u<a₀) (hM : 0<M) (hk : 0≤k)
    (hQB : 0≤QB) (hQB0 : QB≤a₀) (hE : (E:ℝ)≤QB*b) (hr : r+E=a*b)
    (hstyle : (u=0 ∧ k=0) ∨ 1≤u)
    (hc : c ∈ allMixedRows134) (hn : c.n=n+1)
    (hcR : profileRho139 a₀ a₁ h u M k≤c.rho.val)
    (hcN : 0≤profileN139 a₀ x QB k)
    (hcT : c.T.val≤endpointT0134 (n+1) a₀ a₁
      ((lowChoices132 (n+1) q₀ a₀).card:ℝ)
      ((lowChoices132 n q₀ a₀).card:ℝ)
      (profileH139 h M x) (profileN139 a₀ x QB k))
    (hcC : endpointCost0134 (n+1) a₀ Q (profileH139 h M x)≤c.cost.val)
    (hcU : profileRight139 a₀ x h u M k≤c.right.val)
    (hcPi : c.pi.val≤1-(((n+1)*n:ℕ):ℝ)/(2*((a₀:ℝ)*x)))
    (H N ρ : I → ℕ) (m w budget : I → ℝ) (outside : ∀ i, Fin (N i) ↪ Fin r)
    (hProfile : ∀ i, 0<ρ i → ρ i≤N i →
      0≤m i ∧ m i≤M*a ∧ (H i:ℝ)≤h*m i ∧ w i≤(a:ℝ)+b ∧
      ρ i=⌈((a:ℝ)-u-h)*m i+k*a⌉₊ ∧
      budget i≤((H i:ℝ)+ρ i)*w i ∧ N i+a+⌈k*(a:ℝ)⌉₊=r+u ∧ N i≤a*b) :
    ¬ Contact.Generic (fun z : Marks r a b c₃ → ℂ =>
      LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l)) ∧
        ∃ i, 0 < ρ i ∧ ρ i ≤ N i ∧
          ∃ (T : TensorIndex a b c₃ → ℂ) (A : Matrix (Fin (N i)) (Fin (ρ i)) ℂ),
            FullSpark134 A ∧ finrank ℂ (jointProjectedContact133 z T) = H i ∧
            (finrank ℂ (outsideIncidence134 z T (outside i) A) : ℝ) ≤ budget i) := by
  intro hActual
  exact no_owner_actual_profile_catalog139 hb hnb roster e hroster hQ
    ha₀ ha ha₁ hq hq₀ hx hbx hh hh0 hM hk hQB hQB0 hE hr hstyle hc hn
    hcR hcN hcT hcC hcU hcPi H N ρ m w budget outside hProfile
    (actual_generic_full_incidence139 H N ρ budget outside hActual)

#print axioms no_actual_profile_catalog139
end
end RectangularH3.FortyEight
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
LargeDispatchArithmetic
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


### RECT-H3-External-Kit.tar.gz!/BASE/src/LargeDispatchArithmetic.lean @ ca9ece560e2d774625be12b8a9508b658dd61c55

モジュール: `LargeDispatchArithmetic`。復元先: `src/LargeDispatchArithmetic.lean`。SHA-256: `fdbe9328cc1c345a81b4712bb68b2632e9c85c3eef4de7a7cb5fdfb7fb46258f`。

```lean
import Target

namespace RectangularH3.External

def largeWidthCut (a : ℕ) : ℕ := if a < 100 then 400 * a else 100 * a

/-- Disjoint ordered selector of the original largeFirst paper, after early
and low deficit have been consumed. This does not establish any geometry. -/
theorem large_dispatch_arithmetic (a b d : ℕ) (ha : 48 ≤ a) :
    1000 ≤ a ∨
    (a < 1000 ∧ 4 * a ≤ b ∧ 3 * d ≤ b) ∨
    (a < 1000 ∧ largeWidthCut a ≤ b ∧ b < 3 * d) ∨
    (b < largeWidthCut a ∧ (b < 4 * a ∨ b < 3 * d) ∧
      (a ≤ 64 ∨ (65 ≤ a ∧ a ≤ 99) ∨ (100 ≤ a ∧ a ≤ 141) ∨
        (142 ≤ a ∧ a ≤ 999))) := by
  have hc : 4 * a ≤ largeWidthCut a := by unfold largeWidthCut; split <;> omega
  omega

#print axioms large_dispatch_arithmetic
end RectangularH3.External
```
