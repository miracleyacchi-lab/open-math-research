# FIRSTAXES：a=6 の SIX_ONE

本資料は長方形H3・第4版の非圧縮単体引継ぎです。

## 実装目標
`a=6`、`27≤b`、`L 6 b<c`、`deficit 6 b c=2*b+1` の SIX_ONE を既存の格子終端に渡す。全 a≤12 の準備完了ではない。同一の物理ラベルの ownerQ/thirdQ/OR=BW/receiver/owner核/factor/実列を原証明から取る。仮定無しの固定チャートを多数合わせるのではなく同じ生パラメータの開条件を合わせる。

```lean
import SixOneCommonSurj140
import SixOneReceiverToGrid145
open RectangularH3
-- theorem six_one_residue_grid {b c : Nat} (hs : Strict 6 b c)
--   (hb : 27 ≤ b) (hc : L 6 b < c)
--   (he : deficit 6 b c = 2*b+1) : GridSpan 6 b c (expected 6 b c) := by
--   原チャートを物理ラベルに実現して supply。既存端点の仮定はそのまま。
```
正確な共通openと最終輸送の型は全ソースで確認。出口が成立したら FirstAxes の残差のこの枝へ渡す。

## 数学・前提の供給元

### paper/Integrated/Axes/PROOF.md

```markdown
# Master row 2: first axes \(4\le a\le 12\) after the fourth gap

This note is the exact dispatch of the **existing** fixed paper proof to row 2 of the strict official theorem. Assume throughout
\[
4\le a\le 12,\qquad a\le b<c<(a-1)(b-1),\qquad
L=a+b-2,\quad t=c-L\ge 5,\quad
R=\lceil abc/(L+c)\rceil,\quad E=ab-R=\lfloor abL/(L+c)\rfloor .
\]
The prior row already handled \(t\le 4\). The inclusive endpoint is not used. A positive exit below means that the stated paper theorem gives a nonzero minor of the **actual** critical tangent matrix, possibly via an auxiliary dominance argument. Numeric counts by themselves are not positive exits.

## Frozen references

Read all paths in this tab\le under `Friedland/Workstreams/RECT-H3` of the research repository at the named revision. Dag roots are the original complete H3 paper at **406860f29b06ae98dba887dbedf753496ea0803d**, `2026-12-16/complete-rectangular-h3/{PROOF,DEPENDENCIES}.md`, and the later original-argument audit at **27e4edff294658a3bf61af1cb7d04686439c14aa**.

| Label | Commit and directory/file |
|---|---|
| FOUR | `58927f725f961e631b70391e5c009c50cb93fe14`, `2026-12-15/four-row-interpolation-and-period-extension/EVEN_FOUR.md`; `2026-12-15/omitted-label-and-gale-displacement/odd-four.md` |
| Actual seams | `f94366e37d788993254a756b8daa7d86ddb8dfd0`, `2026-12-17/PaperProofFromH3-ActualSeams` |
| FOUR/FIVE audit | `27e4edff294658a3bf61af1cb7d04686439c14aa`, `2026-12-17/PaperProofFromH3-FourFive` |
| FIVE and POLES | `72f08c7bb48c600aeeb26a8b768d110bcc00f6b8`, `2026-12-16/five-rows-and-third-width` |
| SMALL, SIX_ONE, IC, REP | `460ee1606f18e241b197b20950df43c90e6314b1`, `2026-12-16/core-seam-and-repeated-eigenslot`: PROOF §4, SMALL_SEAM, SIX_ONE, INTEGER_CENTRED, REPEATED_EIGENSLOT. MIX is `2026-12-16/half-billion-and-middle-strips/MIXED_FIRST_INTERIOR.md` at the same revision. |
| SECOND, LOW_DIAGONAL | `1936ed53cae4b34c0c7621bc9674300a962f2525`, `2026-12-16/full-second-width-and-small-axis-closure` |
| SIX | `770ee67351d44ac9d36489d8f7579c205863e9e1`, `2026-12-16/six-row-closure` |
| SEVEN | `b505b83240697dd4a9fd9153709471ad18f56122`, `2026-12-16/seven-eight-closure` |
| THIRD and NINE_TEN/NINE_TWENTYFOUR | `86a6ee8426471beec4089b22aa4eda229bd8e4aa`, `2026-12-16/first-gap-and-widthfree-third` |
| TEN | `5c58829710602c07debca018ee104c7769434c83`, `2026-12-16/nine-ten-and-core-fans` |
| ELEVEN | `43bae3607abe7242e4c23cc53e7fd4f7fe8072a9`, `2026-12-16/eleven-hundred-and-fourth-gap` |
| TWELVE | `1660eff1a996e3ec08a68beabc19a621409667b0`, `2026-12-16/twelve-sixtyfive-and-seam-atlas` |

## A. Smallest axes

* **\(a=4\).** For even \(R\) apply FOUR's two-plane interpolation. For odd \(R=2m+1\) set \(D=m-b, d=D+2, k=b-D-1, \ell=c-m-1\). Since \(c>L\), the supplements have exactly the required long-third hypothesis. Use FOUR/FIVE audit's OddBalanced for \(k\ell-md\le0\), including the special square-pencil witness at \(D=0\); use Actual seams' Four/ODD-FOUR-PAIRED.md with the preceding tail supplement for \(k\ell-md>0\). These cases are disjoint, including equality in the balanced branch. The earlier even polynomial-bin interpolation is an input of both constructions, not a new numerical claim.
* **\(a=5\).** Apply SECOND/SMALL_SEAM first for \(E\le 2b\), then use the three disjoint width bands \(b\le 40, 41\le b<2600, b\ge 2600\). The first uses SMALL item 4 (not the narrower SMALL_SEAM conclusion) and FOUR/FIVE audit's NarrowFive; the original source reference was missing for \(E>2b,b\le 40\). The second is the live FIVE mixed/repeated proof with 26 chain endpoints (the three old dense endpoints have \(t=3\)), and the third uses the three actual LOW_DIAGONAL/MIX/REP strips of the WideFive and LowWideFive audit. On the last band, \(E>2b\) entails \(2t<L=b+3\): even the stronger \(5bL/(2L+t)\ge2b+1\) holds. The MIX end \(b/2-130\) is at least the REP start \(9b/20\) precisely because \(b\ge 2600\); REP reaches \(b-315\ge (b+3)/2\). Hence no parity, rounding or uncovered width survives.
* **\(a=6\).** Use SMALL for \(b\le 30\), SECOND and SIX_ONE for \(E\le 2b+1\). Thereafter \(b\ge 31,E\ge 2b+2\).
  * If \(c\ge 2b\), put \(s=c-2b\ge0\). Then
    \(E-2b=\lfloor 2b(8-s)/(3b+4+s)\rfloor\). For \(s\ge5\), this is at most 1, so \(0\le s\le 4\). At \(b\ge 4320\), IC's \(q=2\) has \(K=E/6\ge 1440=max(40a^2,6a(q+1)^2)\) and \(3K\ge b+1\), hence its actual lift applies. At \(31\le b<4320\), SIX_GATES §5 line 3 has 21,445 integer candidates and no unselected case. The accepted gates are IC, REP or divisibility with the same tested hypotheses, not a tensor-rank sample.
  * If \(c<2b, b\ge 2600\): LOW_DIAGONAL/MIX/REP reaches \(t=b-330\), with the small analytic or exact integer overlap furnished by LOW_DIAGONAL §4 / SIX_GATES §5 line 4 for \(2600\le b<2800\). SIX_GATES §4 covers \(t\ge b-330\), still with \(c<2b\). In particular it is not the earlier \(b\ge 60000\) seam with a weakened domain.
  * If \(c<2b, 31\le b<2600\): SIX_GATES §§1–3 and §5 line 2 select the sufficient gates on the below-2b enumeration. Of the broad 150 set aside, 50 have \(b\le 30\). The 45 with \(31\le b, t\le 20\) are in GAP's all-width small-gap result and the 55 with \(31\le b, t>20\) are checked members of the 97-triple ledger by check-lists.py, not inferred from its count. Restriction to \(t\ge 5\) only shrinks those inputs. GAP's local certificates lift using its own genuine cluster rule (203 tests, 195 distinct matrices); its two joint rows \((6,39,70; R=145)\) and \((6,42,76; R=157)\) remain live: rank 1929 and 2249 respectively in the normalized radial quotient before any collision. Their ranks are pinned in joint.log; they are not ambient matrix sizes or evidence for unrestricted \(t\).

## B. Seven and eight rows

Apply SECOND at \(E\le 2b\). Use these exact width cutoffs for the rest:

* **\(b\le 77\):** SEVEN/BAND plus seven.log/eight.log. The 9,054 maxima of the source partition all \(c>L,E>2b\) by fixed \((a,b,E)\). Direct enumeration confirms 3,937 and 5,117 maxima; after \(t\ge 5\), 3,656 and 4,838 are needed (4,549 and 6,297 input triples respectively). This count concerns this route as stated, not minimal dependencies under every possible overlapping theorem.
* **\(78\le b<600\):** First use the upper inputs FIVECORE at \(a=7, E\le (4-\sqrt2)b\), or POLES at \(a=8, E\le 3b\). This is where the first-axis-specific bounds matter: THIRD is not applied on \(a=7\). At \(t\ge b\), \(E/b\le aL/(2L+b)\), a decreasing function of \(b\) on this band, bounded by \(581/244<(4-\sqrt2)\) at \(a=7\) and \(672/246<3\) at \(a=8\), so the rest has \(t<b\). SEVEN_EIGHT §5's exact integer selector and EXTRA close that rest, without upgrading its count to a rank assertion. In the 36-entry EXTRA log, precisely \((7,78,88),(7,80,90)\) have \(t\ge 5\), both literal BAND certificates.
* **\(b\ge 600\):** At \(1\le t\le 3b/4\), SEVEN_EIGHT §§1–3 use genuine receiver rows with simultaneous nonempty opens, MIX up to \(.43b\) and REP from there. If \(t>3b/4\), use the upper inputs again, since the increasing function of \(L/b\) \(a(L/b)/(2(L/b)+3/4)\) is at most \(4235/1660<4-\sqrt2\) at \(a=7\) and \(4848/1662<3\) at \(a=8\). These rational comparisons use the respective \(L\)'s at \(b=600\); any integral endpoint already lies in the first band. The numerical upper bound merely chooses the cited geometric theorem.

## C. Nine and ten rows

Apply THIRD at \(E\le 3b\) (here \(a\ge 9\)); this is a sublemma for the active row, not a circular application of the later master row. Where \(E>3b\):

* **\(b\le 64\):** TEN/narrow's exact plateau selection, original lower-band predicates, actual normalized MIX/REP/SECTOR lifts, and 447 + 680 literal fixed-\(R\) endpoint witnesses in its nine.log and ten.log. Substituting \(t\ge 5\) leaves 434 + 673 entries relevant to this leaf (the chosen endpoint can be below the largest plateau endpoint only after a separately verified terminal run).
* **\(b\ge 65, c\ge 2L-5\):** TEN/FLANK9 and FLANK10. FLANK9 uses the genuine HIGHER construction and contact inequalities in the new domain, not the theorem's narrower \(E\le 3b\) statement. FLANK10 uses the actual five records and six after fresh-radial projection, proving movement survives at the same genuine quotient. The fixed POLES matrices are auxiliary inputs to this geometry, not samples of these infinite formats.
* **\(65\le b<600, c\le 2L-6\):** NINE_TEN for \(4t\le 3b\), and TEN/SEAM_9_10 for \(4t>3b\). The lower gate leaves exactly \((10,65,116),(10,67,119),(10,68,122)\), all live, and their three literal minors are in **THIRD's directory** ten.log, distinct from the 680 narrow TEN ten.log rows. Both halves use sufficient gates, with no extrapolation from these three ranks.
* **\(b\ge 600, c\le 2L-6\):** NINE_TWENTYFOUR up to \(4t\le 3b\), and TEN/SEAM_9_24 thereafter. Both hypotheses meet at integral equality. Do not use the finite NINE_TEN gates as a proof beyond their finite scope.

## D. Eleven rows

Apply THIRD at \(E\le 3b\); otherwise:

* At \(b\le 69\), ELEVEN §3's exact integer selector and the 912 BAND endpoints in eleven.log (909 after clipping to this row; widths 65–69 **included even on the upper flank**).
* At \(b\ge 70,c\ge 2L-5\), ELEVEN §§1–2 (18 fixed auxiliary ordered block tests for one actual eight-row core, then actual scalar-reserve lift). The source/target distinct-block condition preserves the common real product setup and does not add the diagonal condition in a distinct block, even of the same block size. The auxiliary rank gives a geometric dominance, not a finite-rank extrapolation.
* At \(70\le b\le 599,c\le 2L-6\), ELEVEN §3's middle finite selection applies. It checks 177,815 in the broader \(t\ge 3\) scope, with genuine MIX/REP/SECTOR gates, and the seven separate plain ladder/slot-load allocations. Only four of those allocations are live: \((b,c)=(78,92),(181,196),(183,198),(185,200)\), with slacks \(22,48,50,49\) respectively. A plain packet's projected span uses the genuine SECOND_GAP §1 ladder rows; an integer capacity alone would not suffice.
* At \(b\ge 600,c\le 2L-6\), NINE_TWENTYFOUR and SEAM_9_24 as for axes 9–10. In both lower-\(c\) bands, \(E>3b\) was automatic even before the THIRD exit, since \(E\ge\lfloor11b/3\rfloor>3b\).

## E. Twelve rows

Apply THIRD on \(E\le 3b\). Otherwise invoke:

1. FOUR_SLOTS on \(b\ge 62, c\ge 2L-5\), a common four-slot geometric lift, not the bounded \(b\le 64\) remainder. This includes \(b=62,63,64\) on the upper side.
2. For \(b\ge 65, c\le 2L-6\), NEAR12 if \(b\le 599\) (the checked split ladder plus actual local gates); NINE_TWENTYFOUR/SEAM_9_24 if \(b\ge 600\). Here \(L=b+10\), and \(5\le t\le L-6\) has \(b\) possibilities. All are strictly admissible and \(E\ge 4b>3b\) throughout, giving \(177,620\) inputs for NEAR12. Its accepted packet counts must be coupled with SPLIT_LADDER's genuine row and same-configuration arguments.
3. The exact complement is \(12\le b\le 64, t\ge 5, E>3b\) and \((b\le 61 \text{or} c\le 2L-6)\). Use TWELVE §§2–3's exact selector, audited allocation gates, and the 1,110 remaining BAND ranks in twelve.log. The \(b\ge 65\) theorem for \(a=13,\ldots,24\) is **not** used here: it is a later master row with further MARKED_ATLAS/NARROW_FANS cutoffs \(273/274\).

These integer cutoffs give an exhaustive, disjoint ledger after each stated earlier exit. No case is assigned \(c\) through a gap at \(2L-6,2L-5\), \(b=61,62\), \(64,65\), \(69,70\), \(77,78\), \(599,600\), or \(2599,2600\).

## F. Actual minors and the official marks-first conclusion

For a fixed \(a,b,E\) with \(R=ab-E\), the entire critical plateau in \(c\) follows from \(R-1<abc/(L+c)\le R\):
\[
\lfloor(R-1)L/(E+1)\rfloor+1 \le c\le \lfloor RL/E\rfloor.
\]
Intersect it with the strict domain and branch cutoffs. If a genuine rank test holds at \(c_0\) within a plateau, any surjective \(C(c_0)\to C(c)\), \(c\le c_0\), sends the **entire actual** tangent image onto the smaller space: the first two products project in their third factor, and the third velocity can be freely lifted. There is therefore a full minor at the smaller size, still with exactly \(R\) marks. No enlargement to a larger \(c\) or jump between plateaux is justified.

For a literal BAND certificate let \(W\subset(A\otimes B)^*\) be the annihilator of the \(R\) pair products, whose independence is checked. Third arms impose that a conormal tensor is \(T:C\to W\). First and second arms impose \(M_iT(z_i)=0\) for the true fixed-pair contractions \(M_i\). With \(z_i=e_i\) for the first \(c\) labels, write \(T(e_i)=K_i v_i\) using the computed kernel of \(M_i\). The remaining equations are exactly \(\sum_i z_{ji}M_jK_i v_i=0\); BAND's frontier elimination checks triviality of this whole kernel, not a collection of ranks of contact spaces. Each exact modulus check is thus at the level of the original tangent matrix, and the same integer factor coordinates supply a nonzero characteristic-zero minor. One never transfers an arbitrary modular kernel basis. The scope scan checks metadata for all cited endpoint logs and regenerates the two seven/eight small-width partitions. A separate C++ replay reruns the five live seven-row EXTRA and ten-row lower-interior witnesses, matching their exact pinned lines. It does not replay or replace the other already archived certificates.

For any route, the actual Jacobian columns are the three terms \(u_i\otimes y_i\otimes z_i\), \(x_i\otimes v_i\otimes z_i\), \(x_i\otimes y_i\otimes w_i\) at each label. Some \(abc\times abc\) minor is a nonzero polynomial over the integers, degree at most \(2abc\) in total, hence in each variable. Repeated univariate interpolation on \({0,\ldots,2abc}\) selects a single fixed common label tuple. The same matrix then solves the linear equation for **every** target tensor after choosing that tuple; this is stronger than choosing labels after a target.

**Audit boundary.** This is a theorem-level integration invoking the pinned proofs and their verified tests with explicit scopes. The exact index clipping and five live replays are newly checked; all cited geometric subproofs are not independently reproved in this note. No uncovered numerical cell was found in this dispatch. No new route, Lean run, or official acceptance is claimed.
```

### paper/original/core-seam-and-repeated-eigenslot/SIX_ONE.md

```markdown
# Six rows: closing the one-unit seam $E=2b+1$

**M.** For strict long-third rectangular H3 with $a=6$, $L=b+4<c<5(b-1)$, $R=\lceil6bc/(L+c)\rceil$ and $E=6b-R=2b+1$, the genuine critical tangent rank is $6bc$ and the prescribed bounded integer-grid witness exists if $b\ge27$. This proof uses no finite rank experiments.

Use the initial genuine radial limit and ordinary rows of G67-V/S §2 (2026-12-16/affine-fiber-and-split-global-ranks/SPLIT_GLOBAL.md), common-row normalization G49A (2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §1), and the original unaugmented normalized cubic-root theorem (2026-12-16/interior-switches-and-wide-diagonal). Only one donor's derivative rank needs to be prescribed at each receiver. In particular no common first row of the full maps is imposed at two distinct sources in one test.

## 1. Two full receivers and alternating packets

Since $E=\lfloor6bL/(L+c)\rfloor$, for $x=2L-c$ we have
$$
                 1\le\frac{2bx}{3L-x}<2 .
$$
Equivalently $3L/(2b+1)\le x<3L/(b+1)$, so $x=2,3$ at these widths. Thus $c=2b+5$ or $2b+6$, and $U=c-2b+1\in\{6,7\}$.

Use indices modulo six. At even indices choose $K_0,K_2,K_4$ as balanced integers summing to $b-1$, in any order. For each even $i$ set $K_{i+3}=K_i+1$. Put $M_i=b-K_i$. The $K$ sum is $2b+1$, the $M$ sum is $R$, and $M_i\ge K_g$ for all pairs. At $i$ use the two full targets $i+1,i+2$. The residual derivative count per label is
$$
 d_i=M_i-1-(K_{i+1}-1)-(K_{i+2}-1)
    = b+1-(K_i+K_{i+1}+K_{i+2})
    =\begin{cases}1&i\text{ even},\\0&i\text{ odd}.\end{cases}
$$
Indeed the sum in parentheses is $b$ for even starts and $b+1$ for odd starts. At each target $g$, its own labels and two full incoming groups remove $2b-1+d_{g-2}$ third slots. The remaining third length and number of exterior ordinary labels are
$$
              \ell_g=U-d_{g-2},\qquad N_g=2b-d_{g-2}.
$$

Write $b=3k+s$, $s=0,1,2$, $k\ge9$. Each even $i$ assigns $p_B$ of its labels to $B=i+4$ (even) and $p_A=M_i-p_B$ to $A=i+3$ (odd). Use
$$
 p_B=\begin{cases}
 2 & s=0,\ K_B=k,\\
 3 & s=2,\ K_B=k+1,\\
 0 & \text{otherwise}.
 \end{cases}
$$
Thus **at most one** source sends residual derivatives to any target. We check the exact slot budgets $N_g+p\ge K_g\ell_g$ with $p$ its assigned count.

* Even $B$ needs at most $6K_B-2b+1$ extra rows. For $s=0$ the even $K$ are $k-1,k,k$, so the need is at most one at a $k$, nonpositive otherwise. For $s=1$ they are all $k$ and the need is nonpositive. For $s=2$ they are $k,k,k+1$, so only a $k+1$ can have positive need, at most three.
* Odd $A$ needs at most $7(K_i+1)-2b$. For $s=0$ this is at most $k+7$, covered by $p_A\ge2k-2$. For $s=1$ this is $k+5$, covered by $p_A=2k+1$. For $s=2$ and $K_i=k$ this is $k+3$, covered by $p_A\ge2k-1$. Finally for $s=2$ and $K_i=k+1$, the unique high even index is $i$, not $B$, so $p_B=0$ and $p_A=2k+1\ge k+10$ as required.

## 2. Why these simultaneous receiver ranks are genuine

Take generic quotient maps $P_v:\mathbf C^b\to V_v$, $\dim V_v=K_v$, and ordered bases $\Psi_i$ of $U_i=\ker P_i$. Use the radial limit of G67-V/S. At a source, abbreviate its middle columns as $y_j$. In the genuine differences at evaluation $j$ use the same distinct full slopes $t_h$ at both full targets and velocities $\theta v_{h,g}$ at its partial targets. Dividing the difference indexed by $h\ne j$ by $t_h-t_j$ gives full components $P_{i+1}y_h,P_{i+2}y_h$. Modulo the corresponding ordinary lines of $j$ these have full required rank on an open, by the common-row witness below. Pick bases of that full pivot kernel and divide the remaining rows by $\theta$ as in G49A. At an even source this leaves one derivative per evaluation, at an odd source none. The coefficient kernel after the slope divisions depends on the middle data, not on the slopes.

At even sources separate nonempty assigned groups by taking $t_h=\lambda_G+\eta u_h$ for label $h$ in group $G=A,B$, with distinct general centres and within-group nodes. Take $v_{h,G}=\eta v_h$, all other partial velocities zero there. Let $\eta$ tend to zero after the preceding limits. The normalized divided differences between groups vanish, and each derivative is supported only at its assigned target. The unscaled ordinary rows at all exterior targets remain. This is the slope collision of SECTOR §1 after the genuine **two**-full-target normalization; no proportionality kernel was assumed independent of the omitted label.

Fix a target $g$ with a nonempty assigned cluster of $p$ labels from source $i$. Specialize its two full quotient maps on $U_i$ to have first row $\mathbf1$ in the chosen basis, and all other rows independent together with it. Their common kernel is a line $W$ in the ones kernel, which can be chosen freely, supported on the $p$ assigned coordinates. This is possible because $d_i=1$; $p\ge2$ ensures a nonzero such line. The corresponding normalized kernel at every label $j$ is $W$ with that entry omitted: proportionality to the $j$th full vectors forces the same factor in the two maps by their common row, and subtraction of that multiple of the mark gives the assertion. A coordinate vector is never in $W$. The analogous specialization with zero common kernel gives the odd-source full pivots. All these pivot tests separately are nonempty opens of the original common parameter family.

At this single recipient the projected $Y_h=P_g y_h$ for source $i$ are free, since $P_g$ is distinct from its own and both full maps. The isolated cluster therefore gives precisely the ordinary and original G49A tests
$$
 Y_j\otimes z_j,\qquad
 \left(\sum_{h\in G}w_h\,\frac{v_h-v_j}{u_h-u_j}Y_h\right)\otimes z_j,
               \qquad w\in W,
$$
with arbitrary diagonal completion by the ordinary and free projected third vectors. At an odd target $p=p_A\ge2k-2\ge K_g+3$ since $K_g\le k+2$. Apply the original normalized cubic-root theorem with $M=p$, all labels selected, $d=1$. At an even target $p=2$ or $3$, $\ell_g\ge5$; take independent third vectors and linear velocity. The derivative then has middle vector $\sum w_hY_h$ modulo the ordinary, independent of each individual $Y_j$ for generic $Y$ and a sum-zero line with all entries nonzero. Thus in both cases the rank is $\min(2p,K_g\ell_g)$.

The remaining ordinary columns of this source are free of that specialized test, because $W$ is supported in the cluster. They increase rank one by one up to saturation with their free third marks. This gives a nonzero minor involving only this source's rows. Perturb into the open where $P_g|_{U_u}$ is onto for every other exterior source $u$, possible by $M_u\ge K_g$ and genericity of the independent maps. Those other sources contribute ordinary rows only here. Their ordered bases have not been used by the preceding minor, even if their **maps** were used: each projected list can be any general surjective matrix, by changing its basis inside the fixed kernel. The exterior third marks are independently free modulo the removed own and full-incoming third space. Thus these additional arbitrary ordinary products complete the rank by the exact budget in §1. With no active source the same argument uses only ordinary products.

All these single-receiver witnesses imply nonempty rank opens after the limits in the common irreducible family of maps, ordered bases, slopes, velocities and third marks. Intersect them and the full-pivot opens. The limiting row supports are disjoint across targets, so the full rank lifts through the three limits to an actual tangent minor. Its integer coefficients and degree at most $2abc$ give the H3 grid witness by coordinatewise interpolation.

**O.** This lemma does not assert the cases $b<27$ or other values of $E$.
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
SixOneClusterCommonLift141
SixOneEpsLift145
SixOnePivotCofactor140
SixOnePivotChart140
SixOneCommonCandidate140
SixOneGenuineArms142
Coverage
GridBase
Target
SixOneActualGrid143
SixOneReceiverToGrid145
SixOneCommonSurj140
```

### Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-ActualGates/Checked/SixOneClusterCommonLift141.lean

モジュール: `SixOneClusterCommonLift141`。復元先: `src/SixOneClusterCommonLift141.lean`。SHA-256: `6d25e9b991fa0df3341d1437a103ebfe54265c3eb73e90dbc8dfbbdcc30c2a9a`。

```lean
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Lifting all receiver matrices from the same nonzero-denominator
polynomial limit to the same nonzero slope parameter. This is an exact
finite minor argument over an infinite field, not an appeal to numerics. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix Polynomial
noncomputable section
variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]

theorem cluster_limit_surj_open (M : Matrix I J (Polynomial F))
    (h0 : Function.Surjective (M.map (evalRingHom 0)).mulVec) :
    ∃ Q : Polynomial F,Q.eval 0=1 ∧
      ∀ η : F,Q.eval η≠0 → Function.Surjective (M.map (evalRingHom η)).mulVec := by
  classical
  let A := M.map (evalRingHom 0)
  choose v hv using fun i : I => h0 (Pi.single i 1)
  let B : Matrix J I F := Matrix.of fun j i => v i j
  have hab : A*B=1 := by
    ext i j
    have h := congrFun (hv j) i
    simpa [A,B,Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm] using h
  let Q := (M*B.map (C : F →+* Polynomial F)).det
  have eQ (η : F) : Q.eval η=((M.map (evalRingHom η))*B).det := by
    have hB : (B.map (C : F →+* Polynomial F)).map (evalRingHom η)=B := by ext; simp
    change (evalRingHom η) (M*B.map (C : F →+* Polynomial F)).det=_
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hB]
  refine ⟨Q,?_,?_⟩
  · rw [eQ]
    change (A*B).det=1
    rw [hab,Matrix.det_one]
  · intro η hη
    have hdet : ((M.map (evalRingHom η))*B).det≠0 := eQ η ▸ hη
    have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
    intro y
    obtain ⟨z,hz⟩ := hsurj y
    exact ⟨B.mulVec z,(Matrix.mulVec_mulVec z _ B).trans hz⟩

variable [Infinite F]

theorem common_cluster_lift {G : Type*} [Fintype G]
    {Rows Cols : G → Type*} [∀ g,Fintype (Rows g)] [∀ g,Fintype (Cols g)]
    (M : ∀ g, Matrix (Rows g) (Cols g) (Polynomial F))
    (h0 : ∀ g,Function.Surjective ((M g).map (evalRingHom 0)).mulVec)
    (D : Polynomial F) (hD : D.eval 0≠0) :
    ∃ η : F,η≠0 ∧ D.eval η≠0 ∧
      ∀ g,Function.Surjective ((M g).map (evalRingHom η)).mulVec := by
  classical
  choose Q hQ hopen using fun g => cluster_limit_surj_open (M g) (h0 g)
  have hD' : D≠0 := by intro h; exact hD (by simp [h])
  have hQ' (g : G) : Q g≠0 := by
    intro h
    have hh := hQ g
    rw [h,eval_zero] at hh
    exact zero_ne_one hh
  let P := X * D * (∏ g,Q g)
  have hP : P≠0 := mul_ne_zero (mul_ne_zero X_ne_zero hD')
    (Finset.prod_ne_zero_iff.mpr fun g _ => hQ' g)
  have hex : ∃ η : F,P.eval η≠0 := by
    by_contra! he
    exact hP (Polynomial.zero_of_eval_zero P he)
  obtain ⟨η,hη⟩ := hex
  have hev : η*D.eval η*(∏ g,(Q g).eval η)≠0 := by simpa [P,eval_mul,eval_prod] using hη
  obtain ⟨hηD,hq⟩ := mul_ne_zero_iff.mp hev
  obtain ⟨hne,hd⟩ := mul_ne_zero_iff.mp hηD
  exact ⟨η,hne,hd,fun g => hopen g η (Finset.prod_ne_zero_iff.mp hq g (Finset.mem_univ g))⟩

#print axioms cluster_limit_surj_open
#print axioms common_cluster_lift
end
end RectangularH3.FirstAxes.SixOne
```


### Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-Reuse146/Checked/SixOneEpsLift145.lean

モジュール: `SixOneEpsLift145`。復元先: `src/SixOneEpsLift145.lean`。SHA-256: `101921f6677943a4d9195983ed817dc06f3032c711d1a04326f12fc496b81945`。

```lean
import SixOneClusterCommonLift141
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Lift ε after the common cluster parameter. A derivative column is
an actual weighted combination of the affine pivot columns, minus an
actual ordinary correction, divided by ε. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {F K I J D : Type*} [Field F] [Fintype I] [Fintype J] [Fintype D]

def epsActual (O : Matrix K I F) (B P : Matrix K J F) (ε : F) :
    Matrix K (I ⊕ J) F := Matrix.fromCols O (B + ε • P)

def epsCandidate (O : Matrix K I F) (B P : Matrix K J F) (W : Matrix J D F) :
    Matrix K (I ⊕ J ⊕ D) (Polynomial F) :=
  Matrix.fromCols (O.map (C : F →+* Polynomial F))
    (Matrix.fromCols (B.map (C : F →+* Polynomial F) + (X : Polynomial F) • P.map (C : F →+* Polynomial F))
      ((P*W).map (C : F →+* Polynomial F)))

omit [Fintype I] [Fintype D] in
theorem epsCandidate_eval (O : Matrix K I F) (B P : Matrix K J F)
    (W : Matrix J D F) (ε : F) :
    (epsCandidate O B P W).map (evalRingHom ε) =
      Matrix.fromCols O (Matrix.fromCols (B+ε • P) (P*W)) := by
  ext i j
  rcases j with j|j|j
  · exact eval_C
  · change (C (B i j)+X*C (P i j)).eval ε=B i j+ε*P i j
    rw [eval_add,eval_C,eval_mul,eval_X,eval_C]
  · exact eval_C

theorem epsCandidate_zero_surj
    {V : Type*} [AddCommGroup V] [Module F V]
    (Q : (K→F) →ₗ[F] V)
    (O : Matrix K I F) (B P : Matrix K J F) (W : Matrix J D F)
    (hker : ∀ x : K→F,Q x=0 → ∃ y,(epsActual O B P 0).mulVec y=x)
    (hproj : Function.Surjective (fun t => Q ((Matrix.fromCols O (P*W)).mulVec t))) :
    Function.Surjective ((epsCandidate O B P W).map (evalRingHom 0)).mulVec := by
  intro x
  obtain ⟨t,ht⟩ := hproj (Q x)
  let o := t ∘ Sum.inl
  let d := t ∘ Sum.inr
  have hd : Q (O.mulVec o+(P*W).mulVec d)=Q x := by
    change Q ((Matrix.fromCols O (P*W)).mulVec t)=Q x at ht
    rwa [Matrix.fromCols_mulVec] at ht
  have hzero : Q (x-(O.mulVec o+(P*W).mulVec d))=0 := by
    rw [map_sub,hd,sub_self]
  obtain ⟨y,hy⟩ := hker _ hzero
  rw [epsCandidate_eval]
  refine ⟨Sum.elim ((y ∘ Sum.inl)+o) (Sum.elim (y ∘ Sum.inr) d),?_⟩
  rw [Matrix.fromCols_mulVec_sumElim,Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_add]
  have hy' : O.mulVec (y ∘ Sum.inl)+(B+(0:F) • P).mulVec (y ∘ Sum.inr) =
      x-(O.mulVec o+(P*W).mulVec d) := by
    simpa only [epsActual,Matrix.fromCols_mulVec] using hy
  calc
    _ = (O.mulVec (y ∘ Sum.inl)+(B+(0:F) • P).mulVec (y ∘ Sum.inr))+
          (O.mulVec o+(P*W).mulVec d) := by ac_rfl
    _ = x := by rw [hy',sub_add_cancel]

/-- The affine candidate has the same image as the actual bank at every
nonzero ε, provided each weighted full component has an ordinary
correction in the same fixed family. -/
theorem epsCandidate_to_actual (O : Matrix K I F) (B P : Matrix K J F)
    (W : Matrix J D F) (R : Matrix I D F) (hR : O*R=B*W)
    {ε : F} (he : ε≠0)
    (hfull : Function.Surjective ((epsCandidate O B P W).map (evalRingHom ε)).mulVec) :
    Function.Surjective (epsActual O B P ε).mulVec := by
  intro x
  rw [epsCandidate_eval] at hfull
  obtain ⟨y,hy⟩ := hfull x
  rw [Matrix.fromCols_mulVec,Matrix.fromCols_mulVec] at hy
  let o (i : I) := y (Sum.inl i)
  let b (j : J) := y (Sum.inr (Sum.inl j))
  let d (j : D) := y (Sum.inr (Sum.inr j))
  let u := Sum.elim (o-ε⁻¹ • R.mulVec d) (b+ε⁻¹ • W.mulVec d)
  have hBW : B.mulVec (W.mulVec d)=O.mulVec (R.mulVec d) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hR]
  have hrow :
      (B+ε • P).mulVec (ε⁻¹ • W.mulVec d) =
        ε⁻¹ • O.mulVec (R.mulVec d)+(P*W).mulVec d := by
    rw [Matrix.mulVec_smul,Matrix.add_mulVec,Matrix.smul_mulVec,smul_add,hBW,
      smul_smul,inv_mul_cancel₀ he,one_smul]
    congr 1
    exact Matrix.mulVec_mulVec d P W
  refine ⟨u,?_⟩
  rw [epsActual,Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_sub,Matrix.mulVec_smul,
    Matrix.mulVec_add,hrow]
  have hc :
      O.mulVec o-ε⁻¹ • O.mulVec (R.mulVec d) +
        ((B+ε • P).mulVec b+(ε⁻¹ • O.mulVec (R.mulVec d)+(P*W).mulVec d)) =
      O.mulVec o+((B+ε • P).mulVec b+(P*W).mulVec d) := by abel
  rw [hc]
  exact hy

variable [Infinite F] [Fintype K]

/-- Genuine ε-lift from (i) coverage of the removed third subspace by
ordinary plus full pivot columns and (ii) the common residual receiver
surjection. The output is the actual middle-quotient bank. -/
theorem eps_lift_from_common_receivers
    {V : Type*} [AddCommGroup V] [Module F V]
    (Q : (K→F) →ₗ[F] V)
    (O : Matrix K I F) (B P : Matrix K J F) (W : Matrix J D F)
    (R : Matrix I D F) (hR : O*R=B*W)
    (hker : ∀ x : K→F,Q x=0 → ∃ y,(epsActual O B P 0).mulVec y=x)
    (hproj : Function.Surjective (fun t => Q ((Matrix.fromCols O (P*W)).mulVec t))) :
    ∃ ε : F,ε≠0 ∧ Function.Surjective (epsActual O B P ε).mulVec := by
  let Cands : Unit → Matrix K (I ⊕ J ⊕ D) (Polynomial F) :=
    fun _ => epsCandidate O B P W
  have h0 : ∀ t : Unit,Function.Surjective ((Cands t).map (evalRingHom 0)).mulVec :=
    fun _ => epsCandidate_zero_surj Q O B P W hker hproj
  obtain ⟨ε,he,_,hh⟩ := common_cluster_lift Cands h0 1 (by simp)
  exact ⟨ε,he,epsCandidate_to_actual O B P W R hR he (hh ())⟩

#print axioms epsCandidate_zero_surj
#print axioms epsCandidate_to_actual
#print axioms eps_lift_from_common_receivers
end
end RectangularH3.FirstAxes.SixOne
```


### Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-FieldAuditAndSections/Checked/SixOnePivotCofactor140.lean

モジュール: `SixOnePivotCofactor140`。復元先: `src/SixOnePivotCofactor140.lean`。SHA-256: `e29d9fa763b1c10386db981a0eae595733410f34a78bb5a20c02a31210a0fc5d`。

```lean
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! A single polynomial right-kernel vector for each actual omitted-label
full pivot. This is a chart-free formula in the entries of that pivot. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F] {n : ℕ}

def prependPivot (x : Fin (n+1) → R) (A : Matrix (Fin n) (Fin (n+1)) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Fin.cons x A

def pivotCofactor (A : Matrix (Fin n) (Fin (n+1)) R) (j : Fin (n+1)) : R :=
  (-1)^j.val * (A.submatrix id j.succAbove).det

theorem prependPivot_det (x : Fin (n+1) → R) (A : Matrix (Fin n) (Fin (n+1)) R) :
    (prependPivot x A).det=x ⬝ᵥ pivotCofactor A := by
  rw [Matrix.det_succ_row_zero]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  have h : (prependPivot x A).submatrix Fin.succ j.succAbove =
      A.submatrix id j.succAbove := by ext; rfl
  rw [h]
  change (-1)^j.val*x j*(A.submatrix id j.succAbove).det =
    x j*((-1)^j.val*(A.submatrix id j.succAbove).det)
  ring

theorem pivotCofactor_in_ker (A : Matrix (Fin n) (Fin (n+1)) R) :
    A.mulVec (pivotCofactor A)=0 := by
  funext i
  change A i ⬝ᵥ pivotCofactor A=0
  rw [← prependPivot_det]
  apply Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
  rfl

theorem pivotCofactor_map (A : Matrix (Fin n) (Fin (n+1)) R) (φ : R →+* S) :
    pivotCofactor (A.map φ)=φ ∘ pivotCofactor A := by
  funext j
  change (-1: S)^j.val * ((A.map φ).submatrix id j.succAbove).det=
    φ ((-1)^j.val * (A.submatrix id j.succAbove).det)
  rw [map_mul,map_pow,map_neg,map_one,RingHom.map_det,RingHom.mapMatrix_apply]
  rfl

theorem prependPivot_full (A : Matrix (Fin n) (Fin (n+1)) F)
    (hA : LinearIndependent F (fun i => A i)) :
    ∃ x, (prependPivot x A).det≠0 := by
  obtain ⟨x,hx⟩ := exists_linearIndependent_cons_of_lt_finrank hA
    (by simp)
  refine ⟨x,?_⟩
  have hv : IsUnit (prependPivot x A) := Matrix.vecMul_injective_iff_isUnit.mp
    (Matrix.vecMul_injective_iff.mpr hx)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hv).ne_zero

theorem pivotCofactor_spans (A : Matrix (Fin n) (Fin (n+1)) F)
    (hA : LinearIndependent F (fun i => A i)) :
    pivotCofactor A≠0 ∧
      ∀ v, A.mulVec v=0 ↔ ∃ c : F,v=c • pivotCofactor A := by
  obtain ⟨x,hx⟩ := prependPivot_full A hA
  have hb : Function.Injective (prependPivot x A).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hx.isUnit)
  rw [prependPivot_det] at hx
  constructor
  · intro hc
    rw [hc,dotProduct_zero] at hx
    exact hx rfl
  · intro v
    constructor
    · intro hv
      let c := (x ⬝ᵥ v)/(x ⬝ᵥ pivotCofactor A)
      have hc : c*(x ⬝ᵥ pivotCofactor A)=x ⬝ᵥ v := div_mul_cancel₀ _ hx
      refine ⟨c,hb (funext fun i => ?_)⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · change x ⬝ᵥ v=x ⬝ᵥ (c • pivotCofactor A)
        rw [dotProduct_smul,smul_eq_mul,hc]
      · change A j ⬝ᵥ v=A j ⬝ᵥ (c • pivotCofactor A)
        have h₀ : A j ⬝ᵥ v=0 := congrFun hv j
        have h₁ : A j ⬝ᵥ pivotCofactor A=0 := congrFun (pivotCofactor_in_ker A) j
        rw [dotProduct_smul,h₀,h₁,smul_zero]
    · rintro ⟨c,rfl⟩
      rw [Matrix.mulVec_smul,pivotCofactor_in_ker,smul_zero]

#print axioms pivotCofactor_in_ker
#print axioms pivotCofactor_map
#print axioms pivotCofactor_spans
end
end RectangularH3.FirstAxes.SixOne
```


### Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-FieldAuditAndSections/Checked/SixOnePivotChart140.lean

モジュール: `SixOnePivotChart140`。復元先: `src/SixOnePivotChart140.lean`。SHA-256: `46b852e1aab8be4373a8f7f99edb1d91bfdd16636daf2462550c30a633766a6d`。

```lean
import SixOnePivotCofactor140

/-! The actual omitted-label projection on two receiving quotient
line-complements, with common denominator clearing for the partial bus. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]
variable {n k l : ℕ} {J : Type*}

def linePivot (x y : Fin (k+1) → R) (a : Fin k) :=
  x 0*y a.succ-x a.succ*y 0

theorem linePivot_zero_iff (x y : Fin (k+1) → F) (hx : x 0≠0) :
    (∀ a,linePivot x y a=0) ↔ ∃ c : F,y=c • x := by
  constructor
  · intro h
    let c := y 0/x 0
    have hc : c*x 0=y 0 := div_mul_cancel₀ _ hx
    refine ⟨c,funext fun j => ?_⟩
    refine Fin.cases hc.symm (fun a => ?_) j
    change y a.succ=c*x a.succ
    have he := sub_eq_zero.mp (h a)
    apply (mul_left_cancel₀ hx)
    calc
      x 0*y a.succ = x a.succ*y 0 := he
      _ = x 0*(c*x a.succ) := by rw [← hc]; ring
  · rintro ⟨c,rfl⟩ a
    simp only [linePivot,Pi.smul_apply,smul_eq_mul]
    ring

def pivotChart (U : J → Fin (k+1) → R) (V : J → Fin (l+1) → R)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l) :
    Matrix (Fin n) (Fin (n+1)) R :=
  Matrix.of fun r j =>
    (E r).elim (fun a => linePivot (U i) (U (labels j)) a)
      (fun b => linePivot (V i) (V (labels j)) b)

def linearTarget (U : J → Fin (k+1) → R) (labels : Fin (n+1) → J)
    (w : Fin (n+1) → R) (a : Fin (k+1)) :=
  ∑ j,w j*U (labels j) a

theorem linePivot_linearTarget (U : J → Fin (k+1) → R)
    (i : J) (labels : Fin (n+1) → J) (w : Fin (n+1) → R) (a : Fin k) :
    linePivot (U i) (linearTarget U labels w) a =
      ∑ j,linePivot (U i) (U (labels j)) a*w j := by
  simp only [linePivot,linearTarget,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pivotChart_rows (U : J → Fin (k+1) → F) (V : J → Fin (l+1) → F)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (w : Fin (n+1) → F) :
    (pivotChart U V i labels E).mulVec w=0 ↔
      (∀ a,linePivot (U i) (linearTarget U labels w) a=0) ∧
      (∀ b,linePivot (V i) (linearTarget V labels w) b=0) := by
  have h (r : Fin n) :
      (pivotChart U V i labels E).mulVec w r =
        (E r).elim (linePivot (U i) (linearTarget U labels w))
          (linePivot (V i) (linearTarget V labels w)) := by
    simp only [Matrix.mulVec,dotProduct,pivotChart,Matrix.of_apply]
    cases hh : E r with
    | inl a => exact (linePivot_linearTarget U i labels w a).symm
    | inr b => exact (linePivot_linearTarget V i labels w b).symm
  constructor
  · intro hz
    refine ⟨fun a => ?_,fun b => ?_⟩
    · simpa only [Equiv.apply_symm_apply,Sum.elim_inl,Pi.zero_apply] using
        (h (E.symm (Sum.inl a))).symm.trans (congrFun hz _)
    · simpa only [Equiv.apply_symm_apply,Sum.elim_inr,Pi.zero_apply] using
        (h (E.symm (Sum.inr b))).symm.trans (congrFun hz _)
  · rintro ⟨ha,hb⟩
    funext r
    rw [h]
    cases E r with
    | inl a => exact ha a
    | inr b => exact hb b

theorem pivotChart_kernel_iff (U : J → Fin (k+1) → F) (V : J → Fin (l+1) → F)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (hU : U i 0≠0) (hV : V i 0≠0) (w : Fin (n+1) → F) :
    (pivotChart U V i labels E).mulVec w=0 ↔
      (∃ c : F,linearTarget U labels w=c • U i) ∧
      (∃ c : F,linearTarget V labels w=c • V i) := by
  rw [pivotChart_rows,linePivot_zero_iff _ _ hU,linePivot_zero_iff _ _ hV]

theorem pivotChart_map (U : J → Fin (k+1) → R) (V : J → Fin (l+1) → R)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l) (φ : R →+* S) :
    (pivotChart U V i labels E).map φ =
      pivotChart (fun j => φ ∘ U j) (fun j => φ ∘ V j) i labels E := by
  ext r j
  simp only [pivotChart,Matrix.map_apply,Matrix.of_apply]
  cases E r <;> simp [linePivot]

/-- Clear all slope denominators via products omitting one factor. This
formula uses the same weights for every receiving block. -/
def clearPivotPartial {d : ℕ} (s w v : Fin (n+1) → R) (v₀ : R)
    (Y : Fin (n+1) → Fin d → R) (a : Fin d) :=
  ∑ j,w j * (∏ h ∈ Finset.univ.erase j,s h) * (v j-v₀) * Y j a

theorem clearPivotPartial_eq {d : ℕ} (s w v : Fin (n+1) → F) (v₀ : F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) (hs : ∀ j,s j≠0) :
    clearPivotPartial s w v v₀ Y a =
      (∏ j,s j)*(∑ j,(w j/s j)*(v j-v₀)*Y j a) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  field_simp [hs j]

theorem clearPivotPartial_map {d : ℕ} (s w v : Fin (n+1) → R) (v₀ : R)
    (Y : Fin (n+1) → Fin d → R) (a : Fin d) (φ : R →+* S) :
    φ (clearPivotPartial s w v v₀ Y a) =
      clearPivotPartial (φ ∘ s) (φ ∘ w) (φ ∘ v) (φ v₀) (fun j => φ ∘ Y j) a := by
  simp [clearPivotPartial]

#print axioms linePivot_zero_iff
#print axioms pivotChart_kernel_iff
#print axioms pivotChart_map
#print axioms clearPivotPartial_eq
#print axioms clearPivotPartial_map
end
end RectangularH3.FirstAxes.SixOne
```


### Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-FieldAuditAndSections/Checked/SixOneCommonCandidate140.lean

モジュール: `SixOneCommonCandidate140`。復元先: `src/SixOneCommonCandidate140.lean`。SHA-256: `7f3cbc3663a864ca344f14f53873d474a78eaa93916e849c75485db508b7c75d`。

```lean
import SixOnePivotChart140

/-! Same algebraic representative for the actual one-dimensional normalized
row at every specialization, irrespective of the particular local common-row
witness used to show one receiver is full rank. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]
variable {n k l d : ℕ} {J : Type*}

def candidatePartial (U : J → Fin (k+1) → R) (V : J → Fin (l+1) → R)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (s v : Fin (n+1) → R) (v₀ : R) (Y : Fin (n+1) → Fin d → R) (a : Fin d) :=
  clearPivotPartial s (pivotCofactor (pivotChart U V i labels E)) v v₀ Y a

theorem candidatePartial_map (U : J → Fin (k+1) → R) (V : J → Fin (l+1) → R)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (s v : Fin (n+1) → R) (v₀ : R) (Y : Fin (n+1) → Fin d → R) (a : Fin d)
    (φ : R →+* S) :
    φ (candidatePartial U V i labels E s v v₀ Y a) =
      candidatePartial (fun j => φ ∘ U j) (fun j => φ ∘ V j) i labels E
        (φ ∘ s) (φ ∘ v) (φ v₀) (fun j => φ ∘ Y j) a := by
  unfold candidatePartial
  rw [clearPivotPartial_map,← pivotChart_map, pivotCofactor_map]

def literalPartial (s w v : Fin (n+1) → F) (v₀ : F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) :=
  ∑ j,(w j/s j)*(v j-v₀)*Y j a

theorem literalPartial_smul (s w v : Fin (n+1) → F) (v₀ : F)
    (Y : Fin (n+1) → Fin d → F) (c : F) (a : Fin d) :
    literalPartial s (c • w) v v₀ Y a = c*literalPartial s w v v₀ Y a := by
  unfold literalPartial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

/-- In every receiver block, the universal cofactor representative is the
same nonzero multiple of the *actual* normalized row from any nonzero
local pivot-kernel certificate. The scalar is shared across the whole bus. -/
theorem candidatePartial_common_smul (U : J → Fin (k+1) → F) (V : J → Fin (l+1) → F)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (hU : U i 0≠0) (hV : V i 0≠0)
    (hA : LinearIndependent F (fun r => (pivotChart U V i labels E) r))
    (s w : Fin (n+1) → F) (hs : ∀ j,s j≠0) (hw : w≠0)
    (hP : (∃ c : F,linearTarget U labels w=c • U i) ∧
      (∃ c : F,linearTarget V labels w=c • V i)) :
    ∃ C : F,C≠0 ∧ ∀ d (v : Fin (n+1) → F) (v₀ : F)
      (Y : Fin (n+1) → Fin d → F) (a : Fin d),
      candidatePartial U V i labels E s v v₀ Y a=C*literalPartial s w v v₀ Y a := by
  let A := pivotChart U V i labels E
  obtain ⟨_,hspan⟩ := pivotCofactor_spans A hA
  obtain ⟨c,hc⟩ := (hspan w).mp ((pivotChart_kernel_iff U V i labels E hU hV w).mpr hP)
  have hcn : c≠0 := by rintro rfl; simp [hw] at hc
  have hcof : pivotCofactor A=c⁻¹ • w := by rw [hc,smul_smul,inv_mul_cancel₀ hcn,one_smul]
  have hD : (∏ j,s j)≠0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs j
  refine ⟨(∏ j,s j)*c⁻¹,mul_ne_zero hD (inv_ne_zero hcn),?_⟩
  intro d v v₀ Y a
  unfold candidatePartial
  rw [clearPivotPartial_eq _ _ _ _ _ _ hs]
  change (∏ j,s j)*literalPartial s (pivotCofactor A) v v₀ Y a =
    (∏ j,s j)*c⁻¹*literalPartial s w v v₀ Y a
  rw [hcof,literalPartial_smul,mul_assoc]

#print axioms candidatePartial_map
#print axioms candidatePartial_common_smul
end
end RectangularH3.FirstAxes.SixOne
```


### Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-ActualGates/Implementation/Draft/Additional/SixOneGenuineArms142.lean

モジュール: `SixOneGenuineArms142`。復元先: `src/SixOneGenuineArms142.lean`。SHA-256: `567da66ddf167a722c6a061cb3fa5292b2d8666e90416c3a5df4e75be7945481`。

```lean
import SixOneCommonCandidate140
import Mathlib.LinearAlgebra.Span.Basic

/-! Literal B/C arms at the same radial source and honest cancellation of
the two full-target ordinary directions during the partial ε scaling. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators
open Submodule
noncomputable section
variable {F : Type*} [Field F] {A B C L J : Type*}

abbrev TensorCoords (F A B C : Type*) := A×B×C → F

def simpleTensor (x : A → F) (y : B → F) (z : C → F) : TensorCoords F A B C :=
  fun ijk => x ijk.1 * y ijk.2.1 * z ijk.2.2

def trueTangentSpan (x : L → A → F) (y : L → B → F) (z : L → C → F) :
    Submodule F (TensorCoords F A B C) :=
  span F {r | (∃ i a,r=simpleTensor a (y i) (z i)) ∨
    (∃ i b,r=simpleTensor (x i) b (z i)) ∨ (∃ i c,r=simpleTensor (x i) (y i) c)}

def radialFactor (base v : A → F) (δ : F) : A → F := base+δ • v

theorem radial_BC_difference (base : A → F) (vᵢ vⱼ : A → F)
    (yj : B → F) (zi : C → F) (δ : F) :
    simpleTensor (radialFactor base vⱼ δ) yj zi -
      simpleTensor (radialFactor base vᵢ δ) yj zi =
        δ • simpleTensor (vⱼ-vᵢ) yj zi := by
  funext p
  simp only [simpleTensor,radialFactor,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The genuine radial row is in the actual tangent span for δ≠0: it is
the difference of the C-arm at j and the B-arm at i, divided by δ. -/
theorem radial_BC_member (base v : L → A → F) (y : L → B → F) (z : L → C → F)
    (i j : L) (hb : base j=base i) {δ : F} (hδ : δ≠0) :
    simpleTensor (v j-v i) (y j) (z i) ∈
      trueTangentSpan (fun l => radialFactor (base l) (v l) δ) y z := by
  let W := trueTangentSpan (fun l => radialFactor (base l) (v l) δ) y z
  have hC : simpleTensor (radialFactor (base j) (v j) δ) (y j) (z i) ∈ W :=
    Submodule.subset_span (Or.inr (Or.inr ⟨j,z i,rfl⟩))
  have hB : simpleTensor (radialFactor (base i) (v i) δ) (y j) (z i) ∈ W :=
    Submodule.subset_span (Or.inr (Or.inl ⟨i,y j,rfl⟩))
  have hm := W.sub_mem hC hB
  rw [hb,radial_BC_difference] at hm
  have h' := W.smul_mem δ⁻¹ hm
  rwa [smul_smul,inv_mul_cancel₀ hδ,one_smul] at h'

variable {n d k l : ℕ}

def weightedFull (s w : Fin (n+1) → F) (Y : Fin (n+1) → Fin k → F) (a : Fin k) :=
  ∑ j,(w j/s j)*(s j*Y j a)

def weightedPartialEps (s w v : Fin (n+1) → F) (v₀ ε : F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) :=
  ∑ j,(w j/s j)*(ε*v j-ε*v₀)*Y j a

theorem weightedFull_exact (s w : Fin (n+1) → F) (hs : ∀ j,s j≠0)
    (U : J → Fin (k+1) → F) (labels : Fin (n+1) → J) :
    weightedFull s w (U ∘ labels)=linearTarget U labels w := by
  funext a
  unfold weightedFull linearTarget
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,div_mul_cancel₀ _ (hs j)]
  rfl

theorem weightedPartialEps_exact (s w v : Fin (n+1) → F) (v₀ ε : F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) :
    weightedPartialEps s w v v₀ ε Y a=ε*literalPartial s w v v₀ Y a := by
  unfold weightedPartialEps literalPartial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For the actual chart kernel, the two full components of the weighted
genuine differences are exactly ordinary multiples; removing them leaves
just the scaled literal partial row. No common-ones specialization is
used in the identity. -/
theorem true_full_partial_normalization
    (U : J → Fin (k+1) → F) (V : J → Fin (l+1) → F) (i : J)
    (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (hU : U i 0≠0) (hV : V i 0≠0)
    (s w v : Fin (n+1) → F) (hs : ∀ j,s j≠0)
    (hw : (pivotChart U V i labels E).mulVec w=0)
    (v₀ ε : F) (Y : Fin (n+1) → Fin d → F) :
    ∃ c₀ c₁ : F,
      weightedFull s w (U ∘ labels)-c₀ • U i=0 ∧
      weightedFull s w (V ∘ labels)-c₁ • V i=0 ∧
      (∀ a,weightedPartialEps s w v v₀ ε Y a=ε*literalPartial s w v v₀ Y a) := by
  obtain ⟨⟨c₀,h₀⟩,⟨c₁,h₁⟩⟩ := (pivotChart_kernel_iff U V i labels E hU hV w).mp hw
  refine ⟨c₀,c₁,?_,?_,weightedPartialEps_exact s w v v₀ ε Y⟩
  · rw [weightedFull_exact s w hs,h₀,sub_self]
  · rw [weightedFull_exact s w hs,h₁,sub_self]

#print axioms radial_BC_member
#print axioms true_full_partial_normalization
end
end RectangularH3.FirstAxes.SixOne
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


### Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-EndpointCertificate/Supplement/Checked/SixOneActualGrid143.lean

モジュール: `SixOneActualGrid143`。復元先: `src/SixOneActualGrid143.lean`。SHA-256: `0c7017fbb1708f7ad63aad175c445bff749dba011b1c6b07f5c0607d1ba66b3e`。

```lean
import SixOneGenuineArms142
import SixOneClusterCommonLift141
import Target

/-! Convert actual tangent-span witnesses to the literal official
integer-grid witness, and lift a full radial polynomial bank through
its valid nonzero-δ membership certificates. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Submodule Polynomial
noncomputable section
variable {F : Type*} [Field F] {A B C L : Type*} [Fintype L]

abbrev Velocities (F A B C L : Type*) :=
    ((L → A → F) × (L → B → F) × (L → C → F))

def tangentCombo (x : L → A → F) (y : L → B → F) (z : L → C → F) :
    Velocities F A B C L →ₗ[F] TensorCoords F A B C where
  toFun q p := ∑ t,
    (q.1 t p.1 * (y t p.2.1 * z t p.2.2) +
      x t p.1 * (q.2.1 t p.2.1 * z t p.2.2) +
      x t p.1 * (y t p.2.1 * q.2.2 t p.2.2))
  map_add' q q' := by
    funext p
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  map_smul' c q := by
    funext p
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem trueTangentSpan_le_range (x : L → A → F) (y : L → B → F) (z : L → C → F) :
    trueTangentSpan x y z ≤ LinearMap.range (tangentCombo x y z) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ (⟨i,a,rfl⟩ | ⟨i,b,rfl⟩ | ⟨i,c,rfl⟩)
  · refine ⟨(Pi.single i a,0,0),funext fun p => ?_⟩
    simp [tangentCombo,simpleTensor,Pi.single_apply,mul_assoc]
    rw [Finset.sum_eq_single i] <;> simp_all
  · refine ⟨(0,Pi.single i b,0),funext fun p => ?_⟩
    simp [tangentCombo,simpleTensor,Pi.single_apply,mul_assoc]
    rw [Finset.sum_eq_single i] <;> simp_all
  · refine ⟨(0,0,Pi.single i c),funext fun p => ?_⟩
    simp [tangentCombo,simpleTensor,Pi.single_apply,mul_assoc]
    rw [Finset.sum_eq_single i] <;> simp_all

theorem grid_of_trueTangentSpan {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (h : trueTangentSpan x y z=⊤) : GridSpan a b c r := by
  apply grid_of_complex
  refine ⟨x,y,z,fun T => ?_⟩
  let T' : TensorCoords ℂ (Fin a) (Fin b) (Fin c) := fun p => T p.1 p.2.1 p.2.2
  have hm : T'∈trueTangentSpan x y z := by rw [h]; exact Submodule.mem_top
  obtain ⟨⟨u,v,w⟩,he⟩ := trueTangentSpan_le_range x y z hm
  refine ⟨u,v,w,fun i j k => ?_⟩
  exact (congrFun he (i,j,k)).symm

theorem grid_of_radial_polynomial_witness {a b c r : ℕ} {S : Type*} [Fintype S]
    (base v : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (M : Matrix (Fin a×Fin b×Fin c) S (Polynomial ℂ))
    (h0 : Function.Surjective (M.map (evalRingHom 0)).mulVec)
    (Q : Polynomial ℂ) (hQ : Q.eval 0≠0)
    (hmember : ∀ δ : ℂ,δ≠0 → Q.eval δ≠0 → ∀ j,
      (M.map (evalRingHom δ)).col j ∈
        trueTangentSpan (fun i => radialFactor (base i) (v i) δ) y z) :
    GridSpan a b c r := by
  let Bs : Unit → Matrix (Fin a×Fin b×Fin c) S (Polynomial ℂ) := fun _ => M
  obtain ⟨δ,hδ,hq,hs⟩ := common_cluster_lift Bs (fun _ => h0) Q hQ
  apply grid_of_trueTangentSpan (fun i => radialFactor (base i) (v i) δ) y z
  apply top_unique
  intro w _
  obtain ⟨coeff, hw⟩ := hs () w
  have hw' : (∑ j,coeff j • (M.map (evalRingHom δ)).col j)=w := by
    funext i
    have h := congrFun hw i
    change (∑ j,(M.map (evalRingHom δ)) i j*coeff j)=w i at h
    rw [Finset.sum_apply,← h]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [← hw']
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmember δ hδ hq j)

#print axioms trueTangentSpan_le_range
#print axioms grid_of_trueTangentSpan
#print axioms grid_of_radial_polynomial_witness
end
end RectangularH3.FirstAxes.SixOne
```


### Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-Reuse146/Checked/SixOneReceiverToGrid145.lean

モジュール: `SixOneReceiverToGrid145`。復元先: `src/SixOneReceiverToGrid145.lean`。SHA-256: `b8c01cab12b2904a37f7d314d16c472063edaa0e9216ff30ef18139594cd9a2c`。

```lean
import SixOneEpsLift145
import SixOneActualGrid143

/-! Exact ε/δ assembly in the two successive quotients. The input rank
conditions are on a single already-chosen raw family (after the common η
receiver configuration); only kernel coverage and actual-column
factorization are left as explicit geometric obligations. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section

theorem grid_of_common_receiver_reduction
    {a b c r : ℕ} {K I J D S V : Type*}
    [Fintype K] [Fintype I] [Fintype J] [Fintype D] [Fintype S]
    [AddCommGroup V] [Module ℂ V]
    (ownerQ : TensorCoords ℂ (Fin a) (Fin b) (Fin c) →ₗ[ℂ] (K → ℂ))
    (thirdQ : (K → ℂ) →ₗ[ℂ] V)
    (O : Matrix K I ℂ) (B P : Matrix K J ℂ) (W : Matrix J D ℂ)
    (R : Matrix I D ℂ) (hR : O*R=B*W)
    (hthird : ∀ t : K→ℂ,thirdQ t=0 → ∃ u,(epsActual O B P 0).mulVec u=t)
    (hreceiver : Function.Surjective
      (fun u => thirdQ ((Matrix.fromCols O (P*W)).mulVec u)))
    (base : Fin r→Fin a→ℂ) (v : ℂ→Fin r→Fin a→ℂ)
    (y : Fin r→Fin b→ℂ) (z : Fin r→Fin c→ℂ)
    (M : ℂ → Matrix (Fin a×Fin b×Fin c) S (Polynomial ℂ))
    (guard : ℂ→Polynomial ℂ) (hguard : ∀ ε,ε≠0 → (guard ε).eval 0≠0)
    (howner : ∀ ε,ε≠0 → ∀ T,ownerQ T=0 →
      ∃ w,((M ε).map (evalRingHom 0)).mulVec w=T)
    (hfactor : ∀ ε,ε≠0 → ∀ u : I ⊕ J→ℂ,
      ∃ w,ownerQ (((M ε).map (evalRingHom 0)).mulVec w)=(epsActual O B P ε).mulVec u)
    (hactual : ∀ ε δ,ε≠0 → δ≠0 → (guard ε).eval δ≠0 → ∀ j,
      ((M ε).map (evalRingHom δ)).col j ∈
        trueTangentSpan (fun i => radialFactor (base i) (v ε i) δ) y z) :
    GridSpan a b c r := by
  obtain ⟨ε,hε,hmid⟩ := eps_lift_from_common_receivers thirdQ O B P W R hR hthird hreceiver
  let M0 := (M ε).map (evalRingHom 0)
  have hfull : Function.Surjective M0.mulVec := by
    intro T
    obtain ⟨u,hu⟩ := hmid (ownerQ T)
    obtain ⟨w,hw⟩ := hfactor ε hε u
    have hk : ownerQ (T-M0.mulVec w)=0 := by
      rw [map_sub]
      change ownerQ T - ownerQ (((M ε).map (evalRingHom 0)).mulVec w)=0
      rw [hw,hu,sub_self]
    obtain ⟨v',hv'⟩ := howner ε hε _ hk
    refine ⟨v'+w,?_⟩
    rw [Matrix.mulVec_add]
    change ((M ε).map (evalRingHom 0)).mulVec v' + M0.mulVec w=T
    rw [hv',sub_add_cancel]
  exact grid_of_radial_polynomial_witness base (v ε) y z (M ε) hfull
    (guard ε) (hguard ε hε) (fun δ => hactual ε δ hε)

#print axioms grid_of_common_receiver_reduction
end
end RectangularH3.FirstAxes.SixOne
```


### Friedland/Workstreams/RECT-H3/2026-12-18/PaperProofFromH3-FieldAuditAndSections/Checked/SixOneCommonSurj140.lean

モジュール: `SixOneCommonSurj140`。復元先: `src/SixOneCommonSurj140.lean`。SHA-256: `1b0c804067e9cb0f18d67143bda9e22b2fb5f66536438590839670afc16bfde7`。

```lean
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Simultaneous receiver opens on one common tuple, preserving a product
of all required chart-denominator and pivot nonvanishings. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open MvPolynomial Matrix
noncomputable section
variable {F : Type*} [Field F] [Infinite F] {P I J : Type*} [Fintype I] [Fintype J]

omit [Infinite F] in
theorem receiver_open_witness (M : Matrix I J (MvPolynomial P F)) (x : P → F)
    (hx : Function.Surjective (M.map (eval x)).mulVec) :
    ∃ Q : MvPolynomial P F, eval x Q≠0 ∧
      ∀ p : P → F, eval p Q≠0 → Function.Surjective (M.map (eval p)).mulVec := by
  classical
  let A := M.map (eval x)
  choose v hv using fun i : I => hx (Pi.single i 1)
  let B : Matrix J I F := Matrix.of fun j i => v i j
  have hab : A*B=1 := by
    ext i j
    have h := congrFun (hv j) i
    simpa [A,B,Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm] using h
  let Q := (M*B.map (C : F →+* MvPolynomial P F)).det
  have eQ (p : P → F) : eval p Q=((M.map (eval p))*B).det := by
    have hB : (B.map (C : F →+* MvPolynomial P F)).map (eval p)=B := by ext; simp
    unfold Q
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hB]
  refine ⟨Q,?_,?_⟩
  · rw [eQ]
    change (A*B).det≠0
    rw [hab,Matrix.det_one]
    exact one_ne_zero
  ·
    intro p hp
    have hdet : ((M.map (eval p))*B).det≠0 := eQ p ▸ hp
    have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
    intro y
    obtain ⟨z,hz⟩ := hsurj y
    exact ⟨B.mulVec z, (Matrix.mulVec_mulVec z _ B).trans hz⟩

theorem normalized_common_receiver_open {G : Type*} [Fintype G]
    {Rows Cols : G → Type*} [∀ g, Fintype (Rows g)] [∀ g, Fintype (Cols g)]
    (M : ∀ g, Matrix (Rows g) (Cols g) (MvPolynomial P F))
    (each : ∀ g, ∃ p : P → F, Function.Surjective ((M g).map (eval p)).mulVec)
    {D : MvPolynomial P F} (hD : D≠0) :
    ∃ p : P → F, eval p D≠0 ∧ ∀ g, Function.Surjective ((M g).map (eval p)).mulVec := by
  classical
  choose p hp using each
  choose Q hQ hsurj using fun g => receiver_open_witness (M g) (p g) (hp g)
  have hQ' (g : G) : Q g≠0 := fun hz => hQ g (by simp [hz])
  have hprod : D*(∏ g,Q g)≠0 := mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr (fun g _ => hQ' g))
  have hex : ∃ z : P → F,eval z (D*(∏ g,Q g))≠0 := by
    by_contra! he
    exact hprod (MvPolynomial.funext fun z => by rw [he,map_zero])
  obtain ⟨z,hz⟩ := hex
  rw [map_mul,map_prod] at hz
  obtain ⟨hd,hqp⟩ := mul_ne_zero_iff.mp hz
  refine ⟨z,hd,fun g => hsurj g z ?_⟩
  exact Finset.prod_ne_zero_iff.mp hqp g (Finset.mem_univ g)

#print axioms receiver_open_witness
#print axioms normalized_common_receiver_open
end
end RectangularH3.FirstAxes.SixOne
```
