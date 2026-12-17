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
