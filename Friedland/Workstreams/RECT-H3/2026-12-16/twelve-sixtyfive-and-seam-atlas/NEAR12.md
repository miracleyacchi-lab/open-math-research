# The entire lower side of the second seam at widths 65 through 599

**M+C.** In strict rectangular H3 let \(L=a+b-2,\ t=c-L,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R,\ \sigma=RL-cE\). For every
\[
 12\le a\le24,\qquad65\le b\le599,\qquad5\le t\le L-6,
\]
the \(R\) genuine tangent spaces generically span the ambient space of dimension \(abc\). The bounded integer-grid witness follows. This is an exhaustive finite theorem; the two new sufficient tests in §§1–2 are mathematical implications not restricted to these widths. The interval ends at \(c=2L-6\).

Under Friedland/Workstreams/RECT-H3 at e4a9da0519249347ba7059daf27d2121e06b2634 use:
* 2026-12-15/all-canonical-positive-budgets/PROOF.md and the equality inputs, and 2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §2 (G49B, here \(a<b\));
* under 2026-12-16: exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md (direct four-owner), six-row-closure/SIX_GATES.md §§1–3 (GATES, exact MIX and REP), first-gap-and-widthfree-third/NINE_TEN.md §1 and NINE_TWENTYFOUR.md §4 (deficient incoming core), core-seam-and-repeated-eigenslot/REPEATED_EIGENSLOT.md §§3–4 and BELOW_TWO_B.md §§2–4.
* Additionally use the companion SECOND_GAP §1 and **Split ladders** §§1–4 (actual token lists, receiver rule and unguarded balanced case).

Use cyclic indices starting at zero, and
\[
 M_i=\lfloor(i+1)R/a\rfloor-\lfloor iR/a\rfloor,\quad K_g=b-M_g,\quad
 d_i=M_i-K_{i+1},\quad e_g=c-M_g-M_{g-1},
\]
\[
 N_g=R-M_g-M_{g-1},\qquad X_g=K_ge_g-N_g.
\]
Thus \(\sum M_i d_i=\sum X_g+\sigma\). The full target is \(i+1\). In the stated region \(0<M_i<b\) since \(ab/2<R\le\lceil 2ab/3\rceil\) and \(b\ge65\).

## 1. Pure split test

Fix \(2\le k\le a-2\), primary \(g=i+k\), secondary \(g+1\). Put \(s_g=\lfloor(g+1)\sigma/a\rfloor-\lfloor g\sigma/a\rfloor\) and seek
\[
 y_i-y_{i-1}=M_id_i-X_{i+k}-s_{i+k},\qquad
             2\le y_i\le M_i d_i-2 .                                  \tag{1}
\]
The increments sum to zero. The program forms cumulative sums and tests the intersection of the closed integer intervals for a common shift. Donor \(i\) must send \(y_i\) derivatives to its secondary and the rest to its primary.

For \(d=d_i,\ u=M_i,\ w=\min(e_g,e_{g+1})\) require
\[
 d\ge2,\quad w\ge d+2,\quad z=u-2d-3\ge0,\qquad
       \lfloor z/(d+1)\rfloor\ge\lceil z/w\rceil.                      \tag{2}
\]
Take packets of sizes \(d+1,d+2\). If \(z>0\), divide \(z\) as evenly as possible over \(\lfloor z/(d+1)\rfloor\) further packets. By (2) these have sizes between \(d+1\) and \(\min(w,2d+1)\). Use zero tails in the split-ladder formula. The first two packets provide one token of every size \(2,\ldots,2d+1\). They realize all subset sums between 2 and their total minus 2. Indeed \(2,3,4\) give this interval already; after total \(S\), adding a positive coin at most \(S-3\) preserves the property by adjoining the two intervals. All further tokens are at most \(3d\le d(2d+3)-3\). Thus (1) is realized by assigning whole tokens.

At the target \(g=i+k\), reserve all packet labels of \(i\) and \(i-1\), including ordinary-only positions. This costs one ordinary product per such label. Each packet has weights at most \(H=1+\max(d_i,d_{i-1})\). Assign its descending weights to distinct slots in ascending current-load order, padding the weight list by zeros to length \(e_g\). For any two slots their new difference is the sum of two numbers of opposite signs, hence bounded in absolute value by the larger of the previous spread and the packet's spread. Therefore the final spread is at most \(H\). Total load is \(M_i+M_{i-1}+X_g+s_g\), so
\[
       N_g-M_i-M_{i-1}-s_g\ \ge\ e_g H                              \tag{3}
\]
suffices for maximum load at most \(K_g\). The pure receiver rule proves full rank.

## 2. Moving the partial destinations of REP

For \(2\le k\le a-3\), GATES §3 with the deficient-core option of NINE_TEN §1 stays valid with primary \(g=i+k\), secondary \(g+1\), full target \(i+1\). Apply its scalar tests with these replacements. In particular \(2\lfloor R/a\rfloor>b,\ d_i\ge2,\ d_i<K_g,K_{g+1}\) and \(e_g>0\). Use the recurrence of (1) with any nonnegative integer slacks of sum \(\sigma\), now requiring \(y_i\ge0,\ p_i=M_i-q_i-\epsilon_i>0\), where \(q_i,r_i\) are quotient and remainder of \(y_i\) by \(d_i\), \(\epsilon_i=1_{r_i>0}\). At \(g\) the incoming donors are \(i\) and \(j=i-1\), so
\[
 e_* = e_g-q_j-\epsilon_j,\qquad
 \delta=N_g-p_i-\epsilon_i-q_j-\epsilon_j-s_g .
\]
The shifted deficient-core tests at \(i\), when needed, are \(p_i\ge2d_i,\ K_{g+1}-p_i+d_i-r_i\le d_{i+1}+1,\ p_{i+1}\ge e_{g+1}\).

In the genuine singular-secondary construction of REPEATED_EIGENSLOT §3, the partial velocities and slopes use the specified primary and secondary coordinates of their own donor only. The own and full incoming third slots removed at \(g\) still come from \(g,g-1\). Each donor has three distinct destinations, none equal to itself. Its two marked physical intersections concern the full and secondary targets, now \(i+1,g+1\). Disjointness and the extension on kernels use \(d_i<K_{g+1}\) and the same coefficient-plane opens of GATES §3.1.

At a fixed target the five physical vertices \(j,i,i+1,g,g+1\) are distinct. Apply the one-target proof of REPEATED_EIGENSLOT §4: fix the receiving quotient and primary owner \(i\), prescribe general primary data, then realize its full and secondary marked intersections by extending the planes at \(i+1,g+1\). At \(j\) the full target is \(i\), the secondary is \(g\), so the free secondary projected map lifts over the primary plane exactly as before. In particular for a mixed satellite the entire map can be onto even in the deficient case since \(M_j-d_j+r_j=K_i+r_j\ge K_g\) by balance. Modulo the projected core of \(j\), any deficiency is at most \(d_i+1\) and \(p_i\ge e_g\) by the shifted option. The primary regular slots fill that quotient by the elementary linear-velocity test of NINE_TWENTYFOUR §4. The foreground, enlarged slots and their later restrictions are unchanged.

For every ordinary-only exterior donor \(u\ne i,j\), \(g\) is distinct from \(u,u+1,u+k+1\), its three defining planes. Thus the projected core span and prescribed-axis opens in GATES §3.3 still apply. There are still \(a-3\) background core lists. Exceptional ordinary vectors, symmetric background permutations and the optional smaller endpoint have the same hypotheses. These are nonempty rank opens of the same irreducible marked family; intersecting the tests and undoing the ordered limits gives genuine tangent span.

The candidate generation in alt is a search only. Actual \(s_{i+k}=M_i d_i-X_{i+k}-y_i+y_{i-1}\) are recomputed and checked nonnegative (their sum is \(\sigma\)). The chosen offset range and backward recursion carry no mathematical completeness assumption.

## 3. Finite replay

Run Node.js without packages: **node near12.js** and compare with near12.log. Then run **python3 near12.py < near12.log** with assertions enabled; compare with near12.py.log. Python requires no packages. The first two JavaScript functions are sieve and targeted from first-gap-and-widthfree-third/nine-ten.js, using the exact tests of GATES with NINE_TEN §1, whose local implications have no nine- or ten-row premise. No old numerical conclusion is extrapolated. Integer products fit exactly below \(2^{53}\): for instance \(abc<2\cdot10^7\), every summed transport budget is below \(10^8\) in absolute value, and floor and ceiling tests have positive denominators below 2000, so nonintegral quotients cannot round across integers. The half-unit center is only a search order.

| Gate | Triples |
|---|---:|
| Canonical nonnegative including equality | 307,554 |
| G49B | 118,508 |
| Direct four-owner | 3,032 |
| Pure split at shift 2 | 408,983 |
| Pure split at other shifts | 1,814 |
| Original MIX | 346,879 |
| Original REP | 1,153,724 |
| Original targeted slack fallback | 7 |
| Shifted repeated test, §2 | 10,180 |
| Explicit plain certificates | 7 |
| Explicit split certificates | 102 |
| Total | 2,350,790 |

The first pass flags 109 triples for the second pass. Seven use verified plain packets of SECOND_GAP §1. For the other 102, donor \(i\) has a split packet with core \(k_i\ge d_i+1\), tails \(0\le q_i\le d_i\), and possibly an additional plain primary packet. The shift and masks found by proposal are certificates only. The separate validate function decodes every derivative: at core evaluation \(v\) use the \(d_i\) smallest other core indices \(j\), with token index \(\min(v,j)\); at tail \(h\) use one derivative per earlier tail with that earlier token, and \(d_i-h+1\) combinations with token \(h\) (one-based). Every split-packet label at both receivers includes its ordinary product once. The verifier checks the permitted targets and sizes, accounts for all labels, recomputes derivative totals, and checks actual slot loads with descending packet weights against ascending current loads. It explicitly tests \(\min M\ge\max K\), permitting the unguarded receiver proof by reverse cyclic conditioning of Split ladders §4. These combinations are genuine kernel rows, not freely chosen substitute columns. The log hashes all regenerated residual certificates.

Every successful test yields an actual full tangent minor and hence the integer witness by the usual degree bound \(2abc\). No unbounded result is inferred from the table.

The split ladder quoted here is [SPLIT_LADDER](SPLIT_LADDER.md) §§1–4. FIRST_GAP is frozen at 86a6ee8426471beec4089b22aa4eda229bd8e4aa and SECOND_GAP at 6ca201c9358e479bda99f089e3dc1501e9db60e8.
