# Lower seam at widths below 65, axes 13 through 24

**M+C.** In the strict H3 domain put $L=a+b-2$, $R=\lceil abc/(L+c)\rceil$, $E=ab-R$. For
$$
 13\le a\le24,\quad a\le b\le64,\quad L+5\le c\le 2L-6
$$
the actual affine tangent spaces at $R$ general rank-one points span the full $abc$-space. In particular the bounded integer-grid witness exists. This is an exhaustive finite part of the proof, not a rank sample extrapolated to a larger width.

## 1. Inputs and exact partition

All paths are in Friedland/Workstreams/RECT-H3. At 86a6ee8426471beec4089b22aa4eda229bd8e4aa use 2026-12-16/first-gap-and-widthfree-third/THIRD.md §1 for the prior **positive**, **divisible**, **reduced** sufficient tests and their cited inputs (not its numerical third-strip conclusion). Namely, for the canonical index $j$ with $j(L-j+1)\le E<(j+1)(L-j)$ take $E\le jL$ by 2026-12-15/all-canonical-positive-budgets/PROOF.md including equality. For $a\mid R$ use 2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §2 with $b/2<R/a<b$ including the square first pair as in THIRD §1; for even $a$ and $(a/2)\mid R$ use 2026-12-15/omitted-label-and-gale-displacement/cyclic-even.md. Finally $c/\gcd(R,c)\le4$ uses 2026-12-16/affine-fiber-and-split-global-ranks/PROOF.md.

The enumeration visits every indicated $a,b,c$ with unit steps and checks
$$
 E=\left\lfloor \frac{abL}{L+c}\right\rfloor>3b
$$
(the latter also follows from $a\ge13,c<2L$). As a second check it groups by $a,b,E$, and verifies equality of each actual list to the full interval
$$
 \max\left(L+5,\left\lfloor\frac{(R-1)L}{E+1}\right\rfloor+1\right)
 \le c\le
 \min\left(2L-6,(a-1)(b-1)-1,\left\lfloor\frac{RL}{E}\right\rfloor\right).
$$
The endpoints come from $(R-1)(L+c)<abc\le R(L+c)$. Every nonempty interval here has one element, since the exact interval count and triple count coincide. Thus no dimension projection is needed. In the code the reduced test removes only a terminal run after positive and divisible tests.

## 2. Geometric implications for the packet branches

Under 2026-12-16 use twelve-sixtyfive-and-seam-atlas/SPLIT_LADDER.md §§1–4 at 1660eff1a996e3ec08a68beabc19a621409667b0, with the actual full-pivot and packet inputs there. Use fortyeight-and-hall-windows/{CENTERED,HALL_WINDOW}.md §1 and the anchored inputs there at 58927f725f961e631b70391e5c009c50cb93fe14. Only the individual sufficient implications are used; their numerical conclusions for $a\ge25$ are not applied to these smaller axes.

On indices modulo $a$, let $t=c-L$ and
$$
 M_i=\lfloor(i+1)R/a\rfloor-\lfloor iR/a\rfloor,\quad
 K_i=b-M_i,\quad d_i=M_i-K_{i+1},\quad e_g=c-M_g-M_{g-1},
 \quad X_g=K_ge_g-R+M_g+M_{g-1}.
$$
All constructed records check $M_i,K_i,d_i,e_i>0$, $\min M_i\ge\max K_i$. In particular $M_{i+1}\ge K_g$ for the unguarded receiver argument. The full destination is $i+1$.

**Two partial targets.** A donor $i$ uses $g=i+s$ and $g+1$ for $2\le s\le a-2$. Use a packet of length $m=k+q$ with $k\ge d_i+1$ core labels and $0\le q\le d_i$ tails, and a mask of $m$ bits indexed from zero. The interval $d_i,\ldots,k-1$ has zero bits. Bits at $0,\ldots,d_i-1$ and $k,\ldots,k+q-1$ assign the respective core and tail tokens of SPLIT_LADDER §1 to $g+1$ for one, $g$ for zero. Write $z_v$ for the resulting number of derivatives sent to $g+1$ at evaluation $v$. At core $v$ count the set bits indexed by $\min(v,u)$ **with multiplicity**, for the $d_i$ smallest other core indices $u$. At tail $h$ count the earlier set tail bits and add $(d_i-h)$ times bit $k+h$. Therefore the two lists of actual weights at the primary and secondary targets are
$$
         (1+d_i-z_v)_v,\qquad (1+z_v)_v.
$$
Each includes exactly one ordinary product per packet label, even for an ordinary-only reservation. This is precisely the genuine joint row construction and labeling of SPLIT_LADDER §2, including its core combinations at tail evaluations. A separate primary-only packet, when used, has at least $d_i+1$ labels, zero tails and all weights $1+d_i$.

The centered search uses $s=2$ and a single packet as in CENTERED §1. The split search via proposal also allows a variable shift and a primary-only remainder. In both branches validate independently regenerates tokens by label, checks the support and donor sizes, and places at each target the primary, secondary, then primary-only lists in that order. In the extra branch the records in lower11.json are $[a,b,c,s,\text{donor lists}]$, each donor list consisting of disjoint successive packets $[m,q,\text{mask}]$ summing to $M_i$. Ten records use one packet at every donor; $(15,62,109)$ uses two. These lists are placed by increasing donor then packet order. In every branch a list at $g$ has length at most $e_g$; its descending weights go to distinct slots in ascending current load order. The verifier checks every resulting load $\le K_g$ and delivered derivative total $\ge X_g$. Hence SPLIT_LADDER §4 applies: the whole support at each destination is reserved and the reverse cyclic conditioning handles core combinations. The separate receiver tests intersect on the same irreducible raw parameter space, not on a family of independent substitute tangents.

**Hall.** For the returned $h,s$ the separate verifier recomputes every scalar condition of HALL_WINDOW §1: nonnegative demands above $X_g$ summing to $\sum_i M_i d_i$, packet length by the explicit test with $n_i^*$, the slot bound (1) and every cyclic cut (2) of lengths $1,\ldots,a-h$. The proof there gives integral routing and its realization by anchored packets and the unguarded receiver open. No automatic packet-length estimate from a larger-axis regime is used.

**Charged and other explicit packets.** For the remaining designated 31 keys apply the companion PACKETS31.md, including its before-projection overflow argument for seven keys. The selector reads packets31.json, calls packets31.verify directly on every designated key, and checks exhaustion. No ambient finite-field rank test is needed in this lower seam.

In all cases the nonzero tangent minor lifts as in the inputs. A maximal minor of genuine tangent columns is a polynomial with integer coefficients and degree at most $2abc$, hence has a witness on $\{0,\ldots,2abc\}$ by coordinate interpolation. Since the affine cone has dimension $L+c$, the dimension lower bound gives generic rank exactly $R$.

## 3. Exact replay

Use Python 3.10 or newer (standard library; assertions enabled). Place lower.py, lower11.json, packets31.py and packets31.json together. Run **python3 -B lower.py** and compare lower.log, and run the separate packets31.py replay. The functions graph, packet and hall_window reuse the indicated centered.py and hall_window.py definitions, and first, pc, fits, proposal, validate use the near12.py definitions at 1660eff1a996e3ec08a68beabc19a621409667b0. Search failure only rejects a candidate; none of the actual certification checks is inside a search exception handler. The closed list breaks down as follows:

| Route | Triples |
|---|---:|
| Canonical | 13,169 |
| Divisible | 1,192 |
| Reduced | 255 |
| Centered | 9,250 |
| Hall | 2,376 |
| Split | 146 |
| Extra | 11 |
| PACKETS31 | 31 |
| **Total** | **26,430** |

The log digest is SHA256 over compact ASCII JSON with separators comma and colon, LF after every interval in first-visit order ($a,b,c$ increasing lexicographically). Each record is $[a,b,E,\text{lo},\text{hi},x,\text{tag},\text{cert}]$ with $x$ the last unstripped value ($\text{lo}-1$ when exhausted). The certificate is $j$ for canonical, $R\bmod a$ for divisible, null for reduced, the shift and $[k,q,\text{mask}]$ plans for centered or split, the pair $[h,s]$ for Hall, the shift and packet lists for extra, and the packet list itself for PACKETS31. The digest binds the integer plans actually checked, not just outcome counts. **O:** no uncovered format within this box. This local result alone makes no claim for other dimensions or formal acceptance.
