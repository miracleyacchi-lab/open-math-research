# A finite atlas of simultaneously dominant marked records

**M+C.** For strict rectangular H3 with
$$
  12\le a\le24,\qquad 65\le b\le273,\qquad c\ge 2L-5,\qquad L=a+b-2
$$
the genuine critical tangent rank is $abc$ and the bounded grid witness exists. Combined with NARROW_FANS and CORE_FANS this gives the entire upper flank $b\ge65$ on these axes. No statement about the lower flank or all narrower widths is implicit.

Dependencies in this packet: MARKED_FAN §1 (ordered marked-group differential), NARROW_FANS §§1–2, CORE_FANS §1. Archived inputs under Friedland/Workstreams/RECT-H3/2026-12-16 at e4a9da0519249347ba7059daf27d2121e06b2634 are first-gap-and-widthfree-third/{MARKED,THIRD}.md and five-rows-and-third-width/HIGHER.md with their dependencies. No ten-row numerical bound is assumed.

## 1. Exact meaning of each catalog entry

For every row $(a,k,n,H,l,r,u,v)$ in the literal catalog of marked_atlas.mjs, the following joint-record theorem holds. Here $r$ is a block dimension, **not** the critical rank. Whenever $b\ge kn$ and
$$
                 r(b-kn)\le l(E-kH),\qquad
                 u(E-kH)\le v(b-kn)
$$
we have dominance of the full-domain record with $k$ marks, in the sense of MARKED §1. In particular this rule is valid at arbitrary widths satisfying the inequalities.

Use $k$ groups of width $n$, quotient dimension $H$, each containing one mark on the first column of that group, on distinct first-factor coordinates among the first $k$. The two other types are unmarked, of widths and dimensions $(l,r),(u,v)$. Since $lv-ur=1$, the two displayed comparisons give precisely the nonnegative integer coefficients of the latter two types in $(b-kn,E-kH)$. Their direct sum therefore has the requested width and dimension. The marked columns may be placed first by permuting the columns of the entire construction.

Apply the component test of MARKED_FAN §1 with these three types, replacing ten and six by $a,k$. In particular for a source of type $(n_s,H_s,s)$ with $s$ marks ($0$ or $1$), the relation matrix $J$ has
$$
       an_s-H_s-s-(a-k)(n_s-s)=kn_s-H_s+(a-k-1)s
$$
rows. This is checked, not assumed. Its rows eliminate exactly the vector constraints on cells outside the marked domain. The selected private cells give the additional scalar tests against their own projected domains, including all columns of the marked arm in its own target group. No false private-cell condition is imposed on a cross. Every ordered pair of distinct groups is tested, including two copies of the same type, with the *different* marks in positions 1 and 2 when both are marked. For a group used as both source and target the same data are used and the additional first-factor tangent equations are imposed. These tests suffice by the actual quotient differential, irreducible-open and lifting arguments of MARKED_FAN; no independence of generic genuine tangent images is assumed.

**C.** All 86 entries pass. The deduplicated list contains 780 fixed component systems, maximum 931 columns and total 87,528 columns, all full rank modulo 1009 at seed 1. The exact product-generator convention and log columns are those of marked_fan.mjs. For speed, the elimination delays reduction of lower rows, adding a multiple between 0 and 1008 of a normalized pivot row. A stored entry thus never exceeds $1008+1050\cdot1008^2$ by the column guard. Its product with an inverse is below $2^{41}$; every stored pivot row is reduced before back substitution, with all dot products shorter than 2000. The generator multiplication is below $2^{47}$. All these integer calculations are exact in binary64.

## 2. Exhaustive use at the upper flank

Use THIRD through $E\le3b$. On $E>3b$ enumerate the exact nonempty $c$ intervals for each $a,b,E$ as in NARROW_FANS §2. Either its scalar test passes at the smallest $c$, or the integer test of THIRD §3 passes at the largest $c$ and the constant-rank interval is covered by projection. Each success is coupled to full record dominance: the ordinary HIGHER or tabulated core gate of NARROW_FANS, or the above catalog entry for this same $a,k,b,E$. In particular $3\le k<a$ and $b>2k-2$ throughout.

For verification of the optimized integer test, fix $w$, put $B=L-w$, let $R=ab-E$, $A=1+(R-c)w$, $Z=0$ if $B\le b-k$ and $Z=\max(0,E-2(L-1))$ otherwise. The lower endpoint of $g$ enforces THIRD (1) and, when applicable, (2), with $g\le E-L$. Left minus right of THIRD (3) is
$$
 F(g)=kBg-k(k-1)\min(g,Z)+\max(0,A-cg)-(w+g)(E-w-g).
$$
Its forward difference
$$
 2(w+g)+1-E+kB-k(k-1)\mathbf1_{g<Z}
    -\max(0,\min(c,A-cg))
$$
is nondecreasing. The binary search checks the minimum at the first nonnegative difference, using the upper endpoint if none occurs. Thus it does not replace the integer check by any sampling or continuous relaxation.

**C.** Replay with Node.js and no packages: `node marked_atlas.mjs > out; cmp out marked_atlas.log`. All scalar integer operations and floor/ceiling operations obey the bounds of NARROW_FANS §2 (the smaller widths here only reduce those bounds). There are 1,184,082 nonempty intervals with $E>3b$, representing 1,529,550 triples. The primary scalar gates give 1,108,124 ordinary and 29,899 tabulated core successes. Their first alternative integer check gives 8,717 more, the general mark-count loop gives 5,008 further core successes and the new marked atlas gives the remaining 32,334. Thus no actual format is extrapolated from the auxiliary checks. HIGHER §§1–2 or THIRD §3 rules out a genuine defect in each case. The literal nonzero critical tangent minor has integer coefficients of degree at most $2abc$; interpolation on $\{0,\ldots,2abc\}$ gives the grid conclusion.

CORE_FANS means the frozen proof at `5c58829710602c07debca018ee104c7769434c83`, nine-ten-and-core-fans/CORE_FANS.md. No private source is needed for replay.
