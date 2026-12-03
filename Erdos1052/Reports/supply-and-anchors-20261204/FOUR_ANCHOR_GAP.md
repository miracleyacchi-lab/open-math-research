# A sharp three-path gap and a numerical fourth-anchor cutoff

Consider disjoint odd prime paths with anchor bases as defined in the [anchor decomposition](../global-budget-20261204/ANCHORS.md). Write $F_b=(1+b^{-t})2^L b/x_L$ for a path's abundancy factor, where $x_L=1+2^L(b-1)$. The anchor exponent $t$ and the initial prime path length $L$ can vary. The upper bounds below concern all products satisfying these local definitions. The reported witnesses attain the maxima as local prime paths.

## A threshold that forces two singleton anchors

The paths from $3,5,7,11,13,17,19$ terminate, respectively, no later than the lists $(3,5)$, $(5)$, $(7,13)$, $(11)$, $(13)$, $(17)$, $(19,37,73)$. At $5$ a separate anchor must have exponent at least two, so its maximum is $26/25$. The maximum at $7$ is $16/13$. The maximum at $19$ is $80/73<10/9$. Every remaining prime anchor at least 11 contributes at most $12/11$, by the displayed paths for $11,13,17$ and $F_b<(b+1)/(b-1)$ for $b\ge23$.

If a product of at most three paths reaches $999/500$, it has the full singleton path $(3,5)$, a singleton anchor $7$ optionally followed by $13$, and a third anchor $c$. Indeed, with no $3$-path the upper bound is $(16/13)(10/9)(12/11)$. A $3$-path different from the full singleton path contributes at most $4/3$, giving at most $(4/3)(16/13)(10/9)$. With the full $(3,5)$ but no $7$ the upper bound is $(8/5)(10/9)(12/11)$. Finally $t_7\ge2$ gives at most $(8/5)(100/91)(10/9)$. Every bound is below $999/500$. Empty path positions can be filled with factors one in these comparisons.

The first two paths contribute at most $128/65$. For $c\ge151$, multiplying this by $152/150$ still gives less than $999/500$. Thus $11\le c\le149$. For a fixed length at $c$, let $K$ be the product with the factor $1+c^{-t}$ removed. If $K\ge T$ all exponents exceed the target. Otherwise the largest value below $T$ occurs at the first admissible exponent $t$ with $K(1+c^{-t})<T$. This is a terminating exact rational calculation for each prime prefix. It covers every exponent without an imposed cutoff. Prime tests use trial division through the integer square root. [Reproducible certificate](verify_four_anchor_gap.py)

Put $T_a=2/(1+2^{-a})$. The largest three-path product strictly below each of the indicated targets is as follows.

| Target | Maximum | Paths, with every base of exponent one |
|---|---|---|
| $T_{11},T_{12},T_{13}$ | $8704/4355$ | $(3,5),(7,13),(67)$ |
| $2$ | $25088/12545$ | $(3,5),(7,13),(97,193)$ |

In particular $2-F\ge2/12545$ for every subcritical product of up to three such paths. The last witness also lies below $T_{14}$, so it is the maximum below $T_a$ for every $a\ge14$.

## Fourth base and parity

For an actual number with exactly four ordered anchors, remove the largest anchor's path. The prefix product is strictly less than $T_a$ since the last path has factor greater than one. If $M_a$ is the table's applicable upper bound, the strict envelope for the last path gives

$$
 b_4<1+\frac{2M_a}{T_a-M_a}.
$$

The right side is respectively $69673/7$, $139329/31$, $278641/79$, $321149/3$, $3211441/79$, and $6422833/207$ at $a=11,\ldots,16$. It decreases for $a\ge14$. Thus $b_4\le107049$ whenever $a\ge11$ and $b_4\le31028$ whenever $a\ge16$. Both upper bounds apply to every other anchor by ordering.

For four paths and $a\ge11$, the full singleton path $(3,5)$ is necessary. Without the full path but with $3$, the upper bound is $(4/3)(16/13)(10/9)(12/11)=2560/1287<T_{11}$. Without $3$ the bound is $(16/13)(10/9)(12/11)^2<T_{11}$. The factor $5+1$ now supplies the unique copy of $3$ allowed by $\sigma^*(N)=2N$. It follows that $a$ is even and every other prime $p\equiv2\pmod 3$ has even exponent.

The next anchor must be $7$. The product of the three remaining paths is at least $(5/8)T_{11}$. If the smallest base is $11,13$ or $17$, its exponent is at least two, by the preceding congruence for $11,17$ and by the anchor definition for $13$. Its path has length zero. The three factors then give at most $(122/121)(10/9)(12/11)$. If the smallest base is at least 19, then $19$ costs at most $80/73$. Every base at least 23 costs at most $16/15$, since $23,29$ have an even exponent and no extension, while $b\ge31$ gives the bound directly. Thus the product is at most $(80/73)(16/15)^2$. Both inequalities fall strictly below $(5/8)T_{11}$.

These arguments concern anchor count. A path can contain several different prime factors of $N$. The computed maximum and the cutoff precede the complete support and valuation checks.
