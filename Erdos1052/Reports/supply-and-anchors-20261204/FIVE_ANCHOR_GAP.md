# An explicit bound on the fifth anchor

The largest product strictly below two of at most four locally admissible, disjoint odd anchor paths is

$$
 M_4 = \frac{314804224}{157402115}=2-\frac{6}{157402115}.
$$

One occurrence consists of the paths $(3,5),(7,13),(97,193),(12547)$, every exponent one. Consequently a unitary perfect number with five anchors and $v_2(N)\ge11$ has greatest anchor base strictly below $2148787887$. This bound concerns the roots. A nonanchor further along a path can have a greater prime label.

## Coverage of the computation

Fix one of the ceilings $T=T_{11},\ldots,T_{26},2$, where $T_a=2/(1+2^{-a})$. The search finds an actual product between $S=T-1/500000$ and $T$ in every case. Only products in that open interval can affect the returned maximum. Since $S>2560/1287$, the [three-path reduction and four-path threshold](FOUR_ANCHOR_GAP.md) force the path $(3,5)$ with both exponents one. Three or fewer paths cannot attain $S$, by the applicable three-path maximum $M_3(T)$ in that report.

Write $b<c<d$ for the remaining anchor bases. The following rational inequalities are checked at each target.

$$
 (8/5)(30/28)^3<S,\qquad
 (128/65)(272/270)^2<S,\qquad
 M_3(T)(130001/129999)<S.
$$

The individual envelope $F_p<(p+1)/(p-1)$ and the two-path bound $128/65$ therefore allow the search to restrict to $b<29$, $c\le271$, $d<130000$. The three-path product obtained by removing $d$ stays strictly below $T$. For each prefix geometry at $b,c$, the program computes its own greatest possible subcritical product $M$ with the $3,5$ path present. It only needs $d<1+2M/(S-M)$. All possible prime path prefixes are followed until their first composite. Disjointness of their labels is tested directly.

For a fixed geometry, let $K$ be its baseline after deleting the unfixed factors $1+p^{-t}$. All allowed base exponents are $t\ge1$ or $t\ge2$, according to the anchor condition. The optimizer explores them in nondecreasing order of the resulting primary powers. At a node with current product $K'$, remaining count $r$ and next power $x$, all possible completions are bounded by $K'(1+1/x)^r$. As soon as this falls below or equals the incumbent, larger choices of $x$ cannot improve it. When $K'\ge T$, no completion is possible. When $K'<T$ but $K'$ already meets or exceeds the incumbent, the code chooses valid exponents with each $K'(1+p^{-t})^r<T$ and with every primary power above the lower ordering constraint. Their combined product supplies an actual new incumbent strictly between $K'$ and $T$. Thus every power loop terminates. The trial completion need not be listed in increasing order because it specifies an actual assignment of the remaining prime bases. Every ordinary branch still respects the stated order. [Exact rational certificate](verify_five_anchor_gap.py)

## From a four-path maximum to the fifth base

Removing the fifth anchor from an actual five-path product leaves a strictly subcritical four-path prefix. At each $a\ge11$, its product is at most $M_4(T_a)$, and the last path gives the strict upper bound

$$
 b_5<1+\frac{2M_4(T_a)}{T_a-M_4(T_a)}.
$$

The largest of the bounds calculated for $11\le a\le26$ is $2148787887$, at $a=14$. The witness for $M_4$ already lies strictly below $T_{26}$, so the same four-path maximum applies to every $a\ge26$. Their bound decreases as $T_a$ increases to two. All intermediate maxima, witness exponents, geometry counts and exact fifth-base bounds are recorded in the [run log](FIVE_ANCHOR_GAP_LOG.txt). The effective bound alone leaves five-anchor classification open.
