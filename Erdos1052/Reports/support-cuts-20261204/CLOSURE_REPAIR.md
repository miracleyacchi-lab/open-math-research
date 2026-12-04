# Completing prime support and then restoring the binary budget

Let $a\ge1$ be fixed and let the initial odd blocks $p^{t_p}$ be fixed. Adjoin the missing prime divisors of every $p^{t_p}+1$ and of $2^a+1$, assigning every *new* odd prime exponent one. Continue expanding new labels by $r\mapsto$ odd prime factors of $r+1$. This is the least closed support for these conventions. Every new singleton has only smaller odd children. Consequently completion terminates, and its largest prime is exactly
$$
 P_{\rm closed}=\max\left(P_{\rm initial},P^+(2^a+1),
                    \max_{p\mid n,\ p\ {\rm odd}}P^+(p^{t_p}+1)\right).
$$
Here $P_{\rm initial}$ includes the prime 2, so an all-dyadic row has no effect. The maximum on the right already occurs in the first sweep; subsequent generations can introduce many smaller required primes. Finiteness of this set alone places no uniform bound on anchor count. For instance one can take all odd primes up to $B$, choose positive exponents satisfying $p^{t_p}\le2B-1$, and choose $a$ with $2^a+1\le B$. This includes every primitive output of every repeated row. The [stronger construction](FULLY_CLOSED_MESH.md) also attains exact dyadic balance while approaching unitary perfection from below.

## Abundancy increases under alternating repair

Start with any finite odd-source-closed support, whose odd exponents are fixed, and an exact binary budget $a=\sum v_2(p^{t_p}+1)-1\ge1$. Perform the completion just described with source $2^a+1$. Then reset the binary exponent to $a'=\sum v_2(p^{t_p}+1)-1$ over the new support. Write $A,A'$ for the full abundancies before and after this round.

If there are no new labels, $a'=a$ and the procedure is stationary. In every nonstationary round with $a\ge2$, the absolute bound
$$
             \frac{A'}A\ \ge\ 1+\frac{2^a}{2(2^a+1)^2}>1
$$
holds. For $a=1$ the ratio is at least one, and equality is possible only when 3 is the only new label.

Indeed put $x=2^a$. A new prime divisor of the binary source must exist since the old odd rows were already closed. If such a prime is a proper divisor, it is at most $(x+1)/3$. Its own abundance raises the odd product by a factor at least $1+3/(x+1)$. If the new root is the prime $x+1$ and there is any further new label, such a child is at most $(x+2)/2$, so the two raises together give at least $(1+1/(x+1))(1+2/(x+2))=1+3/(x+1)$. In both cases the full ratio exceeds
$$
 \frac{1+3/(x+1)}{1+1/x}=1+\frac{2x-1}{(x+1)^2}.
$$
Otherwise the only new label is $x+1$ itself. When $a\ge2$, its dyadic cost is one and
$$
 \frac{A'}A=\frac{(2x+1)(x+2)}{2(x+1)^2}
            =1+\frac{x}{2(x+1)^2}.
$$
At $a=1$ the lone new label would be 3, with dyadic cost two; the full ratio is exactly one. This proves the theorem and shows that an orbit already above two can never return to two by successive completion and dyadic normalization. It does not establish growth of the largest prime at every step, nor divergence of abundance. An overrun of an old ordinary target due to *odd rows alone* is also permanent under this procedure, since those exponents never change. Promoting an old exponent is a different operation.

[ClosureGrowth.lean](ClosureGrowth.lean) formalizes the elementary sign and polynomial identity at the last step. [Kernel output](CLOSURE_GROWTH_LEAN_LOG.txt)

## Applying the operations to the three actual integer witnesses

The earlier [certificates](../small-prime-capacities-20261204/NEAR_CAPACITY.md) have **squarefree odd part**. Thus the demand from repeated *odd* blocks is empty in each; the only repeated row is the binary one. Its full-order outputs at the original three exponents are respectively $\{246241,279073\}$, $\{312709,4327489\}$, and $\{409,3061,13669,1326700741\}$. All lie below the respective old maxima
$$100000000000011547,\quad100000000000017283,\quad100000000000032931.$$
Adding just these primitive roots cannot increase the maximum in any of the three examples.

Each wave in the table completes all ordinary and binary outputs at its input exponent. The last column is the exponent forced by the new odd rows. It is the input to the next wave. The reported full abundancies are rounded down at nine decimal places. The original abundancies were strictly below 2 by less than $5\cdot10^{-14}$.

| Initial $m$ | Wave | Input $a$ | Completed odd labels | Completed anchors | Largest prime, approximately | Full abundancy | Reset exponent |
|---:|---:|---:|---:|---:|---:|---:|---:|
|26|1|54|167|151|$1.0000\cdot10^{17}$|3.908776917|338|
|26|2|338|203|187|$2.1566\cdot10^{29}$|4.084735770|399|
|32|1|66|208|194|$1.0000\cdot10^{17}$|4.121489668|408|
|32|2|408|255|237|$1.1624\cdot10^{77}$|4.299586329|498|
|50|1|102|327|306|$1.0000\cdot10^{17}$|4.408946037|640|
|50|2|640|400|370|$5.2464\cdot10^{101}$|4.548260882|764|

Thus the first largest-prime growth factors are precisely one. At the second wave they are about $2.16\cdot10^{12},1.16\cdot10^{60},5.25\cdot10^{84}$. The first-wave binary excesses at unchanged input $a$ are 284, 342 and 538; the simultaneous sum of positive odd valuation overruns is 263, 344 and 584. In particular the odd rows alone oversupply 3 by 102, 136 and 220 respectively. The reset abundancies after the first wave are still each strictly over 2. Subsequent complete-and-reset rounds have strict monotone abundance whenever they introduce a new label. The measured growth after a reset is due to changing the binary source, not an odd repeated row or an unavoidable first-wave escape beyond the previous maximum. Three examples do not determine an asymptotic growth rate for any family.

[Replay](verify_closure_repair.py) uses exact rational arithmetic, the earlier prime certificates, and [additional factorizations and primality certificates](closure_factors.json). The explicit factor lists for binary rows were reconstructed from the [Cunningham snapshot](https://github.com/postvakje/Reformatted-Cunningham-Project-tables/tree/dff2e282ff15399b16b4fb840a410aa2a37076b7) and certified by products and primality. Trial factors of $2a$ give a complete primitive-order test at each binary root. All five known unitary perfect integers are stationary, and all odd and dyadic target multiplicities agree on those controls. [Complete numerical output](CLOSURE_REPAIR_LOG.txt)
