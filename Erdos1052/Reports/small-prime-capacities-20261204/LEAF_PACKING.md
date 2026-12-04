# Small-prime sieve on leaves and a cubic charge cost

A mixed terminal is an ordinary prime with no ordinary children and with positive five-charge. It has the unique description $p=2^h5^w-1$, $h,w\ge1$. Write $L$ for the number of such terminals and $H,W$ for their sums of $h,w$. No two terminals in the set have the same pair. Every such prime is greater than 3. If $h+w$ were even then $p$ would be divisible by 3, so $h+w$ is odd, for *either* parity of the original source exponents. The condition is imposed by primality at this terminal even if 3 does not occur in either source. A prime $r\ne2,5$ with $2^h5^w\equiv1\pmod r$ divides the terminal label $p$; it is not then a divisor of $p+1$.

## Product bounds uniform in the aspect ratio

For every such finite set,
$$
           (H-L/2)W\ \ge\frac49L^3,
     \qquad H(W-L/2)\ \ge\frac49L^3.                 \tag{1}
$$
At any fixed $w$, let $n_w$ be its multiplicity. A stronger column-wise bound is
$$
               H\ge\sum_w n_w^2+\sum_{w\ {\rm odd}}n_w .
$$
Indeed the $n_w$ distinct heights of parity opposite to $w$ start at 1 or 2 and differ by at least two. In particular for $s$ different charge values, $L^2\le sH$.

For (1), a region of area $A>0$ in the positive quadrant with mean coordinates $x,y$ satisfies $xy\ge 2A/9$. For any $u,v>0$ the sublevel $uX+vY\le t$ has area $t^2/(2uv)$. Integrating $\max(0,A-t^2/(2uv))$ over $t\ge0$ shows $ux+vy\ge(2/3)\sqrt{2uv A}$. Take $u=y,v=x$. Now to each terminal attach the rectangle $[h-1,h]\times[w-1,w+1]$. For equal $h$ its eligible ordinates differ by at least two, so interiors are disjoint. Their union has area $2L$, and its means are $H/L-1/2,W/L$. Transposing the construction yields the second bound. The case $L=0$ is immediate.

## All terminal branches in an exact H2 forest

Include also the $L_0$ terminals with $w=0$. Each is a Mersenne prime $2^h-1$, so its exponent $h$ is a prime, and these exponents are distinct. If the sum of all terminal two-charges is at most $A$, then $L_0\ll 1+\sqrt{A/\log(2+A)}$. In fact the $j$th smallest prime is $\gg j\log(2j)$ by the standard Chebyshev upper bound $\pi(t)\ll t/\log(2t)$, and summing gives $A\gg L_0^2\log(2L_0)$. With five-charge sum at most $V$, (1) now proves
$$
  L_0+L\ll 1+\sqrt{A/\log(2+A)}+(AV)^{1/3}.                  \tag{2}
$$
Each antichain injects into distinct terminals below it by disjointness. The count of branching vertices is at most the terminal count as well, by the forest degree identity. Long unary chains remain unrestricted by these observations.

For an exact H2 solution take $A=a,V=e$ across both sources: the five-source contributes one unit at 2, so the ordinary vertices contribute exactly $a$ at 2. For the binary forest separately, one can take $A=a,V=d(e)$ because the two forests are disjoint and the net transfer into the five-source equals $d(e)$. In the five forest one has $V=e-d(e)$ and $A\ll d(e)$ by its [source normalization estimate](../supply-and-anchors-20261204/EVEN_SUPPLY.md). Thus the number of terminal branches in the whole forest is $o(a)$ along any solutions with $a\to\infty$ and $e=o(a^2)$. This upper bound is compatible with arbitrarily many branches; it gives no absolute upper bound on $a$.

## Fixed small primes beyond three

For $Q\ge3$ let $P$ be all odd primes $r\le Q$ except 5 and omit the finitely many mixed terminals $p\le Q$. Let $A_0,B_0$ be the respective lcms of the orders of 2 and 5 modulo $r\in P$. Among the $A_0B_0$ residue pairs let $D$ pass $2^h5^w\not\equiv1\pmod r$ for every $r\in P$, and write $\delta=D/(A_0B_0)$. For the remaining $L$ terminals, with their sums $H,W$, one has the finite inequality
$$
        (H+A_0L)(W+B_0L)\ \ge\frac{2}{9\delta}L^3.           \tag{3}
$$
Partition the positive integer lattice into blocks of $A_0$ successive heights by $B_0$ successive ordinates. Their associated rectangular tiles start at zero. Each full block has exactly $D$ permitted pairs, each with an assigned piece of area $1/\delta$ partitioning the tile (equal strips suffice). Associate to each actual terminal its own piece. The resulting area is $L/\delta$, and its mean coordinates are bounded by $H/L+A_0,W/L+B_0$. The quadrant moment bound proves (3). Within sequences for which both coordinate means tend to infinity, $HW/L^3$ therefore has lower limit at least $2/(9\delta)$. The additive constants in (3) matter outside that regime.

For $Q=31$, $A_0=27720$, $B_0=55440$, $D=426939744$, and $\delta=8251/29700$. Thus the asymptotic coefficient in (3) is $6600/8251$, compared with $4/9$ from parity alone. These modular tests do not cover all exponent pairs. Their success concerns the primality of the candidate leaf; the constraint on how many *different suppliers* can send a given small prime is an additional test on nonterminal rows, not the same local sieve.

[Reproducer](verify_leaf_packing.py) calculates periodic bit masks and checks small moduli again by direct powering. It applies (1) to all 2,700 certified candidate closures, including the 32 five-budget hits, and to the mixed ordinary singleton terminals in the five known controls. The two pairs $(1122,43),(978,46)$ have $(L,L_0)=(3,4),(5,4)$, respectively. [Exact output](LEAF_PACKING_LOG.txt).

[TerminalColumns.lean](TerminalColumns.lean) proves the same-parity column cost for any finite list with the sorted heights' lower bounds. [Kernel replay](TERMINAL_COLUMNS_LEAN_LOG.txt). The area argument and the map from primality to the sorted bounds are paper proofs.
