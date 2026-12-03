# No unitary perfect number has exactly five odd anchors

For an odd prime $p$ with $p^t\parallel N$, call $p$ an anchor when $t>1$ or $(p+1)/2$ is not an odd prime. **The unitary perfect numbers with at most five anchors are exactly $6,60,90,87360$.** The four numbers have respectively $1,1,1,2$ odd anchors. The fifth known unitary perfect number has seven. Thus any new solution must have at least six. The proof below is a computer-assisted finite classification with exact rational comparisons and trial-division prime tests.

## Previously proved input

Suppose $N$ has exactly five anchors and $a=v_2(N)$. Each anchor $b$ starts one path $b,2b-1,1+4(b-1),\ldots$ of primes. Only the first prime may have exponent greater than one. Nonanchors have just one predecessor, $(p+1)/2$. These paths partition the odd bases of $N$.

1. The [four-anchor classification](FOUR_NETWORKS.md) settles all smaller anchor counts. The [prime-network classification](NETWORKS.md) forces a label above $20000$ in any five-anchor solution. This condition concerns prime bases, not their powers. The published small-binary-exponent classification gives $a\ge11$. [Subbarao, Cook, Newberry and Weber, Theorems 1–2](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf#page=3)
2. The [small-prime reduction](FIVE_REDUCTION.md) gives the exact prime-power blocks $3^1,5^1,7^1$. The first path is $(3,5)$ and the second is $(7)$ or $(7,13)$, since $25$ is composite. The block $5+1$ supplies the entire exponent of 3. Consequently $a$ is even, and any odd base $p\equiv2\bmod3$ other than 5 must have even exponent.
3. The [five-anchor gap](FIVE_ANCHOR_GAP.md) and the [dyadic-cost certificate](verify_five_dyadic.py) give $a\le54$. The dyadic computation uses ceilings $14,35,386,50187,480965379$ on sorted anchor bases when $a\ge26$ and bounds the corresponding dyadic costs by $4,6,7,14,24$, with sum $55=a+1$ at the permissible maximum. A further reduction gives 50, but the present calculation includes 52 and 54.

## Recovering mandatory paths and bounding one remaining root

Factor $2^a+1$ for each even $a$ from 12 through 54. Each prime $p$ in that factorization must occur on one of the five paths. If it is not already on the chosen paths at 3 and 7, enumerate its possible anchor by starting at $p$ and repeatedly taking $(p+1)/2$ while this is an odd prime. Every intermediate prime could itself be a repeated anchor, so all stopping positions are retained. Take unions of these root choices for the mandatory primes, discard overlapping paths, and enumerate every possible prime prefix by repeatedly taking $b\mapsto2b-1$ up to the first composite. Require that each factor of $2^a+1$ belongs to the union. Reject supply multiplicity greater than one at a known singleton. Also reject any regular extension outside the fixed $3,5$ path that is $2\bmod3$. These tests may retain unavailable root exponents.

With $T_a=2^{a+1}/(2^a+1)$, the odd abundance must equal $T_a$. Apart from $a=16$, every surviving partial geometry already has four or five specified paths. For four specified paths let $G$ be their exact abundance. The unspecified exponents at their two roots other than 3 and 7 range over positive integers, with the root exponent at least two if its predecessor is an odd prime. Compute the maximum $G_*<T_a$ over these relaxed root exponents for each particular prefix geometry using the [exact subcritical optimizer](verify_five_anchor_gap.py). Its terminating enumeration and treatment of arbitrarily large exponents are proved in [the four-path gap calculation](FIVE_ANCHOR_GAP.md). If the baseline from the fixed factors and the path extensions is at least $T_a$, the geometry is impossible. Otherwise the missing root $x$ has path contribution strictly below $(x+1)/(x-1)$, giving
$$
 x<\frac{T_a+G_*}{T_a-G_*}.
$$
All possible missing root primes and their forward prime prefixes can now be enumerated. The largest integer ceilings at $a=12,14,18,20,22,28,32,38,40$ are respectively $260,367,1851,166,266,165,143,223,172$. These are the only exponents requiring completion from exactly four specified paths.

At $a=16$, $65537$ is mandatory. Its possible predecessor $32769$ and successor $131073$ are both composite multiples of 3, so it is an isolated anchor. Its exponent is even since $65537\equiv2\bmod3$. The largest subcritical four-path product $M_4(T_{16})$ satisfies
$$
 1+\frac1{65537^2}
 < \frac{2148787888}{2148787886}
 \le \frac{T_{16}}{M_4(T_{16})}.
$$
The last inequality follows from the uniform certified bound $(T_a+M_4(T_a))/(T_a-M_4(T_a))\le2148787887$. An isolated $65537$ can therefore never complete the other four paths.

## Final dyadic equality

There are 70 partial geometries before the one-root completion and the special $a=16$ argument. These produce 1,211 distinct full geometries, of which 501 have a prime label above 20,000. For each complete geometry let $l$ be the sum of the numbers of extensions on the paths beginning at 7 and the three remaining roots $b,c,d$. The singleton blocks at 3, 5 and 7 consume together $v_2(4)+v_2(6)+v_2(8)=6$ units. Every regular extension consumes exactly one. For any odd root $p$ and exponent $t$, let $h(p,t)=1$ if $t$ is even and $h(p,t)=v_2(p+1)$ if $t$ is odd. The necessary equality is
$$
 a+1=6+l+h(b,t_b)+h(c,t_c)+h(d,t_d).
$$
Each root charge is at most $v_2(p+1)$. Taking the three charges simultaneously at these maxima already falls short of $a+1$ on every geometry. This final inequality holds for all eight parity assignments, including assignments inconsistent with the modulo-three condition. The earlier modulo-three restrictions used to obtain the geometries still apply.

| $a$ | Geometries with a label above 20000 | Largest unrestricted charge | Smallest shortfall from $a+1$ |
|---:|---:|---:|---:|
| 18 | 1 | 16 | 3 |
| 20 | 116 | 17 | 4 |
| 28 | 58 | 16 | 13 |
| 32 | 86 | 17 | 16 |
| 34 | 4 | 13 | 22 |
| 38 | 126 | 18 | 21 |
| 40 | 100 | 17 | 24 |
| 44 | 2 | 10 | 35 |
| 48 | 4 | 11 | 38 |
| 52 | 4 | 11 | 42 |

The [standard-Python certificate](verify_five_binary.py) reconstructs the paths and checks the admissible parities. The [signature extractor](five_parity_signatures.py) groups the 501 geometries by $a$, extension count, and the three roots' sorted valuation/modulo-three permission pairs, giving 165 distinct signatures. Run it to check that the Lean table agrees with the regenerated histogram. [Full enumeration counts](FIVE_BINARY_LOG.txt)

The [Lean certificate](FiveParity.lean) proves that each listed signature misses the required charge by at least three for every choice of exponents' parities. It checks the ten block maxima and counts using ordinary kernel reduction. The geometric coverage, abundance estimates and connection of the signatures to actual integers use the paper argument and Python enumeration. The signature total is axiom-free; the abstract all-parities theorem uses standard propositional extensionality and quotient soundness. Lean 4.33.1 and a separate replay by leanchecker both succeeded. [Kernel log](FIVE_PARITY_LEAN_LOG.txt)
