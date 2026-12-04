# Fixed-rank isolation of two under exact dyadic balance

Take a finite disjoint collection of admissible odd prime runs. Each starts at an anchor $b$ with arbitrary positive exponent $t_b$ and otherwise has singleton prime labels $1+2^j(b-1)$, with every label in the corresponding initial segment present. Define
$$
 H=\sum_{p\text{ in the runs}}v_2(p^{t_p}+1),\qquad
 a=H-1\ge1,\qquad A=(1+2^{-a})\prod_p(1+p^{-t_p}).
$$
For every fixed upper bound $m$ on the run count, there is a $\delta_m>0$ such that either $A=2$ or $|A-2|\ge\delta_m$. This isolates two on both sides for the dyadically balanced model; odd-source supply equations are not needed. The claim gives existence at a fixed rank and does not assert that the numerical examples below determine the optimum.

Suppose otherwise and choose a sequence with $A\ne2$ tending to 2. Take a subsequence with a constant number of ordered roots such that each root is constant or tends to infinity. A fixed root $b$ has finitely many lengths: the label at index $b-1$ is a composite multiple of $b$ by Fermat's theorem. Thus pass to constant lengths for fixed roots and either constant or diverging root exponents. A run at an escaping root contributes a product strictly between 1 and $(b+1)/(b-1)$, so its product tends to 1 uniformly in exponent and length. A fixed root with exponent tending to infinity loses only its own primary factor; its regular descendants survive. Thus the odd-product limit is a finite product $F$ of factors $1+1/n_j$ at odd integers $n_j\ge3$. Call these the surviving blocks.

If $a\to\infty$ on a subsequence, then $F=2$. With at least two factors the numerator of $F$ in lowest terms has dyadic valuation at least two, whereas $v_2(2)=1$. With zero or one factor $F<2$. If $a$ is bounded pass to a constant value. The limit then forces $F=2^{a+1}/(2^a+1)$, with valuation $a+1$. The surviving blocks alone therefore already consume the entire dyadic budget $a+1$ at every term far enough along the subsequence. Any lost block uses at least one additional unit, a contradiction. If no block is lost, the subsequence is eventually constant at $A=2$, contrary to its choice. This proves the assertion. The analogous fixed-rank isolation of the *odd* product follows directly from the first case. [Run decomposition](../global-budget-20261204/ANCHORS.md)

## Certified examples at seven through ten anchors

The following upper bounds on a possible uniform subcritical gap in the dyadic model are certified with exact rational arithmetic. All odd exponents in these four examples equal one.

| Exact number of anchors | Exact binary exponent $a$ | Certified full relative deficiency $2-A$ |
|---:|---:|---:|
| 7 | 1302 | $0<2-A<10^{-25}$ |
| 8 | 1304 | $0<2-A<10^{-47}$ |
| 9 | 1305 | $0<2-A<10^{-70}$ |
| 10 | 1306 | $0<2-A<10^{-105}$ |

Begin with the four paths $(3,5),(7,13),(97,193),(12547)$ and the Mersenne terminal $2^{1279}-1$. The terminal has dyadic cost 1279; its own source is a pure power of 2. If $F<2$ is the current odd abundancy, a new prime $p>F/(2-F)$ preserves $F(1+1/p)<2$. Choose prime anchors close above this threshold and check the resulting full product using its induced $a$. For the first three primes in the search, small recursive Pocklington certificates suffice. For the last two, write $p=k2^h+1$ with $k$ odd and $k<2^h$ and verify $3^{(p-1)/2}\equiv-1\pmod p$. Indeed any prime divisor $q$ of this odd $p$ must support an element of order divisible by $2^h$ and so $q\ge2^h+1>\sqrt p$. The first three added primes are $3\pmod4$ and the last two are $2\pmod3$. In the latter case $(p+1)/2$ is a composite multiple of 3; all of these primes are genuine anchors. The Pocklington checks similarly establish that for each prime divisor of a candidate its predecessor is divisible by a certified product exceeding the square root of the candidate. The Mersenne terminal is certified by the Lucas–Lehmer test. [Lucas–Lehmer theorem and proof](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/lucas-lehmer-test.pdf)

[verify_gap_witnesses.py](verify_gap_witnesses.py) verifies the primes, the exact dyadic costs, and all the displayed rational inequalities using only standard Python. The examples impose the path definitions and exact dyadic balance. For example the block $97+1=2\cdot7^2$ alone oversupplies the singleton 7, so these small deficiencies do not satisfy the exact odd budgets. An independent [infinite construction](CLOSED_LIMIT.md) imposes complete odd-source prime support in addition to the dyadic budget and explains what residual budget fails.

## Finite witnesses with full support closure, including the binary source

These examples additionally require every prime factor of $2^a+1$ and of every odd $p^{t_p}+1$ to belong to the selected support. The dyadic valuation is exact. The odd multiplicity equalities are individually tested and generally fail.

| Exact anchors | $a$ | Exact positive $2-\sigma^*(N)/N$ |
|---:|---:|---:|
| 7 | 15 | $4/147017$ |
| 8 | 18 | $4/106981877$ |
| 9 | 22 | $16/70520633$ |
| 10 | 25 | $4268/11319094009$ |

For any dyadically balanced deficient configuration write $\sigma^*(N)/(2N)=S/D$ in lowest terms. Both $S$ and $D$ are odd, whence $D-S\ge2$ and $2-\sigma^*(N)/N\ge4/D$. The first two closed examples attain equality in this denominator-dependent bound. In the seven-anchor example the missed target factors form $D=13\cdot43\cdot263$ and the excess supplies give $S=3^5\cdot5\cdot11^2=D-2$. The eight-anchor example has $D=71\cdot103\cdot14629$ and $S=D-2$.

[verify_closed_profiles.py](verify_closed_profiles.py) includes all exponents and verifies primality by trial division, the distinct anchor count, exact dyadic equality and the complete support of every individual source. It prints each nonzero odd valuation discrepancy and verifies the deficiency as a reduced rational. The samples were found by selecting dyadic exponents, closing their binary factors under odd sources with prescribed small exponents, and adding blocks whose odd source factors already belonged to that support. No optimality or exhaustion is inferred from that search.

The four finite support-closed examples also have kernel-checked Lean certificates. Each verifies trial primality of the odd bases, distinctness, anchor count, support closure in the form $p^t+1\mid\operatorname{rad}(N)^{16}$, the exact dyadic congruence, and the cross-multiplied deficiency. All four use kernel reduction and the axiom report is empty. [GapProfiles.lean](GapProfiles.lean) · [Lean output](GAP_PROFILES_LEAN_LOG.txt)
