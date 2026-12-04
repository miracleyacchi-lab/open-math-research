# A power lower bound for the five-source deficit at bounded charged width

Let $U$ be the closure of $5^e+1$, expanding each ordinary prime $p\ne2,5$ once via $p+1$, including repeated incoming occurrences when taking valuations. Write $h_p=v_2(p+1)$, $w_p=v_5(p+1)$, $W=\sum_U w_p$, $H=\sum_U h_p$, and $d=e-W$. For each $p$ choose one incoming occurrence, leaving a rooted forest after the others are frozen at their actual prime values. The choice may depend on the entire closure. Let $r$ count its positively charged vertices, those with $w_p>0$. Let $L$ be the largest number of pairwise incomparable positively charged vertices in its ancestor order. If $r>0$, then
$$
 e\le (3d+1)\,(1+r/L)^L, \qquad r\le H\le (\log5/\log(3/2))d.       \tag{1}
$$
When $r=0$, $e=d$. In particular, bounded $L\le L_0$ forces $d\gg_{L_0} e^{1/(L_0+1)}$. Along any sequence satisfying $e\to\infty$ and $d=O(\log e)$, every admissible marking must instead have $L\gg d$. This applies also to closures containing collisions and arbitrarily large ordinary labels.

Let $c_p$ count all incoming factors at $p$ and $D=\prod p^{c_p-1}$. Cancellation gives the [one-source valuation inequality](../supply-and-anchors-20261204/EVEN_SUPPLY.md)
$$
 d\log5\ge H\log(3/2)+\log D+\log(5/3).
$$
In particular $d\ge1$ and $r\le|U|\le H$. Encode the marked expansion by integral polynomials
$$
 P_p(X)=2^{h_p}E_p X^{w_p}\prod_{v\ \mathrm{chosen\ child\ of}\ p}P_v(X)-1,
 \qquad G(X)=2E_0\prod_{p\ \mathrm{chosen\ root}}P_p(X)-1,
$$
where $E_0, E_p$ are the frozen positive integer products, with $E_0\prod E_p=D$. Then $G(5)=5^e$, all nonconstant coefficients of $G$ are even, and its constant coefficient is odd. Its degree is at most $W<e$. If $\|G\|_1$ denotes the sum of the absolute values of its coefficients, polynomial multiplication and the triangle inequality give
$$
 \|G\|_1\le 3(3/2)^{|U|}2^H D, \qquad \log_5\|G\|_1\le3d+1. 
$$
For the first bound at each vertex the propagated product majorant is at least two before the subtraction by one, and the root expression costs at most three times the product of its ordinary majorants. The second follows from $|U|\le H$ and $\log3<3\log(3/2)$.

In a fully expanded monomial, acquiring $X^{w_p}$ at any vertex requires having selected the multiplicative term at every ancestor. Thus the positively charged elements selected by any such monomial form an ancestor-closed set in the induced order on the $r$ charged vertices. Cancellation or equal weighted sums can only reduce the number $M$ of exponents with nonzero coefficient. This induced order is again a rooted forest: use the closest charged ancestor as parent when one exists. Its maximally deep elements form an antichain, and their count equals $L$, since incomparable elements have disjoint nonempty sets of such descendants. Partition the forest into $L$ chains by retaining one outgoing edge at each nonterminal vertex. Each resulting path ends at a distinct terminal. If the chain sizes are $r_i$, an ancestor-closed set selects a prefix on each, so
$$
 M\le\prod_{i=1}^L(1+r_i)\le(1+r/L)^L.
$$

Order the actual exponents $0=s_0<s_1<\cdots<s_{M-1}$ and put $s_M=e$. For each $i<M$ the integer obtained by evaluating the prefix of $G$ up through degree $s_i$ at 5 is odd and thus nonzero. It is divisible by $5^{s_{i+1}}$, since the omitted terms and $G(5)$ both are. Its absolute value is at most $5^{s_i}\|G\|_1$. Therefore $s_{i+1}-s_i\le\log_5\|G\|_1$. Adding the $M$ gaps proves (1). The estimate $2^r$ which ignores ancestor relations can be much larger than the number of positive exponent supports in a tall forest.

For fixed $L$ substitute $r\ll d$ into (1). For the last assertion first note that $e\to\infty$ forces $d\to\infty$ by (1) or the original single-source bound. If $L=o(d)$ then $L\log(1+O(d/L))=o(d)$, giving $\log e=o(d)$, contrary to $d=O(\log e)$; the same contradiction on subsequences proves the claimed positive lower ratio. In a paired closure write $X$ for all five-charge from the binary side, including $v_5(2^a+1)$, and $Z$ for the five-charge of vertices shared by the two closures. Meeting the weak five-budget requires $d\le X-Z$. Thus $L\le L_0$ forces $X-Z\gg_{L_0} e^{1/(L_0+1)}$, whether or not the two-budget balance is exact. This does not exclude sequences with broad charged antichains.


[Exact controls](verify_width_and_gaps.py) evaluate all integer polynomial coefficients on the certified five-source closures for exponents 1 through 20 and 43, taking both the least and greatest available parent at every vertex. All 42 marked forests satisfy the coefficient parity, norm, individual gaps, support counts and width bound. The five known unitary perfect integers pass their defining integer equation and the applicable single-source controls.

## Self-return width at any repeated odd source

For any odd prime $q^t\parallel N$ in a unitary perfect number, choose 2 and all repeated odd primes as hubs, including $q$, and expand only the singleton tree of $q^t+1$. If $q$ is a singleton, one may designate it as an additional hub. Every other singleton belongs to its unique source tree, since its incoming occurrence is unique and a singleton supplier strictly exceeds its child. Define $d=t-W$ for the total $q$-valuation $W$ returning from the tree, and define $r,L$ using positively $q$-charged singletons there. By the exact global budget, $d$ is precisely the total incoming $q$-valuation from all other source trees. With $k=v_2(q^t+1)$ and $E$ the product of all outgoing powers of foreign odd hubs, the identity
$$
 q^d=\frac{2^{k+H}E}{(1+q^{-t})F},\qquad
 F=\prod_{p\text{ in the tree}}(1+1/p)
$$
gives $d\log q\ge(k+H)\log(3/2)+\log E$ using $F\le(4/3)^H$ and $k\ge1$. The root polynomial now has first coefficient factor $2^k E_0$, and foreign hub factors throughout are frozen in the integer coefficients. The norm satisfies $\|G\|_1\le 2(3/2)^{|U|}2^{k+H}E$, so $\log_q\|G\|_1\le3d+1$. It has odd constant coefficient and all other coefficients even. The identical ideal-count argument yields
$$
 t\le (3d+1)(1+r/L)^L,\qquad r\le (d\log q)/\log(3/2)
$$
for $L>0$, while $t=d$ for $L=0$. Thus an upper bound $L_0$ on self-return width forces $(1+d)^{L_0+1}(\log(2q))^{L_0}\gg_{L_0} t$ at each such hub without any bound on the number of other repeated primes in $N$. [Earlier arbitrary-base loss](../supply-and-anchors-20261204/EVEN_SUPPLY.md)

The exact verifier additionally tested 96 marked forests over bases 3, 7, 11 and 13 and exponents 1 through 6, both with and without freezing 5 as a foreign hub.
