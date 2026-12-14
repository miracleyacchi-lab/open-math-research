# Erdős 1052 — An all-order frontier area bound from the terminal five-adic carry

2026-12-14 • M/O, paper proof using the p-adic Subspace Theorem. No bound is assumed on forest size, branching, ordinary labels, or exponent parity. This is not an absolute bound on a or a full solution.

## 1. The uniform statement

Assume the exact single-five equation
$$
 (2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 = 2^{a+1}5^e\prod_{p\in P}p
$$
with $a,e\ge1$ and distinct ordinary primes $p$ outside $2,5$. Every ordinary prime has a unique supplier, with multiplicity one; an ordinary supplier is larger than its child. Thus the ordinary primes form two forests $\mathcal{F}_2,\mathcal{F}_5$ rooted at ordinary factors of the two source numerators. Put
$$
 X=v_5(2^a+1)+\sum_{p\in \mathcal{F}_2}v_5(p+1),\qquad
 Y=\sum_{p\in \mathcal{F}_5}v_2(p+1).
$$
The direct factor 2 from $5^e+1$ is NOT counted in $Y$. By cancellation the ratios $(1+2^{-a})\prod_{\mathcal{F}_2}(1+1/p)=5^X/2^Y$ and $(1+5^{-e})\prod_{\mathcal{F}_5}(1+1/p)=2^{Y+1}/5^X$ are strictly between 1 and 2, so $Y=\lfloor X\log_2 5\rfloor$.

Choose **any** ordering of the $m$ vertices of $\mathcal{F}_5$ with suppliers before children. Start with the set of roots as frontier. At step $i=0,\ldots,m-1$, replace the selected frontier label $p_i$ by its children. Put
$$
 D_i=\prod_{\text{other current frontier labels }p}p,\qquad
 b_i=\log_2 D_i,\qquad A=\sum_{i<m}b_i .
$$
An empty product is 1. All logarithms in estimates are binary.

**Theorem.** Uniformly over all such solutions and all their orderings, as $X\to\infty$,
$$
 \boxed{(e-X)\log_2 5 \ \le\ A+o(Y^2+A).}                 \tag{1}
$$
Precisely, for every $\eta>0$, the right side may be replaced by $A+\eta(Y^2+A)$ for all sufficiently large $Y$ depending only on $\eta$. The threshold furnished here is ineffective.

In particular, on any sequence with $X\to\infty$ and $e\ge\delta X^2$ for some fixed $\delta>0$, **every** order has
$$
 A\ge (1-o(1))(e-X)\log_2 5,\qquad
 \max_i \log_2 D_i\ge (1-o(1)) (e-X)\log_2 5/Y.             \tag{2}
$$
Indeed $m\le Y$ and $Y^2=O_\delta(e-X)$; move the small multiple of $A$ to the other side. If any order instead has $A=o(Y^2)$, then $e=o(X^2)$.

**All odd prime exponents, including unrestricted branching.** With odd $e>1$, the base root 3 is isolated: $3\mid5^e+1$ and $3+1=4$. One may process the other roots and all descendants of $(5^e+1)/6$ first, then 3, so that deleting the base 3 from the frontier calculation changes $A$ by at most $Y\log_2 3$. Thus (1)–(2) still hold on that quotient forest alone. For prime $e$ it is the entire non-base packet $\Phi_{2e}(5)$. In particular, if this packet is just one path, then $e=o(X^2)$, sharpening the previous $O(X^2)$ bound for two five-source leaves. More generally take any root-to-leaf path in the quotient and process it first. If the product of the other roots and of all siblings branching off this path has logarithm $o(X)$, the same subquadratic conclusion holds: while on the path all omitted frontier products divide this side product, and afterwards the full frontier product can only decrease since the children of $p$ have product at most $(p+1)/2<p$. No bound on the number or shape of side trees is required. Equivalently, on the escape sequences in (2) the logarithm of that side product is at least $(1-o(1))(e-X)\log_2 5/Y$ for **every** such path.

## 2. Positive integral carry

Let $h_i=v_2(p_i+1)\ge1$, $w_i=v_5(p_i+1)$, $H_i=\sum_{j<i}h_j$, $W_i=\sum_{j<i}w_j$, $R_i$ the product of the current frontier before step $i$. Thus $R_i=p_iD_i$, $R_0=(5^e+1)/2$, $R_m=1$, $H_m=Y$, $W_m=e-X$ and
$$
 R_i+D_i=2^{h_i}5^{w_i}R_{i+1}.
$$
Consequently the integers $s_i=2^{1+H_i}R_i-5^{e-W_i}$ satisfy
$$
 s_0=1,\qquad 5^{w_i}s_{i+1}=s_i+2^{1+H_i}D_i,\qquad
 s_m=2^{1+Y}-5^X.
$$
They are positive by the recurrence and odd by the formula. Set $l_i=\log_2 s_i$ and
$$
 g_i=w_i\log_2 5+l_{i+1}-l_i=\log_2(1+2^{1+H_i}D_i/s_i).
$$
In particular $g_i\le b_i+Y+1$ since $H_i\le Y-1$, and $g_i\le b_i+1$ whenever $l_i\ge Y$. Crucially,
$$
 (e-X)\log_2 5\le\sum_i g_i,
$$
as $s_0=1$ and $s_m\ge1$. The $D_i$ need not be bounded or monotone.

## 3. A fixed-window lemma including degeneracies

For fixed positive integers $k,K$ there is a threshold $h_0(k,K)$ such that for every segment $[i,i+t)$ of length $1\le t\le k$, if $H_i\ge h_0$, $b_j\le KY$ throughout the segment, and $l_i\le(K+2)Y$, then
$$
 (W_{i+t}-W_i)\log_2 5 \le l_i+\sum_{j=i}^{i+t-1} b_j + Y.       \tag{3}
$$
The additive $Y$ can be replaced by any fixed positive multiple with a changed threshold. We need only (3).

Use the rational-coefficient p-adic Subspace Theorem (Schlickewei). For a fixed finite set of places containing infinity and a fixed independent system of $d$ rational linear forms at each place, the nonzero integer vectors for which the product of all absolute values of the forms is at most $\|\mathbf{x}\|_\infty^{-\varepsilon}$ are contained in finitely many proper rational subspaces. A primitive-vector version suffices: dividing by the common gcd cannot increase this product, since the product of the absolute values of a nonzero integer over these places is at least one, and division decreases the norm. See [Schlickewei, JNT 9 (1977), 381–392](https://doi.org/10.1016/0022-314X(77)90073-7), and the precise rational specialization [Varjú, Diophantine Analysis, Lent 2026, Theorem 7, p. 6](https://www.dpmms.cam.ac.uk/~pv270/diophantine.pdf#page=6) or [Evertse, The p-adic Subspace Theorem, §1, equation (1.1), r=n](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1).

Suppose (3) fails along a sequence with $H_i\to\infty$; pass to a constant $t$. Define
$$
 x_j=2^{1+H_j}D_j5^{W_j-W_i}\quad(i\le j<i+t).
$$
Then $s_i+\sum_jx_j=5^{W_{i+t}-W_i}s_{i+t}$. The vector $(s_i,x_i,\ldots,x_{i+t-1})$ has max norm at most $2^{c(k,K)Y}$ for a fixed $c$. Indeed for all subsegments starting at $i$, telescoping $g_j\le b_j+Y+1$ bounds their cumulative five-charge times $\log_2 5$ by $l_i+k(K+2)Y$.

The $x_j$ may satisfy identities. Choose a rational subspace of **minimum dimension containing infinitely many of the $t$-tuples of the $x_j$ alone**, and restrict to that subsequence. Take a subset of coordinates indexed by $J$ which projects that subspace isomorphically onto $\mathbb Q^{|J|}$. We have $|J|\ge1$, and there are fixed rationals $c_j$ with $\sum x_j=\sum_{j\in J}c_jx_j$. No fixed nonzero rational linear relation on the selected $x_j$ can hold infinitely often by minimality. Nor can such a relation include $s_i$ with a nonzero coefficient: clear denominators, use the oddness of $s_i$ and the divisibility of every $x_j$ by $2^{1+H_i}$.

Apply the theorem to $(s_i,(x_j)_{j\in J})$, using the coordinate forms at infinity and 2, and at 5 replacing only the $s_i$ form by $s_i+\sum_{j\in J}c_jx_j$. The forms at 5 are independent as the coefficient of $s_i$ is one. Neither the labels nor any varying coefficient occurs in the forms; the places are fixed at $\{\infty,2,5\}$. Since each selected $x_j$ contributes exactly $D_j$ over the three places, the product is at most
$$
 s_i\, 5^{-(W_{i+t}-W_i)}\prod_{j\in J}D_j < 2^{-Y}
$$
by failure of (3). This is at most the norm to the power $-1/c(k,K)$. The theorem gives a fixed rational relation infinitely often, contrary to the preceding paragraph. This proves (3), uniformly over the global solutions and their orderings.

## 4. Removing the maximum-frontier hypothesis

One cannot simply assume $b_i=O(Y)$, or bound the start of every block by a single enormous past cofactor. We amortize the logarithm of the carry and choose a scale.

Fix an integer $J_0>0$. For $K=1,2,\ldots,2^{J_0-1}$ running only over powers of two, let $n_K$ count indices with $b_i>KY$. Summing a geometric series separately for each $i$ gives $\sum_K K Y n_K\le2A$. Choose one of these finitely many $K$ with $KY n_K\le2A/J_0$. Call those $n_K$ indices large. Their total excess $\sum(g_i-b_i)$ is at most $2Y n_K$.

There are at most $n_K+1$ remaining runs. In each run skip the initial rows until the first with $l_i\le Y$; the skipped rows have total excess at most $m\le Y$ over all runs. After that first small carry, all carries through the end of the run, including its outgoing carry, have logarithm at most $(K+2)Y$. Indeed, discarding the divisors $5^{w_j}$ gives an upper bound $2^Y+2^{KY}\sum_j2^{1+H_j}\le2^Y+2^{KY+Y+1}\le 2^{(K+2)Y}$ for $Y\ge2$, since the $H_j$ are distinct in $[0,Y-1]$.

In these remaining portions skip rows with $H_i<h_0(k,K)$, costing at most $2h_0(k,K)Y$ in total excess. Split each remaining run into consecutive blocks of length $k$ and a possible shorter last block. There are at most $Y/k+n_K+1$ blocks. By (3) and telescoping the $l_i$, each block has excess at most $(K+3)Y$. Hence
$$
 \sum_i(g_i-b_i)
 \ \le\ (K+5)Y n_K + (K+3)Y^2/k
     + (K+4+2h_0(k,K))Y
 \ \le\ 12 A/J_0 + (2^{J_0-1}+3)Y^2/k + O_{J_0,k}(Y).
$$
The last constant is uniform by taking the largest threshold over the finite list of $K$. Take $J_0$ large first, then $k$ large, then $Y$ large. This proves (1).

## 5. What this does and does not settle

For the one-path quotient the previous [leaf-path contraction](../leaf-path-contraction-20261214/PROOF.md) gave a quadratic upper estimate. Here the coefficient of $X^2$ vanishes in that case, and the full area inequality also applies to arbitrary branching. The [fixed-window growth estimates](../astra-ultra-integrated-20261214/H2_GROWTH.md) instead bound growth in the number of vertices. We use neither their certificate nor an unproved 3-Higgs condition. The argument requires no prime distribution hypothesis and no finite scan.

[H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2) asks for an absolute cap on $a$, not this inequality. Escapes with large frontier area, subquadratic $e$ relative to $X$, and unrestricted fixed $e$ remain open. No formalization, official checking or submission is asserted.
