# A power saving for exceptional primes under a quadratic child budget

Consider odd-$e$ FiveSupport H2, with $a=2s$. For each prime $q\mid s$ in the two exceptional residue classes $67,3649\bmod5000$, write $M_{2,q}$ for the product of the immediate ordinary-child products of the true roots of $\Phi_{4q}(2)=(4^q+1)/5$. Fix $C>0$. Let $\mathcal E_C$ be the set of distinct such primes arising from at least one exact solution with $M_{2,q}\le Cq^2$.

**Theorem.** There exists an absolute $\beta<1$, independent of $C$, such that
$$
 \#\{q\in\mathcal E_C:q\le x\}\ll_C x^\beta.
$$
In particular $\sum_{q\in\mathcal E_C}q^{-\gamma}$ converges for every $\gamma>\beta$. No numerical value of $\beta$ is computed. This improves the previous zero relative density conclusion to a fixed power saving. It still permits infinitely many primes.

## A single set containing every possible ordinary label

Define a set $\mathcal P$ of primes by increasing recursion. Include $2,3,5$. A prime $p>5$ belongs if and only if $p\equiv1\bmod3$ and every prime factor of $p+1$ belongs to $\mathcal P$. Every prime factor of the even integer $p+1$ is smaller than $p$ for $p>5$, so this is well-defined. We allow repeated factors in this recursion; it is an upper envelope for actual forests.

In odd-$e$ H2 the source $5^e+1$ already supplies the ordinary prime 3. Uniqueness of its supply excludes any other ordinary label $\ell\equiv2\bmod3$, since its factor $\ell+1$ would supply 3 again. All ordinary factors of any ordinary label's successor belong to the exact support, and the exceptional factors are 2 and 5. Induction therefore shows that every label of every such solution lies in the *same* $\mathcal P$. In particular, $11\notin\mathcal P$. This uses disjointness from the five-source supply even when considering a binary root.

We prove that for an absolute $\sigma$ with $0<\sigma<1$,
$$
 \sum_{p\in\mathcal P}p^{-\sigma}<\infty. \tag{1}
$$
The matrix method below adapts Kevin Ford's prime-chain argument. His published theorem assumes closure under divisors of $p-1$. Here the transition is $p=m r-1$, and the forbidden residue for a missing prime is $-1$. The following derivation verifies this different sign and allows the three initial seeds. [Ford, *Sieving very thin sets of primes, and Pratt trees with missing primes*, especially Lemmas 3.4 and 4.1–4.2](https://arxiv.org/pdf/1212.3498).

### Harmonic convergence

If $p\in\mathcal P$, $p>5$, then $p+1$ avoids every prime $\ell>5$ with $\ell\equiv2\bmod3$. For $p$ in $[x,2x]$, sieve out the residue 0 at primes $5<\ell\le z=x^{1/16}$, and also the residue $-1$ at those $\ell\equiv2\bmod3$. The number $\nu(\ell)$ of excluded residues is 1 or 2. With $L=\lfloor\sqrt x\rfloor$, the large sieve for omitted residue classes gives an upper estimate $(x+L^2)/G(L)$, where $G(L)$ is the sum over squarefree $d\le L$ of $\prod_{\ell\mid d}\nu(\ell)/(\ell-\nu(\ell))$ supported on the sieving primes.

To bound $G(L)$, form a random divisor of their product by including $\ell$ independently with probability $\nu(\ell)/\ell$. The expected log divisor is at most $2\log z+O(1)$ by Mertens' first theorem. Thus for large $x$ at least half the mass has $d\le L$. Consequently $G(L)\ge \tfrac12\prod_\ell(1-\nu(\ell)/\ell)^{-1}$. The reciprocal prime sum in the fixed class 2 modulo 3 is $\frac12\log\log z+O(1)$, while the unrestricted sum is $\log\log z+O(1)$. This proves
$$
 \#\{p\in\mathcal P:x\le p\le2x\}\ll x/(\log x)^{3/2}.
$$
Summing dyadic reciprocal contributions gives $\sum_{p\in\mathcal P}1/p<\infty$. In particular for the multiplicative semigroup $\mathcal T$ of positive integers with all prime factors in $\mathcal P$,
$$
 B:=\sum_{m\in\mathcal T}m^{-1}
 =\prod_{p\in\mathcal P}(1-1/p)^{-1}<\infty .
$$
[Large sieve for omitted classes, Yamada, Lemma 1](https://math.colgate.edu/~integers/u91/u91.pdf#page=5). The fixed-progression Mertens estimate also follows by partial summation from the prime number theorem in a fixed arithmetic progression with its classical error term.

### Strict contraction at exponent one

For $y\ge11$ let $Q=\prod_{\ell\le y}\ell$ be the primorial. Let $U$ consist of units $a\bmod Q$ with $a\not\equiv-1\bmod\ell$ for every $\ell\le y$ outside $\mathcal P$. Every $p\in\mathcal P$ with $p>y$ has a class in $U$. For $a,b\in U$, define a nonnegative matrix
$$
 T(a,b)=\sum_{\substack{m\in\mathcal T\\am-1\equiv b\bmod Q}}m^{-1}.
$$
Each entry converges. For a column $b$, put $d=(b+1,Q)$ and $u=(b+1)/d$ using any fixed integer representative. The integer $d$ is even, every prime factor of $d$ belongs to $\mathcal P$, and $(u,Q/d)=1$. In any solution for $a,m$, $(m,Q)=d$ since $a$ is a unit, so $m=dk$ with $k\in\mathcal T$ and $(k,Q/d)=1$. Then $ak\equiv u\bmod Q/d$. For each such $k$ there are at most $\varphi(d)$ admissible $a$: one value modulo $Q/d$ and at most all its unit lifts modulo $d$, since $Q$ is squarefree.

Because $11\notin\mathcal P$, one has $11\mid Q/d$ and $u\not\equiv0\bmod11$. The order of 2 modulo 11 is 10, as $2^5=-1\bmod11$ and $2^2\ne1\bmod11$. Choose $0\le j\le9$ with $2^j\equiv-u\bmod11$. The candidate $k=2^j$ belongs to $\mathcal T$, is coprime to $Q/d$ since $2\mid d$, and would require $a\equiv-1\bmod11$. Thus this entire term is absent. We obtain
$$
 \sum_{a\in U}T(a,b)
 \le\frac{\varphi(d)}d
 \left(\sum_{\substack{k\in\mathcal T,\;\gcd(k,Q/d)=1}}\frac1k-2^{-9}\right)
 \le\prod_{\substack{p\in\mathcal P\\p>y}}(1-1/p)^{-1}-2^{-9}/B. \tag{2}
$$
In the main Euler product the factors for $p\mid d$ cancel $\varphi(d)/d$, and $\varphi(d)/d\ge 1/B$. The right side is independent of $b$ and tends to $1-2^{-9}/B$. Fix $y$ sufficiently large, and fix a constant $\rho<1$ strictly larger than every column sum. Fix also $c$ with $\rho<c<1$.

### Passing through the exponent one

Write $F=|U|$. If $U$ is empty, $\mathcal P$ is finite and (1) is immediate. Otherwise choose $\delta>0$ with $F\delta<1/2$ and $8BF^2\delta<(1-c)/2$. Choose a large integer $X_0>y$ so that
$$
 (1+1/X_0)\rho<c,\qquad
 \sum_{\substack{p\in\mathcal P\\p>X_0}}1/p < (1-c)\delta/4 .
$$
Let $\mathcal T_0$ be the semigroup supported on the finite set $\mathcal P\cap[1,X_0]$. For $0<t\le1$, define
$$
 Z(t)=\sum_{\substack{p\in\mathcal P,\ p>X_0\\p+1\in\mathcal T_0}}p^{-t},\qquad
 T_t(a,b)=\sum_{\substack{m\in\mathcal T_0\\am-1\equiv b\bmod Q}}m^{-t}.
$$
Both sums are continuous near 1 by domination by a fixed constant times $\sum_{m\in\mathcal T_0}m^{-1/2}<\infty$. So is this semigroup's full $t$-sum. By (2) and the choice of $X_0$, choose $\sigma<1$ sufficiently close to 1 that
$$
 Z(\sigma)<(1-c)\delta/2,\quad
 (1+1/X_0)\max_b\sum_a T_\sigma(a,b)<c,\quad
 \sum_{m\in\mathcal T_0}m^{-\sigma}<2B.
$$

For an integer cutoff $X\ge X_0$, put $V_X=\max_{b\in U}\sum_{X_0<p\le X,\ p\in\mathcal P,\ p\equiv b\bmod Q}p^{-\sigma}$. We prove by induction that $V_X\le\delta$. For $p\le X$ in the sum, classify $p+1$ by the number of its factors from $\mathcal P\cap(X_0,\infty)$ counted with multiplicities.

* With zero such factors the contribution is at most $Z(\sigma)$ in each column.
* With one, write $p=m r-1$ with $m\in\mathcal T_0$ and $X_0<r<p$. The weight is at most $(1+1/X_0)m^{-\sigma}r^{-\sigma}$. Summing over the input residue of $r$ gives at most $cV_{X-1}$ in each column.
* With $j\ge2$ such factors, all are at most $X-1$ since $p+1$ is even and $p>5$. Overcount by all ordered lists and multiply by the $\mathcal T_0$-sum. Summing over $j\ge2$ and dropping residue restrictions bounds the contribution in any column by
$$
 (1+1/X_0)\,2B\,\frac{(F V_{X-1})^2}{1-F V_{X-1}}
 \le 8BF^2\delta^2 .
$$

Here $(p+1)^\sigma/p^\sigma\le1+1/X_0$. The three bounds sum to at most $\delta$. Since $V_{X_0}=0$, the induction holds at every cutoff. Taking the limit gives (1) because $F$ is fixed and finite. In particular $\#\{p\in\mathcal P:p\le z\}\ll z^\sigma$.

## The one possible exceptional path for either parity of the exponent of 5

In every exact FiveSupport forest, with either parity of $e$, all ordinary labels outside the same set $\mathcal P$ lie on at most one directed path. In particular among any mutually incomparable ordinary labels at most one can be outside $\mathcal P$.

Indeed, there is at most one ordinary prime $b>5$ with $b\equiv2\bmod3$, since two such labels would both supply the ordinary prime 3 by their successors, whereas 3 has valuation at most one on the right of the exact balance. If there is no such $b$, increasing induction places every label in $\mathcal P$. Otherwise an ordinary $p\notin\mathcal P$ either equals $b$ or has an ordinary child outside $\mathcal P$ by its defining recursion. The seeds include 2, 3 and 5. Descent reaches $b$, and uniqueness of the supplier of every ordinary prime makes its chain of ancestors a single path. For a parent $p$ and ordinary child $r$, evenness of $p+1$ gives $p-1\ge2(r-1)$. Consequently the portion of that path above $Y\ge2$ has reciprocal sum at most $2/(Y-1)$. Together with (1) this gives a uniform ordinary abundancy tail $\sum_{p>Y}\log(1+1/p)\ll Y^{\sigma-1}$ in any exact FiveSupport forest. For individual forests the stronger $O((\log Y)^2/Y)$ estimate was already proved in [ledger K25](../../LEDGER.md). The structural conclusion concerns the same prime set across all solutions and permits one exception per antichain.

## Exceptional packet count

For an exceptional index, the proved first-layer identities give a true zero-charge root $p_0=1+12kq$, $J_0=1+6kq$, $k\ge1$, in the uncharged factor $N_q$. Every other true root has $5^{w_p}J_p\ge6q+1$. Since $J_0J_p\le Cq^2$, each of these satisfies $5^{w_p}>36k/C$. In particular $k<Cq/6$. The charged factor $D_q$ is $-1\bmod5$. These assertions and the two exceptional residues are justified in the [paired-adic proof](../paired-adic-growth-20261204/GAUDRON.md) and its [two-low-root extension](../paired-adic-growth-20261204/TWO_LOW_ROOTS.md).

Consider a dyadic interval $K\le k<2K$. For $K$ beyond a constant depending on $C$ choose $h=\lfloor\log_5(36K/C)\rfloor\ge1$. Every root other than $p_0$ is $-1\bmod5^h$. Thus
$$
 D_q\equiv-1\bmod5^h,\qquad N_q\equiv\pm(1+12kq)\bmod5^h .
$$
At fixed $q\bmod8$ the exact isometry $v_5(D_f-D_g)=v_5(f-g)$ for positive different indices congruent modulo 8 implies that $D_q\equiv-1$ selects at most one $q\bmod 8\cdot5^h$. This uses the [signed first-layer isometry](../squarefree-signed-20261204/README.md). There are at most two such index classes in total. Each determines $N_q\bmod5^h$, since the sign and powers of 2 in its definition are unchanged modulo $5^h$ on a progression modulo $8\cdot5^h$. As $12q$ is a 5-adic unit, each choice of sign determines $k\bmod5^h$. Hence at most $O_C(1)$ values of $k$ occur in the interval, because $5^h\asymp_C K$. For the finitely many smaller intervals, the trivial count of their $k$ values is also $O_C(1)$.

For each such $k$ and $q\le x$, the actual source divisor $p_0=1+12kq\in\mathcal P$ is at most $1+24Kx$ and determines $q$ injectively at fixed $k$. By (1) this bounds the contribution per dyadic interval by $O_C((Kx)^\sigma)$, including intervals with bounded $K$. For large $K$ there is also the congruence bound $O_C(x/K+1)$ on that entire interval, since the two possible $q$ progressions are common to all its $k$. Split at $K=x^{(1-\sigma)/(1+\sigma)}$. The lower geometric sum and the upper geometric sum are each $O_C(x^{2\sigma/(1+\sigma)})$, apart from $O_C(\log x)$ from the unit terms, since $k<Cx/6$. This proves the theorem with $\beta=2\sigma/(1+\sigma)<1$. Repeated counting of an index with several choices of forests or of a zero-charge root only enlarges the upper bound.

The argument uses divisibility by the signed source to identify the actual prime $p_0$ and its ordinary children; arbitrary integers $1+12kq$ cannot be counted using (1). It does not show that every compatible index produces a prime divisor or a unitary perfect number. It gives no absolute bound on $M_2$, $q$, or the exponent of 2. Neither the universal thin-prime theorem nor this counting result has been formalized in Lean.
