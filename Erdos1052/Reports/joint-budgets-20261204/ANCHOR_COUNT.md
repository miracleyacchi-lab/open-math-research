# A stretched exponential cost in anchors for moving repeated primes

Let $R$ be the smallest odd prime whose exponent in a unitary perfect $N$ is at least two, assuming such a prime exists. Let $m$ be the number of odd anchors, counting a repeated prime or a singleton whose half-shift is not an odd prime. There are absolute constants $c>0$ and $R_0$ such that
$$
                 R\ge R_0\quad\Longrightarrow\quad m\ge\exp(R^c).
$$
In particular $a+1\ge m$ gives the same lower bound on $a+1$. This applies to unboundedly many repeated bases with arbitrary exponents. In the reverse direction it guarantees a repeated odd prime $\ll(\log(2+m))^{1/c}$. It does not impose an upper bound on $m$.

**A positive mass of non-Mersenne leaves.** Draw an edge from each singleton to one singleton child whenever it has such a child; exact valuation at singleton targets precludes two incoming suppliers. Strict descent therefore partitions the singleton primes into disjoint chains whose starts (bottoms) have $p+1$ supported on 2 and repeated primes. Call these bottoms leaves and write $\mathcal L$ for the non-Mersenne leaves. Each contributes at most $(p+1)/(p-1)$ in abundance over its entire chain, hence at most $2/(p-1)\le3/p$ in log abundance. The other chains start at Mersenne primes.

There exists an absolute $\eta>0$ such that $\sum_{p\in\mathcal L}1/p\ge\eta$ when $R$ is sufficiently large. Here are the details relating this assertion to the [pure singleton gap](SQUAREFREE_GAP.md). Singleton primes at most $Y=\lfloor R/2\rfloor$ form a complete downward-closed set away from 2 with no incoming multiplicity exceeding one, because all their odd children are smaller and no odd repeated base is that small. Its abundance $F_Y$ is strictly below $T_a=2/(1+2^{-a})$. The finite certificates at $T_a$ for $1\le a\le43$ and at 2 for $a\ge44$ yield $T_a-F_Y\ge 10^{-12}-2^{-42}$ uniformly. Consequently $\log(T_a/F_Y)\ge (10^{-12}-2^{-42})/2$. Each repeated base contributes at most $1/r^2$ to this logarithmic gap, of combined size $O(1/R)$. The parts above $Y$ of chains starting at Mersenne leaves $p\le Y$ cost $O((\log Y)/Y)$: there are at most $\log_2(Y+1)$ such starts, and their tails start above $Y$. Chains starting at Mersenne primes above $Y$ cost $O(1/Y)$ by the geometric sum over Mersenne exponents. Dropping these costs leaves the asserted positive mass at non-Mersenne leaves. All constants are independent of the number of hubs or the choice of child edges.

**A mixed sieve bound.** For $x\ge R\ge3$ every such leaf $p\in[x,2x]$ is prime, and $p+1$ has no odd prime factor smaller than $R$. Hence
$$
 \#\{p\in\mathcal L:x\le p\le2x\}\ll\frac{x}{\log x\log R}.
$$
For completeness, put $z=x^{1/16}$, $D=\lfloor\sqrt{x}\rfloor$. On odd primes $\ell\le z$ omit 0, and also omit $-1$ if $\ell<R$. Write $\nu(\ell)$ for the number of omitted residues. The large sieve for omitted classes bounds the count by $(O(x)+D^2)/G(D)$ where $G(D)=\sum_{d\le D}^{\rm sf}\prod_{\ell\mid d}\nu(\ell)/(\ell-\nu(\ell))$ on these primes. At least half of the full Euler product occurs for $d\le D$ for $x$ large: randomize independent inclusion with probability $\nu(\ell)/\ell$, and the expected log divisor is at most $2\log z+O(1)$. The Euler product is $\gg\log z\log\min(R,z)$ by Mertens, since the second omitted class contributes another logarithm. Also $\log\min(R,z)\ge(\log R)/16$. Adjust absolute constants for small $x$. [Large sieve, Yamada, Lemma 1](https://math.colgate.edu/~integers/u91/u91.pdf) · [Mertens estimates](https://www.ams.org/bookstore/pspdf/gsm-160-prev.pdf)

**From mass to the anchor count.** A non-Mersenne leaf is an anchor except possibly when $p=2r-1$ for a repeated odd prime $r$. There is at most one such exception per repeated prime. Hence $|\mathcal L|\le2m$. Since $p+1$ is an even multiple of some $r\ge R$, $p\ge2R-1$. With $Y=(m+R)^2$, the leaves above $Y$ cost at most $2m/Y$. Summing the sieve estimate dyadically from $R$ to $Y$ now gives
$$
 \eta\le \frac{2m}{Y}+O\left(\frac{1+\log(\log(2Y)/\log R)}{\log R}\right).
$$
The first term tends uniformly to zero. For some absolute $c_0>0$ and all large $R$, $\log(2Y)\ge R^{c_0}\log R$, implying the displayed theorem, for instance with any smaller fixed $c$. An independent reviewer checked both the uniform sieve and the cardinality bound. [Further restriction on an individual repeated prime](ROUGH_LEAVES.md)
