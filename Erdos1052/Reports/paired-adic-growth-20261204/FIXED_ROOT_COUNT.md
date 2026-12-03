# Root counts from successive replacement of exact source factors

All logarithms are natural. These are conditional growth restrictions for the exact two-source forest. The prime exponents and child products have no known uniform upper bound.

## 1. A fixed number of roots forces exponential direct-child product

Write $N=b^n$, $b\in\{2,5\}$, $S_f=\{2,5\}$, and
$$
 N+1=d\prod_{i=1}^t p_i,\qquad 3\le p_1<\cdots<p_t,
 \qquad M=\prod_{i=1}^t J_i .
$$
Here the $p_i$ are the ordinary true roots and $J_i$ is the factor of $p_i+1$ coprime to 10, with multiplicities. Write $z_{S'}$ for the factor of a positive integer $z$ coprime to 10. In H2, $d=5^{v_5(2^a+1)}\le25$ on the binary side and $d=2$ on the five side. Thus $M=M_2$ on the binary side. On the five side this definition includes the base root as well, multiplying the usual $M_5$ by respectively 1, 7 or 157 when the odd part of $e$ is multiplied by 1, 2 or 4. Use $t\ge1$ below. If $t=0$, then $N+1=d\le25$.

Put $P_0=1$, $P_k=\prod_{i\le k}p_i$, and, for $1\le k\le t$, put
$$
 D_k=dP_{k-1}\prod_{i=k}^t(p_i+1),\qquad
 A_k=(D_k)_{S'}=P_{k-1}\prod_{i=k}^t J_i\le P_{k-1}M .
$$
The equality for $A_k$ follows by multiplicativity. Actual unique supply also makes the ordinary child labels of different roots disjoint. The full product over any subset of roots of $1+1/p_i$ is less than 2 by the exact balance (E). Therefore
$$
 1\le D_k-N\le 1+2(N+1)t/p_k\le 6tN/p_k. \tag{1}
$$
Indeed $D_k/(N+1)=F_k=\prod_{i=k}^t(1+1/p_i)$; $F_k-1=F_k(1-\prod p_i/(p_i+1))\le 2\sum_{i=k}^t1/(p_i+1)$. Also $p_k\le N+1\le2N$.

For fixed $0<\epsilon<1$, Evertse's Theorem 2, (13)–(14), applied over the rationals to the two coordinates $D_k,-N$, yields
$$
 A_k|D_k-N|\ge c_\epsilon N^{1-\epsilon}. \tag{2}
$$
The finite places are 2 and 5 and the place in the sum estimate is the real place. Neither coordinate nor their sum vanishes. The product of coordinate parts outside these places is $A_k$, since $N$ is smooth. To see why the possible common factor cannot hurt, divide both coordinates by their gcd $g$. It is supported on 2 and 5, leaves $A_k$ unchanged, and multiplying the primitive inequality by $g$ contributes $g^\epsilon\ge1$. The references below provide the integer norm and exact theorem. No numerical value of $c_\epsilon$ is asserted.

By (1)–(2), $p_k\le(6t/c_\epsilon)N^\epsilon M P_{k-1}$. Iterating gives $P_t\le[(6t/c_\epsilon)N^\epsilon M]^{2^t-1}$. Consequently
$$
 \boxed{\displaystyle M\ge {c_\epsilon\over6t}\,d^{-1/(2^t-1)}
 N^{1/(2^t-1)-\epsilon}.} \tag{3}
$$
For $t\le t_0$ take $0<\epsilon<1/(2^{t_0}-1)$ to obtain a uniform positive exponent. This statement supplies a power and allows the individual children to vary with the exponent.

## 2. A uniform effective lower bound on the number of roots

There is an effective version with $t$ unrestricted. Use the rational multiplicative form of Matveev's theorem cited below. For $A\ge1$ coprime to 10, $2^u5^v A\ne1$, and $B\ge\max(3,|u|,|v|)$, it gives
$$
 -\log|2^u5^v A-1|<10^{12}(1+\log B)(1+\log A). \tag{4}
$$
Omit bases equal to 1 and zero exponents. The field degree is 1 and there are at most three positive bases. Valid height parameters are 1, 2 and $1+\log A$. The coefficient is bounded by $2(1.4)30^6 3^5=496011600000<10^{12}$. When only one base remains the same inequality follows directly or from the one-log bound.

Write $D_k/N=2^u5^v A_k$. As $D_k<2(N+1)\le4N$, $b\le5$, $n\ge1$, both differences of valuations have absolute value at most $5n$. Also $t\le\log(N+1)/\log 3\le 3n$. Apply (1) and (4); on putting $T_n=10^{15}(1+\log(8n))$ one gets
$$
 \log p_k\le T_n(1+\log M+\log P_{k-1}).
$$
Indeed the two summands are $10^{12}(1+\log(5n))(1+\log A_k)$ and $\log(6t)$. Thus $U_k=1+\log M+\log P_k\le (1+T_n)U_{k-1}$, whence
$$
 \boxed{\displaystyle (1+T_n)^t(1+\log M)\ge
 1+\log M+\log ((N+1)/d).} \tag{5}
$$
In particular if $M\le n^C$ for fixed $C$, then along $n\to\infty$ the lower limit of $t\log\log n/\log n$ is at least 1. More generally, $\log M\le n^{\theta+o(1)}$ with $0\le\theta<1$ gives lower limit at least $1-\theta$. The constants in (5) are deliberately generous.

## 3. Both signed binary factors force mixed leaves in the prime-exponent case

Use odd-$e$ H2 and $a=2q$ with $q>3$ prime, $q\ne5$. In this branch the binary roots all have $h=v_2(p+1)=1$. The two coprime odd signed factors
$$
 S_\pm=2^q\pm2^{(q+1)/2}+1,\qquad S_-S_+=4^q+1,
$$
each factor as $d_\pm\prod_{p\in R_\pm}p$, where $\{d_-,d_+\}=\{1,5\}$. Their gcd divides a power of 2, and $v_5(4^q+1)=1$. Write $L=2^q$, $t_\pm=|R_\pm|$. They are nonempty for $q\ge7$. Apply the construction $D_k,A_k,P_k$ separately inside each sign. Now $D_k/L\ne1$ because the nonempty unprocessed suffix contains an ordinary $p$ with $v_2(p+1)=1$ and $p+1>2$, hence $D_k$ has an odd prime factor. Both signs satisfy $L/2<S_\pm<2L$, $p_k\le2L$, $D_k<4L$. The signed correction has absolute value at most $2\sqrt{2L}$. Therefore, for $t=t_\pm\ge1$,
$$
 |D_k/L-1|\le 4t/p_k+2\sqrt{2/L}\le 8t/\sqrt{p_k}.
$$
The last inequality uses $p_k\le 2L$. Apply (4) and absorb the factor 2 from solving for $\log p_k$; the same $T_q=10^{15}(1+\log(8q))$ in (5) still suffices. The last term on its right now uses $P_t=S_\pm/d_\pm>2^q/10$. In particular, for fixed real $C\ge1$ and $M_2\le q^C$,
$$
 t_-+t_+\ge(2-o(1)){\log q\over\log\log q}\quad(q\to\infty). \tag{6}
$$

The established single prime-power layer witness gives at least one true root with $J_i\ge 6q+1$ (see the binary/composite-packet references). If there are $I$ internal roots, the other $I-1$ each have a distinct ordinary prime child, so
$$
 (6q+1)(I-1)!\le M_2 .
$$
Stirling's bound implies $I\le (C-1+o(1))\log q/\log\log q$, interpreted on sequences obeying $M_2\le q^C$; for $C=1$ the hypothesis is already impossible. Each of the remaining roots is a leaf of the form $p=2\cdot5^w-1$, with $w>0$, and the values of $w$ are distinct. At every ordinary true binary root, 2 has exact order $4q$. The only smaller possible order is 4, which would give the excluded prime 5. Hence $q\mid 5^w-1$; every such $w$ is a positive multiple of $m=\operatorname{ord}_q(5)$. If $l=t_-+t_+-I$ denotes the number of these leaf roots, then
$$
 {m l(l+1)\over 2}\le \sum_{\text{leaf roots}}w <
 {\log(2(4^q+1))\over\log5},
$$
where the last inequality uses $5^w\le p+1$ and the root ratio $\prod(p+1)/p<2$. We conclude, for fixed $1<C<3$,
$$
 \boxed{\displaystyle
 l\ge(3-C-o(1)){\log q\over\log\log q},\qquad
 \limsup_{q\to\infty}
 {\operatorname{ord}_q(5)\over q}
 \left({\log q\over\log\log q}\right)^2
 \le {2\log4\over(3-C)^2\log5}.}
 \tag{7}
$$
The limits range over admissible sequences with $M_2\le q^C$. Fixed constants multiplying $q^C$ do not affect them. In particular both of the earlier exceptional prime residue classes must satisfy this independent small-order condition throughout a putative infinite subquadratic family. No finiteness or prime-density estimate for the intersection follows from (7) alone.

### Subquadratic products and the first charged leaf

A sharper order estimate in the subquadratic range follows by stopping the same argument at the first leaf; an independent derivation for the exceptional classes is recorded in [ORDER.md](ORDER.md). The inherited signed-layer construction places a strong witness $J\ge 6q+1$ in at least one sign. Select the opposite sign, regardless of which half is charged. Fix $0<\delta<1$ and suppose $M_2\le C_0q^{1+\delta}$ for a fixed $C_0>0$. Its local child product is at most $C_0q^\delta/6$. If this sign contains $r$ internal roots, their distinct children give
$$
 r!\le C_0q^\delta/6,\qquad
 r\le(\delta+o(1))\frac{\log q}{\log\log q}.
$$
By (6), or more precisely the separate bound for each sign preceding it, there are at least $(1-o(1))\log q/\log\log q$ ordinary roots of this sign. Hence for sufficiently large $q$ the first $r+1$ roots include a leaf. Apply the effective prefix induction up to $r+1$, using $M\le C_0q^\delta/6$ and $\log(1+T_q)=\log\log q+O(1)$. The leaf satisfies
$$
 \log p\le(1+\log M)(1+T_q)^{r+1}\le q^{\delta+o(1)} .
$$
Since $p=2\cdot5^w-1$ and $\operatorname{ord}_q(5)\mid w$, this proves
$$
 \boxed{\operatorname{ord}_q(5)\le q^{\delta+o(1)}}. \tag{8}
$$
Equivalently, on an infinite sequence with $\operatorname{ord}_q(5)\ge q^{\theta}$ for fixed $0<\theta\le1$, one has $M_2\ge q^{1+\theta-o(1)}$. This conclusion uses the first small leaf; (7) additionally counts all leaf roots and also applies between the quadratic and cubic thresholds. For $M_2\le C_0 q$ the local $M$ and $r$ are bounded, giving even $\operatorname{ord}_q(5)=O_{C_0}((1+\log q)^{r+1})$ with $r$ bounded solely in terms of $C_0$.

## 4. Dyadic charge transferred to the five-source forest

Keep $a=2q$ in the odd-$e$ branch and assume $M_2\le C_0q^C$ with fixed $C_0,C>0$. For each ordinary prime $p$, write $h(p)=v_2(p+1)$ and $w(p)=v_5(p+1)$. The binary and five-source forests $D_2,D_5$ partition the ordinary primes. Put
$$
 Y=\sum_{p\in D_5}h(p),\qquad
 X=v_5(2^a+1)+\sum_{p\in D_2}w(p),\qquad \alpha=\log_2 5 .
$$
The dyadic valuation of (E) gives $\sum_{p\in D_2\cup D_5}h(p)=a$, since $v_2(5^e+1)=1$. The two separate source identities yield $Y=\lfloor\alpha X\rfloor$ as in the [two-source cap](../two-source-cap-20261203/README.md).

Delete all true roots from $D_2$ and denote the remaining forest by $B$. Its root product is $M_2$ by unique supply. Put $H_B=\sum_{p\in B}h(p)$, $W_B=\sum_{p\in B}w(p)$ and $F(B)=\prod_{p\in B}(1+1/p)$. Cancelling child labels gives $2^{H_B}5^{W_B}=M_2F(B)<2M_2$, so $H_B=O_{C_0,C}(\log q)$. Each deleted root has $h(p)=1$. There are $I=O_{C_0,C}(\log q)$ internal roots, since their disjoint child products satisfy $3^I\le M_2$. The leaf-charge sum preceding (7) gives $l=O(\sqrt{q/m})$ for $m=\operatorname{ord}_q(5)$. Substitution into $2q-Y=H_B+I+l$ yields
$$
 0\le 2q-Y=O_{C_0,C}\!\left(\log q+\sqrt{q/m}\right),\qquad
 X=\frac{2q}{\log_2 5}+O_{C_0,C}\!\left(\log q+\sqrt{q/m}\right).
 \tag{9}
$$
These estimates hold uniformly over the forests for each fixed polynomial bound. Since $q\mid 5^m-1$, one always has $m\ge \log(q+1)/\log 5$. Hence the error in (9) is $O_{C_0,C}(\sqrt{q/\log q})$ even without an additional order hypothesis. The estimates constrain how the dyadic charge splits between the two sources while allowing $q$ and $e$ to grow.

## Sources and verification scope

- J.-H. Evertse, *On sums of S-units and linear recurrences*, Compositio Math. 53 (1984), 225–244, p. 226 formula (2) and p. 228 Theorem 2, formulas (13)–(14). [Original paper](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf).
- Explicit multiplicative logarithm bound, Theorem 2.1, in *On the equation* Σ jF_j^p = F_n^q, J. Number Theory, DOI [10.1016/j.jnt.2020.05.005](https://doi.org/10.1016/j.jnt.2020.05.005). In this note (4) is an application to positive rational integer bases.
- Exact source and forest bookkeeping, [two-source cap](../two-source-cap-20261203/README.md). Odd-$e$ first-layer witness, [binary child layers](../binary-child-layers-20261203/README.md), [composite binary packets](../composite-binary-20261203/README.md). Prior exceptional prime classes, [mixed-sign pairs](../mixed-sign-pairs-20261204/README.md). Previous root-order peeling uses a different packet conclusion, [leaf-order cap](../leaf-order-cap-20261203/README.md).
- The proofs above are over the integers with the stated external theorems. No Lean verification of (2) or (4) is claimed. Neither the growth of the number of true roots nor their total child product is uniformly excluded.

As an arithmetic control, exact factorization of the five known examples verified their unitary divisor sums, nine applicable source factorizations (including one empty ordinary set), and (1) at ten nonempty root prefixes. In both signs for every prime $7\le q\le 100$, direct integer arithmetic checked $D_k\ne2^q$ and $p_k(D_k-2^q)^2\le(8t2^q)^2$ at all 85 prefixes of 44 signed factors. There were 18 negative and 67 positive differences. These are source-factor tests; none of the five examples has $e\ge41$, and the signed-factor test does not assert an H2 solution.
