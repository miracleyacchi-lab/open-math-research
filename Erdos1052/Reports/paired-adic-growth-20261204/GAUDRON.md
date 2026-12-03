# A uniform fixed-power bound for odd five-exponent data

Suppose the odd-$e$ H2 balance holds, write $a=2s$, and let $M_2$ be the product of the immediate ordinary-child products of the true binary roots. All logarithms of positive real numbers below are natural logarithms. There is an explicit universal bound

$$
 M_2>s^{1+\delta},\qquad \delta=\frac1{10^{320}+1}.
$$

The exponent is deliberately conservative. The argument covers the two exceptional prime classes left by the [mixed-sign packet theorem](../mixed-sign-pairs-20261204/README.md). That theorem gives $M_2>s^2$ for the other cases. The hypotheses and previous exclusions include $s>3$.

## Reduction at an exceptional prime

Let $s=q$ be an exceptional prime and put $x=M_2/q$. The two classes are $q=67,3649\pmod{5000}$. Put $r=q\bmod8\in\{1,3\}$, $t_r=2^{(r-1)/2}$, $\chi=1$ for $r=1$ and $\chi=-1$ for $r=3$. Define $z_q=2^{(q-1)/2}$, $N_q=2z_q^2-2\chi z_q+1$, and $D_q=(2z_q^2+2\chi z_q+1)/5$. The inherited zero-charge root of $N_q$ has $p_0=1+12kq$ and ordinary-child product $J_0=1+6kq$ with $k\ge1$. There is a different nonleaf root in $D_q$ with child product at least seven. Thus $x>42k$. For every other root in the two signed parts, $5^wJ\ge6q+1$ and $J_0J\le M_2$, giving $5^w>36kq/x\ge36q/x$. These are root-wise inequalities for exact data.

The distinguished-root and second-nonleaf inputs admit short local checks. In the two classes the signed factor $N_q$ has residue $13$ modulo $25$ for $q=67\pmod{5000}$ and residue $6$ modulo $25$ for $q=3649\pmod{5000}$ (evaluate the powers at $q=27,9$ modulo $40$). All positive charges are even, so a product of positive-charge roots would be $\pm1\pmod{25}$. This forces a zero-charge root in $N_q$. Also $5D_q\equiv1\pmod8$, hence $D_q\equiv5\pmod8$. Every prime root is $1\pmod4$, so at least one in $D_q$ is $5\pmod8$. For that root $p+1=2\cdot5^wJ$ implies $J\equiv3\pmod4$ and $J>1$, hence $J\ge7$. Finally the residue $D_q\equiv-1\pmod5$ in these two classes follows by evaluating $5D_q$ modulo $25$ at the same representatives.


We may assume $x<q$, since otherwise the claimed bound follows from $M_2\ge q^2$. Set $h=\lfloor\log_5(36q/x)\rfloor\ge2$. All other roots are congruent to $-1\pmod{5^h}$. Since $D_q\equiv-1\pmod5$, its root count is odd. For some $\varepsilon\in\{1,-1\}$,

$$
 D_q\equiv-1\pmod{5^h},\qquad \varepsilon N_q\equiv 1+12kq\pmod{5^h}. \tag{1}
$$

## Two fixed logarithms over a quadratic field

Let $f(Z)=Z^2+\chi Z+3$. In either class $f(t_r)=5$ and $f'(t_r)=3$, so Hensel's lemma gives a unique $z\in\mathbb Z_5$ with $f(z)=0$ and $z\equiv t_r\pmod5$. Its discriminant is $-11$, so $K=\mathbb Q(z)=\mathbb Q(\sqrt{-11})$ has degree two, and the norm of $z$ is three. Set

$$
 U=16,\quad V=z/t_r,\quad N_*=-5-4\chi z,\quad
 \Gamma=\varepsilon N_*-1.
$$

Both $U,V\in1+5\mathbb Z_5$. Since $D_q+1=2f(z_q)/5$, (1) gives $v_5(f(z_q))\ge h+1$. We have $z_q\equiv t_r\pmod5$ from $q\equiv r\pmod8$. The other factor $z_q+z+\chi\equiv3\pmod5$ is a unit, so $v_5(z_q-z)\ge h+1$. As $2z^2-2\chi z+1=N_*$, we obtain

$$
 12kq\equiv\Gamma\pmod{5^h},\qquad
 \log_5 V\equiv \frac{q-r}{8}\log_5 U\pmod{5^{h+1}}.
$$

In the last display, $\log_5$ on 5-adic units denotes the **5-adic logarithm**; this follows from $z_q/t_r=16^{(q-r)/8}$ and the isometry of the logarithm on $1+5\mathbb Z_5$. Set $u_1=5\log_5 U, u_2=5\log_5 V$. As $v_5(\log_5 16)=1$, the linear form

$$
 \Lambda=(12kr-\Gamma)u_1+96k u_2
$$

satisfies $v_5(\Lambda)\ge h+2$. The factor five in the definitions of both logs enforces the convergence-radius hypothesis in the quantitative theorem below.

The two logarithms are linearly independent over $\mathbb Q$. Indeed a rational relation, after clearing denominators and exponentiating in the principal units, would give $16^m V^n=1$ for integers $m,n$ not both zero. Taking the norm to $\mathbb Q$ gives $16^{2m}(3/t_r^2)^n=1$. Its 3-adic valuation forces $n=0$, and then $m=0$.

## Specialization of Gaudron's published quantitative theorem

Use É. Gaudron, *Minorations simultanées de formes linéaires de logarithmes de nombres algébriques*, Bull. Soc. Math. France **142** (2014), 1–62, Théorème 2.1, p. 5. We use the constants in the published version. [Publisher and DOI](https://doi.org/10.24033/bsmf.2658) · [Published theorem, p. 5](https://lmbp.uca.fr/~gaudron/art12.pdf#page=5).

Take $p_0=5$, field $K$, degree $D=2$, two logarithms ($n=2$) and one form. The rational space of the log vector has dimension two by independence. The single nonzero form has rank one, giving the paper's parameter $s_{\rm G}=1$. Its constant coefficient is zero. Gaudron's theorem supplies nonvanishing as well as the lower bound.

* Both scaled logarithms have 5-adic absolute value at most $1/25<5^{-1/2}/\mathrm e$. Take the paper's real parameter $\mathfrak e=\mathrm e$ (Euler's number). The exponentials are $16^5,V^5\in K$.
* Take $\log a_1=\log a_2=20$. Indeed $h(16^5)=5\log16<20$, and $h(V^5)\le5(\log\sqrt3+\log2)<20$: $z$ is an algebraic integer with complex conjugates of modulus $\sqrt3$. The integer parameter in the paper is $\mathfrak a=\lfloor2\log(\mathrm e+2+40)\rfloor+1=8$.
* Both coefficients are algebraic integers. At each complex embedding $|\Gamma|\le6+4\sqrt3<13$, so $|12kr-\Gamma|<100k$ and $96k<100k$. The choice $\log b=2\log(100k)$ meets the logarithmic-height requirement.

The published theorem consequently gives

$$
 -\log|\Lambda|_5\le
 20^{236}\,8\,(2\log(100k)+8+2\log2)\,41^2
 <10^{320}\log(2k).
$$

For the last deliberately loose inequality the parenthesis is at most $30\log(2k)$ for $k\ge1$, and $20^{236}\cdot8\cdot30\cdot41^2<10^{320}$. The factor $20^{236}$ is $(10n)^{59n^2/s_{\rm G}}$. This use of the finite-place case allows an algebraic irrational coefficient.

Finally $\log(36q/x)<(h+1)\log5\le-\log|\Lambda|_5$ and $2k<x$. Therefore $36q<x^{10^{320}+1}$ and $M_2=q x> q^{1+\delta}$, as claimed. The small value of $\delta$ makes the separately verified linear constant relevant at accessible scales. No upper growth bound on $M_2$ follows here. Its unrestricted growth, even-$e$ H2 and the full finiteness problem remain open.

## Local form for a prime divisor of a composite exponent

The exceptional-prime argument uses only the disjoint ordinary root sets of the first packet Φ₄q(2) and the product of their own J factors. If an exceptional prime q divides the odd index s, this first packet occurs in 2^(2s)+1. Its prime factors have order 4q for 2, still have unique ordinary supply, and obey the same local congruences and nonleaf facts. Thus the fixed-power bound also applies to the product of the children of that packet alone. Distinct prime indices have disjoint root sets by their orders and disjoint children by exact supply. This observation permits multiplication of local bounds for different packets without charging the same child twice.

## A stronger bound for composite indices containing an exceptional singleton

Write R for rad(s)/B, where B is the product of exceptional primes occurring to exponent one in s. Suppose B>1 and r=ω(s)≥2; put b=ω(B). Then the packet-local gain above gives the strict bound

$$
 M_2>s^{2+\delta}.
$$

For each q dividing B, the first packet contributes more than q^(1+δ). The disjoint two-prime packets involving at least one prime of B contribute more than 2^T B^(r−1)R^b, by M2–M3 of the [mixed-sign pair proof](../mixed-sign-pairs-20261204/README.md), with T=b(r−b)+b(b−1)/2≥1. Thus each such q contributes a total exponent at least r+δ≥2+δ. If p divides R to exponent one in the radical and has multiplicity m in s, its prime-power packets for m=1,2 supply at least p^(2m), apart from the factor 7/9 when p=3. The extra p^b supplies p^(mδ) since mδ≤1. For m≥3, its established exponent m(m+1)/2+floor(m/2)^2 is already at least 2m+m/3. The only exceptional constant is absorbed by (7/9)·2^T>1. This argument multiplies distinct prime-power and two-prime packets only. It gives an above-quadratic bound on this stated subfamily.

## A limit to extending the same proof to every prime index

At q=11 the uncharged and charged integer packets are exactly 2113=1+12·16·11 and 397=1+12·3·11. Both primes have zero five-charge. A two-witness variant seeking to prove that the two companion congruences can never have a simultaneous 5-adic solution therefore fails. For every h the integer q=11 solves those two congruences at precision h, with multipliers 16 and 3 and positive signs. By periodicity so do the formal indices q≡11 modulo 8·5^h. This is a counterexample to an intermediate congruence assertion, not a unitary perfect number with these exponents. The inherited small-source verification excludes the complete H2 solution at s=11. Any extension of the above-quadratic bound to all prime indices must exploit additional conditions on actual divisibility, child allocation, or the five source.
