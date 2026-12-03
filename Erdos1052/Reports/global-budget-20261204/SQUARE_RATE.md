# Quantitative growth for a square binary index

Assume the odd-$e$ FiveSupport H2 hypotheses, and write $a=2s$ with $s=q^2$, $q$ prime. There are absolute effective $c>0,q_0$ such that, for every such $q\ge q_0$,

$$
 M_2 \ \ge\ q^4\exp\!\left(c\sqrt{\frac{\log q}{\log\log q}}\right).
 \tag{1}
$$

Here $M_2$ is the product of the ordinary parts of $p+1$ over the true binary roots. All real logarithms are natural. This quantifies the [previous qualitative square theorem](../paired-adic-growth-20261204/SQUARES.md). The conclusion implies $M_2/q^4>(\log q)^A$ eventually for every fixed $A$. It leaves open a uniform bound by a fixed power greater than $q^4$ from below.

## Three simultaneous congruences

Write $T=M_2/q^4$, $H=\log(2+T)$. The cited square theorem gives $T>q$ or better outside three classes. In the remaining classes, $q\bmod5000$ is 1283, 3147 or 3849. Put $r=q\bmod8\in\{1,3\}$, $\chi=(-1)^{(r^2-1)/8}$, $t=2^{(r-1)/2}$. Define
$$
 z=2^{(q-1)/2}=t\,16^{(q-r)/8},\quad z_2=2^{(q^2-1)/2}=16^{(q^2-1)/8},\quad
 N_\chi(X)=2X^2-2\chi X+1,\quad C_\chi(X)=2X^2+2\chi X+1 .
$$
In each actual forest there are distinct marked roots with multipliers $k_1,k_2,k_3\ge1$, indexed by $(q,q,q^2)$ with charges $(0,w_2,0)$ and $w_2\le2$. Their total ordinary child product exceeds $(216/25)q^4 k_1 k_2 k_3$. Thus $k_i\le T$ and the product of all other ordinary child parts is $<T$. In particular $T>1$. Every unmarked root in the two layers has $5^w J\ge6q+1$ and $J<T$. If
$$h=\left\lfloor\log(6q/T)/\log5\right\rfloor \ge1,$$
all unmarked roots are $-1\bmod 5^h$. The two first-layer signed factorizations and the second charged factor $C_+(z_2)/C_\chi(z)$ imply, with signs $\varepsilon_1,\varepsilon_2,\sigma\in\{1,-1\}$,
$$
 N_\chi(z)\equiv\varepsilon_1(1+12k_1q),\qquad
 C_\chi(z)\equiv5\varepsilon_2(1+12k_2q),\qquad
 C_+(z_2)\equiv\sigma C_\chi(z)\pmod {5^h}.
 \tag{2}
$$
An extra digit in either charged congruence is unnecessary. Empty lists of unmarked roots give the plus sign. If $h\le C_0H$ for any fixed positive constant $C_0$, then $\log q=O_{C_0}(H)$ by the definition of $h$, which is more than enough for (1). We may therefore assume $h>C_0H$ with a sufficiently large absolute effective $C_0$.

## An algebraic near-solution of uniformly bounded degree

Eliminate $q$ in the first two congruences:
$$
 P(X)=5\varepsilon_2 k_2\bigl(N_\chi(X)-\varepsilon_1\bigr)
       -\varepsilon_1k_1\bigl(C_\chi(X)-5\varepsilon_2\bigr).
$$
Its degree $d$ is one or two. Indeed the quadratic and linear coefficients involve respectively the difference and the sum of the same two nonzero signed multipliers, so cannot both vanish. All coefficients are $O(T)$. Working in $\mathbf C_5$ with $v_5(5)=1$, write $P(X)=c_d\prod_{i=1}^d(X-\alpha_i)$. Since $v_5(P(z))\ge h$ and $v_5(c_d)=O(H)$, some root $\alpha$ satisfies
$$
 v_5(z-\alpha)\ \ge\ h/2-O(H).
 \tag{3}
$$
If $P(z)=0$, take $\alpha=z$. This argument allows repeated roots and does not require a simple-root lifting hypothesis. The root height satisfies $h_{\rm W}(\alpha)=O(H)$, where $h_{\rm W}$ is the absolute logarithmic Weil height: the Mahler measure of the integer polynomial $P$ is at most its coefficient $\ell^1$ norm and bounds the height of each irreducible factor's root after taking a logarithm. Define
$$
 \beta=\frac{\varepsilon_1 N_\chi(\alpha)-1}{12k_1}.
$$
Then $K=\mathbf Q(\alpha)$ has degree at most two, $\beta\in K$, and $h_{\rm W}(\beta)=O(H)$ by the elementary height inequalities. Our assumption on $h$ ensures $\alpha$ is a 5-adic unit and $v_5(\alpha/t-1)\ge1$. From (2), (3), and $v_5(12k_1)=O(H)$,
$$
 v_5(q-\beta)\ge h/2-O(H).
 \tag{4}
$$
The equations $N_\chi(\alpha)=\varepsilon_1(1+12k_1\beta)$ and $C_\chi(\alpha)=5\varepsilon_2(1+12k_2\beta)$ hold exactly by construction.

## The logarithmic form is nonzero

Put
$$
 L=8\log_5(\alpha/t)-(\beta-r)\log_5 16,
$$
using the 5-adic logarithm on principal units. Since $8\log_5(z/t)=(q-r)\log_5 16$, the isometry in $v_5(x-1)\ge1$ and (3)–(4) give
$$v_5(L)\ge h/2-O(H).\tag{5}$$

First suppose $L\ne0$. Apply Gaudron's published Théorème 2.1 to the logs $u_1=5\log_5(\alpha/t)$, $u_2=5\log_5 16$ and the single form $8u_1-(\beta-r)u_2=5L$. Both logarithms have norm at most $1/25<5^{-1/2}/\mathrm e$ and their exponentials are $(\alpha/t)^5,16^5\in K$. Take the theorem's real parameter $\mathfrak e=\mathrm e$. The choices $\log a_1=O(H)$, $\log a_2=O(1)$ can be made above the required heights by absolute constants. The coefficient heights, and consequently the necessary $\log b$, are $O(H)$ since $[K:\mathbf Q]\le2$. The theorem's integer $\mathfrak a$ is $O(1+\log(2H))$. For the minimal rational space $T_u$ carrying $u$, the nonzero value of the form on $u$ implies its kernel does not contain $T_u\otimes K$. Its rank on this space is therefore $s_{\rm G}=1$, even if the two logarithms are rationally dependent. Gaudron's product over a maximal independent subset is at most
$(1+2\log a_1)(1+2\log a_2)=O(H)$, including when $\alpha/t=1$. With $n=2$, degree at most two and one form, all other factors are absolutely bounded or occur in
$$
 -\log|5L|_5\ll \mathfrak a(\log b+\mathfrak a+1)(1+\log a_1)(1+\log a_2)
 \ll H^2\log(2H).
$$
Together with (5) this gives $h\ll H^2\log(2H)$. This application uses the algebraic-coefficient form of the theorem. Its dimension and degree constants are fixed even though $K$ varies.

[É. Gaudron, Théorème 2.1, published statement pp. 4–5](https://smf.emath.fr/system/files/2017-08/smf_bull_142_1-62.pdf#page=7)

## The form vanishes

Suppose $L=0$. The ratio $\log_5(\alpha/t)/\log_5 16=(\beta-r)/8$ is algebraic; the denominator has valuation one. By Baker–Brumer the ratio is rational: an algebraic irrational ratio gives a pair independent over $\mathbf Q$ but dependent over $\overline{\mathbf Q}$. This includes zero numerator directly. Thus $\beta\in\mathbf Q$, and $4\chi\alpha=C_\chi(\alpha)-N_\chi(\alpha)$ shows $\alpha\in\mathbf Q$. Exponentiation is injective/invertible on the principal neighborhood used here. After clearing the denominator of $(\beta-r)/8$, the rational-valuation argument gives $\alpha=\pm2^j$ with $j=(\beta-1)/2\in\mathbf Z$. In particular $|j|\log 2=h_{\rm W}(\alpha)=O(H)$. Write $Y=16^{(\beta^2-1)/8}$, a positive integer since $\beta$ is odd. By (4), $\beta\equiv q\bmod5$ and $\beta\ne1$ in all three residual classes. Since $q,\beta\in\mathbf Z_5$,
$$
 v_5(z_2-Y)\ge v_5(q^2-\beta^2)+1\ge h/2-O(H).
$$
This follows by applying the exponential isometry to the difference of the two exponents multiplied by $\log_5 16$, and also holds if $q^2=\beta^2$ with infinite valuation. Consider the rational number
$$
 \Delta=C_+(Y)-\sigma C_\chi(\alpha).
$$
We have $C_\chi(\alpha)>0$. The strict inequality $\beta^2>\beta$ for odd integral $\beta\ne1$ gives $Y>|\alpha|$, so $C_+(Y)>C_\chi(\alpha)$. Thus $\Delta\ne0$ for both signs. Its height is $O(H^2)$ since $\log Y=O(1+j^2)$ and $h_{\rm W}(\alpha)=O(H)$. Hence $v_5(\Delta)\log5\le h_{\rm W}(\Delta)=O(H^2)$ whenever that valuation is positive. But (2)–(3) and the estimate on $z_2-Y$ give $v_5(\Delta)\ge h/2-O(H)$. This proves the same required bound on $h$, including every exact logarithmic dependence.

Finally $\log q\le(h+1)\log5+\log T+O(1)\ll H^2\log(2H)$. If $H>\log q$ the asserted bound follows directly. Otherwise $\log(2H)\ll\log\log q$, giving $H\gg\sqrt{\log q/\log\log q}$. For large $q$, $\log T=H+O(1)$, so (1) follows after decreasing $c$. All constants can be obtained from the displayed fixed-degree height and local inequalities and the explicit theorem. No numerical threshold or numerical value of $c$ is given.

[Baker–Brumer theorem and 5-adic logarithm, Dasgupta, §4](https://msp.org/ent/2023/2-1/ent-v2-n1-p05-p.pdf) · [Original square packet inputs and period verification](../paired-adic-growth-20261204/SQUARES.md)

## Independent review

Two other reviewers checked the elimination, the nearest-root bound when the discriminant can vanish, the degree and heights in Gaudron's theorem, and the vanishing-form branch. In particular, rationality of $\alpha$ follows from the *two exact* equations once $\beta$ is rational. A quadratic-degree bound on $\alpha$ alone would be insufficient for the integer-exponent conclusion. One reviewer independently checked the theorem's $s_{\rm G}$ criterion against the publisher's printed statement. The arithmetic residue sweep was separately replayed. These are mathematical and computational checks; the quantitative theorem has not been formalized in Lean.
