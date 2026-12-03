# Prime squares in the binary exponent

In odd-five-exponent H2 data put $a=2s$, $s=q^2$ with $q$ prime. For each fixed real $C>0$ only finitely many prime indices $q$ can occur with $M_2\le Cq^4$. Equivalently, on any sequence of these data with $q\to\infty$,

\[
                         M_2/s^2\longrightarrow\infty.
\]

This qualitative superquadratic result does not specify any fixed exponent greater than two. We use the exact binary forest and the signed packet factorization from the [squarefree-signed report](../squarefree-signed-20261204/README.md) and [composite-binary report](../composite-binary-20261203/README.md).

## The two complete layers

Here $q\ne3,5$ since $5\nmid s$ and $v_3(s)\le1$. The allowed primes are $1$ or $3\pmod8$. Write $\chi(f)=(-1)^{(f^2-1)/8}$,
$C_f=2^f+\chi(f)2^{(f+1)/2}+1$, $N_f=2^f-\chi(f)2^{(f+1)/2}+1$. For the layers indexed by $d=q,q^2$, the uncharged factors are $N_q,N_{q^2}/N_q$ and the charged factors are $C_q/5,C_{q^2}/C_q$. Their roots and immediate ordinary-child products are disjoint. An ordinary prime root of a layer has the form

\[
 p=1+12 d k,\quad k\ge1,\qquad
 p+1=2\cdot5^w J,\quad w\text{ even},\qquad 5^wJ=1+6dk.
\]

For favorable primes (the five classes $1,11,13,17,19\pmod{20}$) each layer has local child product $>5d^2$, so $M_2>25q^6$. For the remaining classes $q\equiv3,9,27\pmod{40}$ the uncharged factor in each layer has a zero-charge root with $J\ge1+6d$.

If $C_{q^2}/C_q\not\equiv\pm1\pmod{625}$ then some root of that factor has $w\le2$. Otherwise every such root would equal $-1$ modulo $625$, since $w$ is even. The second layer therefore contributes at least $(1+6q^2)^2/25$ and the first uncharged root contributes $1+6q$, giving $M_2>q^5$.

If $C_{q^2}/C_q\equiv\pm1\pmod{625}$, the first charged factor $C_q/5$ is not $\pm1\pmod{625}$. This is also a consequence of the preceding paired-layer test modulo $125$ **when** the second factor is $\pm1\pmod{625}$. Independently, the complete period of length 5000 gives the following more precise table. It follows from Euler modulo $3125$ with $q$ fixed modulo $8$; then $q^2$ is likewise fixed modulo $5000$. Exact modular powers check all 375 representatives in the three nonfavorable classes. [Reproduction](verify_square_layers.py)

| $q\bmod5000$ | $(C_q/5)\bmod625$ | $(C_{q^2}/C_q)\bmod625$ |
|---:|---:|---:|
| 1283 | 61 | $-1$ |
| 3147 | 584 | $+1$ |
| 3849 | 199 | $-1$ |

There is consequently another root with $w\in\{0,2\}$ in the **first** charged factor.

## The archimedean contradiction after a 5-adic limit

Suppose $q\to\infty$ but $M_2\le Cq^4$. Only the last three classes can persist. Select zero-charge roots from the first uncharged and second uncharged factors and a low-charge root from the first charged factor. Label them $p_i=1+12k_i d_i$ with $d_1=d_2=q,d_3=q^2$ and charges $0,w_2,0$, where $w_2\le2$. Their three $J_i$ have product greater than $(216/25)q^4 k_1 k_2 k_3$. Thus every $k_i$ is bounded, and every other root's $J$ is bounded independently of $q$. For such other roots $5^w=(1+6dk)/J\ge(1+6q)/J\to\infty$, uniformly. In each signed factor the product of all these other roots therefore equals $\pm1$ modulo an arbitrarily high power of five; the number of roots may vary. This uses multiplication of congruences and does not require termwise convergence of a product of growing length.

Pass to a subsequence with constant $r=q\bmod8$, all three $k_i$, and fixed parities of the counts of other roots in each signed factor. Compactness of $\mathbb Z_5$ gives $q\to\xi$ 5-adically; in particular $\xi\bmod5$ is one of $2,3,4$. Put $t_r=2^{(r-1)/2}$, $\chi=\chi(r)$ and, with powers of $16$ defined by the 5-adic exponential on $1+5\mathbb Z_5$, set

\[
 X=t_r16^{(\xi-r)/8},\qquad Y=16^{(\xi^2-1)/8}.
\]

The second expression uses $q^2\equiv1\pmod8$. Write $N_\chi(Z)=2Z^2-2\chi Z+1$, $C_\chi(Z)=2Z^2+2\chi Z+1$. Exact first-layer factorizations imply, with fixed signs,

\[
 N_\chi(X)=\varepsilon_1(1+12k_1\xi),\qquad
 C_\chi(X)=5\varepsilon_2(1+12k_2\xi).
\]

Subtracting gives $X=A+B\xi$ for rational $A,B$. If $B\ne0$, substitution in the first equation gives a genuine quadratic in $\xi$ with leading coefficient $2B^2$. If $B=0$, the same equation is linear with nonzero coefficient of $\xi$. Thus $\xi,X$ are algebraic. Since

\[
 \frac{\log_5(X/t_r)}{\log_5 16}=(\xi-r)/8,
\]

Baker–Brumer gives $\xi\in\mathbb Q$: an algebraic irrational ratio would make the two logarithms linearly independent over $\mathbb Q$ but dependent over $\overline{\mathbb Q}$. Here both log arguments are algebraic principal units, and $\log_5 16\ne0$; a zero numerator already gives $\xi=r$. The affine equation now gives $X\in\mathbb Q$. [Baker–Brumer theorem](https://msp.org/ent/2023/2-1/ent-v2-n1-p05-p.pdf)

Take $n>0$ such that $n(\xi-r)/8\in\mathbb Z$. Then $X^n=t_r^n16^{n(\xi-r)/8}$ is a rational power of two with integer exponent. The valuations of rational $X$ at every prime except $2$ vanish, so $X=\pm2^m$ with $m\in\mathbb Z$, and comparison at $2$ yields $m=(\xi-1)/2$. Consequently $\xi$ is an odd rational integer and $Y=2^{(\xi^2-1)/2}$ is a positive rational number.

The second charged factor has no distinguished root and equals $\pm1$ in the 5-adic limit. Multiplying its original factorization by $C_q$ before passage to the limit gives $C_{+1}(Y)=\pm C_\chi(X)$. This identity is now between rational numbers and can be checked in the usual real order. Both values are strictly positive since $2T^2\pm2T+1>0$. In particular the sign must be positive. For $\xi\ne1$ odd, $\xi^2>\xi$, so $Y>|X|$ and

\[
 C_{+1}(Y)=2Y^2+2Y+1>2|X|^2+2|X|+1\ge C_\chi(X).
\]

The remaining integer $\xi=1$ is excluded by its residue modulo $5$. This proves the asserted divergence and includes possible negative integer limits.

## Effective exclusion at each prescribed rational budget

Given rational $C>0$, take $B=\max(1,\lceil25C/216\rceil)$. In the three residual classes the argument gives $k_1,k_2\le B$ and $J\le B$ at every other root outside the three distinguished ones. For $q>B5^{h-1}/6$, all these other roots have $w\ge h$. At any chosen $h\ge4$, enumerate the three classes modulo $8\cdot5^h$ and the finitely many $k_1,k_2\le B$ and signs. Retain a class only if the following three congruences hold modulo $5^h$:
\[
 N_q\equiv\varepsilon_1(1+12k_1q),\quad
 C_q/5\equiv\varepsilon_2(1+12k_2q),\quad
 C_{q^2}/5\equiv\varepsilon_3 C_q/5 .
\]
All are periodic on these classes by Euler modulo $5^{h+1}$. If all depths retained a class, compatibility by reduction and compactness (or the finitely branching tree lemma) would yield a single 5-adic index and fixed multipliers and signs solving the three limiting identities above. The real-order contradiction rules this out even if all the trial representatives are composite. Thus the search for an empty depth terminates. It bounds the residual prime indices by $B5^{h-1}/6$; outside those classes the preceding estimates already imply $q\le\max(1,C)$. No particular large-budget depth is asserted.
