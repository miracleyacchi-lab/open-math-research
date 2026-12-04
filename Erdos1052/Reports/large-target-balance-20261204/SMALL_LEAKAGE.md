# Exponential upper bound for leakage and its sharp minimum on prescribed rows

Write \(f(x)=\log x/\log\log x\) for \(x\ge4\), and \(f(x)=0\) below 4. Let \(V_Y(z)=\sum_{q\le Y}v_q(z)\log q\) over primes. For \(0\le\kappa<1/104\) and any \(0<\lambda<1/104-\kappa\), uniformly in all prime bases \(p\) and all sufficiently large \(t\),
\[
 \frac{V_{2t\exp(\kappa f(2t))}(p^t+1)}{t\log p}
       \ll_{\kappa,\lambda} \exp(-\lambda f(2t)).                      \tag{1}
\]
This strengthens the previous whole-row relative error \(O_\kappa((\log\log(2t))^2/\log(2t))\). In particular the inequality holds for the high rows of every exact solution, using a common lower exponent threshold \(T\) on both sides in the cutoff and error when \(t\ge T\).

## Exponential tail for missing packet indices

Write \(t=2^v u\) with \(u\) odd. Give \(b=2^v d\), \(d\mid u\), probability \(\varphi(2b)/t=\varphi(d)/u\), and put \(X=t/b\). The local missing exponents are independent, with \(\Pr(r^j\mid X)=r^{-j}\) for \(1\le j\le v_r(u)\). For fixed \(0<s<1\),
\[
 {\mathbb E}X^s\le\prod_{r\mid u}(1-r^{s-1})^{-1}
 \le\exp\!\left(C_s(\log(2t))^s\right)=\exp(o_s(f(2t))).             \tag{2}
\]
Indeed local summation is bounded by \(\sum_{j\ge0}r^{(s-1)j}\). In the logarithm of the product, bound each term by \(C_s r^{s-1}\). Sum over all integers up to \(A=\log(2t)\); there are at most \(\log t/\log A\) prime divisors above \(A\), each contributing at most \(A^{s-1}\).

Put \(F=f(2t)\), \(D=1/104-\kappa\), \(Y=2t\exp(\kappa F)\). The exact packets are \(\Phi_n(p)\) with \(n=2b\). Each differs in log mass from \(\varphi(n)\log p\) by at most \(2/(p-1)\). Across packets with \(n>2\) the total imprimitive log mass is at most \(\log(2t)\); for \(n=2\) keep its entire mass with the small packets. These facts are proved in [ORDER_MASS](../support-cuts-20261204/ORDER_MASS.md). By (2) the packets with \(X>\exp(DF)\) carry at most \(\exp((-sD+o_s(1))F)\) of the total expected mass. Their packet-approximation errors and the imprimitive contribution have total fraction \(O((\sqrt t+\log t)/(t\log2))\), negligible here.

On the remaining packets \(n=2t/X\) and \(f(n)=(1+o(1))F\) uniformly. Primitive targets \(q\) are 1 modulo \(n\). For \(q\le Y\) there are at most \(Y/n\) candidate integers, and by C. L. Stewart's Theorem 1.2, equation (1.9), their multiplicity at any one \(q\) is \(<q\exp(-f(q)/52)\log p\) since \(q\nmid n\). The large-\(q\) cutoff is uniform in prime \(p\) because \(\omega(p)=1\). Using \(\varphi(n)\gg n/\log\log(3n)\) gives, relative to the packet baseline \(\varphi(n)\log p\), the upper bound
\[
 \ll (Y/n)^2e^{-f(n)/52}\log Y\log\log(3n)
       \le X^2\exp((-2D+o(1))F).
\]
The trivial bound from the packet mass is \(O(1)\). Since \(\min(1,z^2)\le z^s\), the expected relative fraction is \(\le\exp((-sD+o_s(1))F)\) again by (2). Take \(sD>\lambda\). The same proof with \(t\ge T\) uses eventual monotonicity of both the cutoff and \(f\). [Stewart, *On divisors of Lucas and Lehmer numbers*, Theorem 1.2](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf)

## Endpoint second moment

For every \(p,t\) as above, with an absolute implied constant,
\[
 \sum_q v_q(p^t+1)(\log q)^2
  \ \ge\ t\log p\left(\log(2t)+\frac{f(2t)}{104}-O(\log\log(3t))\right). \tag{3}
\]
For each sufficiently large packet \(n\), let \(L_n=n\exp(f(n)/104)\). For \(0\le z\le f(n)/104\) the same count at \(L_n e^{-z}\) bounds the fraction of primitive log mass below it by
\(\ll\min(1,\log n\log\log(3n)e^{-2z})\) relative to \(\varphi(n)\log p\). Below \(n\) there are no primitive factors. Integrating in \(z\) bounds the total positive-part shortfall \(\sum_{\rm primitive}v_q(\Phi_n(p))\log q\,(\log L_n-\log q)_+\) by \(O(\varphi(n)\log p\log\log(3n))\). The same bound holds by increasing the absolute constant for the fixed finite set of small \(n\), since their absolute packet masses are \(O(\varphi(n)\log p)\). In the special \(n=2\) packet all mass (including the dyadic part for odd \(p\)) meets the baseline \(\log 2\); the extra \(f(2)/104\) is zero.

In summing, the packet normalization errors and all imprimitive loss each get multiplied by at most \(O(\log(2t))\). Their total \(O((\sqrt t+\log(2t))\log(2t))\) is \(O(t\log p)\). The previously proved identity \({\mathbb E}\log X=\sum_{r^j\parallel u}(1-r^{-j})\log r/(r-1)\ll\log\log(3t)\) gives the mean \(\log n\). Also \(f(n)\ge f(2t)-O(1+\log X)\) by the bounded derivative of \(v/\log v\) in \(v=\log x\) for \(x\ge4\), allowing the finite lower range. This proves (3), including variable base. For exact \(N\), row summation and column balance replace the left by \(\sum_{q\mid N}t_q(\log q)^2+(\log2)^2\). The endpoint correction does not bound \(t\).


## Sharp individual minima; arbitrary simultaneous overlap of primitive targets

Fix \(Y\ge2\), a finite list of integers \(t_i\ge1\), and any finite nonnegative integer matrix \(e_{ij}\). There are distinct odd primitive target primes \(r_j>Y\) (use columns with at least one positive entry), and infinitely many choices of distinct prime bases \(p_i\), with the following specifications:
* On each selected row \(p_i^{t_i}+1\) the complete part supported on primes at most \(Y\) is exactly 2.
* \(v_{r_j}(p_i^{t_i}+1)=e_{ij}\). If \(e_{ij}>0\), the order of \(p_i\) at \(r_j\) is precisely \(2t_i\).
* Any two selected rows have no common odd prime divisor outside the marked columns. Equivalently their gcd is exactly \(2\prod_jr_j^{\min(e_{ij},e_{i'j})}\).

For each \(j\), choose \(r_j\equiv1\pmod {2\operatorname{lcm}_i t_i}\) by Dirichlet's theorem. Choose \(p_i\equiv1\pmod4\) and modulo all odd primes up to \(Y\). In each marked column, choose residue 1 for zero entries. For positive entries there exists an element of order \(2t_i\) in the cyclic group \(\mathbb F_{r_j}^*\). It is a simple root of \(z^{t_i}+1\), since \(r_j>t_i\). Given a root modulo \(r_j^a\), exactly one of the \(r_j\) lifts mod \(r_j^{a+1}\) is still a root, by binomial expansion and the nonzero derivative. Lift to level \(e_{ij}\) and take any other lift at the next level. CRT gives one reduced class per row. We may successively exclude every odd unmarked factor of earlier rows by requiring residue 1 there as well, and choose each new base larger than the previous rows. Dirichlet supplies infinitely many choices at each step. This proves the specifications with *arbitrary* exponents, including ones whose odd part has many divisors. The exact minimum positive leakage is therefore \(\log2\) on any odd row, and its relative size has infimum zero even with fixed \(t,Y\) and any given collision pattern. This is about prime powers not yet required to be blocks of a perfect number. [Dirichlet's theorem](https://math.mit.edu/classes/18.785/2018fa/LectureNotes18.pdf)

## The same configurations occur in support-closed, dyadically exact near-solutions

Strengthen the previous assertion by requiring \(t_i\ge4\). All selected \(p_i^{t_i}\) can occur **as exact blocks of one integer** in the [fully closed multi-root construction](../support-cuts-20261204/MULTIROOT_RESERVOIR.md). This can be done at every sufficiently large crossing of that construction, for the specified fixed finite input. In particular by taking a diagonal sequence the number of rows, their exponents and the cutoff can all diverge; the positive leakage remains exactly \(\log 2\) on each selected row. The ambient numbers have exact dyadic balance, all source outputs inside the support, \(m\to\infty\), and positive abundance gap \(\le\exp(-c\log m/\log\log m)\). The marked-target capacities from *other*, unselected rows are unrestricted; odd balance for the whole integer is not asserted.

Use just the first abundance tuning stage in the cited construction. As shown there, this already achieves the stated error rate. At crossing \(B\), every odd prime up to \(B\) initially has exponent \(\lfloor\log_p(2B-1)\rfloor\); only exponent-three and exponent-two rows are altered. Let \(x_i=(2B-1)^{1/t_i}\). All primes in \([x_i/2,3x_i/4]\) have exactly exponent \(t_i\) once \(B\) is sufficiently large, so none of these can be changed. The modulus in sequential Dirichlet choices might increase with \(B\); instead use the following simultaneous selection.

Fix large \(K\ge Y\) (chosen in terms of the finite input below), and include all odd primes through \(K\) except the marked primes in the forced residue 1 conditions. Construct the reduced classes as above without the sequential exclusions, with *one fixed common modulus* \(D\); use the largest necessary power at each marked prime and pick a representative lift of every class there. Choose the bases independently uniformly among primes in the specified intervals and reduced classes. The fixed-modulus prime number theorem gives \(\asymp x_i/(\varphi(D)\log x_i)\) choices, with absolute upper/lower comparison constants once \(B\) is sufficiently large depending on the fixed data. Equal bases and any bases coinciding with the fixed marked primes may be discarded with probability \(o(1)\).

For an unmarked \(q\) with \(K<q\le(\log B)^4,\ q\nmid D\), the conditional probability \(q\mid p_i^{t_i}+1\) is at most \(C t_i/(q-1)\) with an absolute \(C\) for large \(B\). Indeed there are at most \(t_i\) roots modulo \(q\). Apply Brun–Titchmarsh at \(3x_i/4\) to their reduced CRT classes modulo \(Dq\); \(\log(x_i/(2Dq))\ge\tfrac12\log x_i\) uniformly in this range for the fixed input. Divide by the preceding lower bound. For a pair of independent bases, multiply these bounds and sum over \(q>K\). The total over all pairs is \(O(\sum_{i<i'}t_i t_{i'}/K)\). Choose \(K\) large enough that this is less than \(1/4\). The absolute implied constant is independent of \(D,K\); only the lower threshold in \(B\) changes. [Prime number theorem in progressions](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf) · [Brun–Titchmarsh inequality](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/BrunTitchmarsh.pdf)

For \(q>(\log B)^4\), condition on the first member of a pair. Its row is at most \(2B\), with \(O(\log B)\) prime factors. For each such \(q\) at most \(t_{i'}(x_{i'}/q+1)\) *integers* in the second interval can solve the required congruence. Summing then dividing by the prime choice count gives
\[
 O_{\rm fixed}\big(\log B\log x_{i'}((\log B)^{-4}+1/x_{i'})\big)=o(1).
\]
Summing over pairs leaves positive probability of the full prescription. This proves the embedded assertion without a uniform prime theorem for growing matrix data. It does not estimate how soon a specified matrix appears in \(B\). In particular these specially selected high rows need not dominate the total log mass of all high rows.

This gives a stronger obstruction than looking at isolated rows: an arbitrarily complex primitive incidence table and a jointly **minimal** small-prime loss can coexist with macroscopic support closure, the exact 2-budget and approximation from below. A global proof must use other information, for example the receiving rows' exact multiplicities and their further outputs.


[Control script](verify_small_leakage.py) and [executed results](SMALL_LEAKAGE_LOG.txt): 1000 exact packet generating functions and the five known solutions (including full column counts). The rows \(13077541^4+1,\ 58083986941^8+1,\ 205981861^4+1\) all have small-prime part exactly 2 at \(Y=7\); at 17 and 97 their multiplicity vectors are \((1,0),(2,1),(0,1)\), and no two rows share an unmarked odd prime. Full factorization is unnecessary for these claims: each intersection is computed by an integer gcd. The bases are certified by trial division. The residue-exclusion and exact one-copy dyadic assertions are formalized in [LeakageClasses.lean](LeakageClasses.lean) and [kernel-checked on Lean 4.33.1](LEAKAGE_CLASSES_KERNEL.txt). No numerical threshold for Stewart, and no bound on the maximum exponent of a perfect number, is inferred from these checks.

