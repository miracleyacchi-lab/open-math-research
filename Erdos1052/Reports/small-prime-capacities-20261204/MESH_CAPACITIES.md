# Exact leading cost of the four small-prime budgets in the repeated-exponent mesh

Let \(B\to\infty\). Put a prime power \(p^{t_p}\) at each odd prime \(p\le B\), with \(1\le t_p\) and \(p^{t_p}\le 2B\). Set \(a=\sum_{p\le B,\ p>2}v_2(p^{t_p}+1)-1\), so the dyadic budget is exact. These hypotheses include the [earlier exponent refinements](../joint-budgets-20261204/REPEATED_EXPONENT_MESH.md), their rank interpolations and arbitrary additional choices of the small exponents within this size bound. For a fixed odd prime \(r\), write
\[
 S_r=v_r(2^a+1)+\sum_{3\le p\le B}v_r(p^{t_p}+1),
 \qquad E_r=\max(0,S_r-t_r)
\]
for \(B\ge r\). Here and below, sums indexed by \(p\) range over primes. Uniformly over **all** these choices,
\[
 E_r=\frac{r}{(r-1)^2}\operatorname{Li}(B)
          +O_{r,A}\bigl(B/(\log B)^A\bigr) \qquad(A>0\text{ fixed}).         \tag{1}
\]
In particular if \(m\) counts the anchors in the chosen assignment, then
\[
 \boxed{E_3+E_5+E_7+E_{11}=(4921/3600+o(1))m.}                         \tag{2}
\]
Every nonempty subfamily has the same first-order minimum at a fixed cutoff \(B\), or along any prescribed ranks \(m\to\infty\) for which it exists. This does not provide a lower bound for other supports. All the costs in (1) are positive for large \(B\).

**Replacing the small blocks.** For \(p>\sqrt{2B}\) the exponent is one. Changing all the other odd powers to exponent one changes the total incoming valuation by \(O_r(\sqrt B)\), uniformly: there are \(O(\sqrt B/\log B)\) such primes and each source is at most \(2B+1\). The target \(t_r\) is \(O_r(\log B)\). The binary exponent satisfies \(a=O(B)\) because \(v_2(p^{t_p}+1)=O(\log B)\) and there are \(O(B/\log B)\) primes. If \(r\mid 2^a+1\), the order of 2 modulo \(r\) is \(2d\) with \(a/d\) odd, hence \(v_r(2^a+1)=v_r(2^d+1)+v_r(a/d)=O_r(1+\log B)\). Thus it suffices to evaluate \(\sum_{p\le B}v_r(p+1)\).

**Arithmetic progressions.** By counting each power separately, this last sum equals \(\sum_{j\ge1}\pi(B;r^j,-1)\). Up to \(r^j\le(\log B)^{A+3}\), the Siegel–Walfisz theorem and partial summation replace these terms by \(\operatorname{Li}(B)/\varphi(r^j)\) with total error \(O_{A,r}(B/(\log B)^A)\); use a larger exponent in its error bound before summing \(O_{A,r}(\log\log B)\) terms. Above that threshold the elementary bound \(B/r^j+1\), summed geometrically until \(r^j\le B+1\), is \(O_r(B/(\log B)^{A+3}+\log B)\). Extending the main sum to infinity has smaller order than the allowed error. Finally \(\sum_{j\ge1}1/\varphi(r^j)=r/(r-1)^2\), giving (1). The finite quantitative examples below do not use an implicit asymptotic constant. [Siegel–Walfisz theorem, Theorem 11.2](https://metaphor.ethz.ch/x/2018/hs/401-3100-68L/IANTnotes2018.pdf#page=83)

**Converting to the exact anchor count.** A non-anchor has \((p+1)/2\) odd prime. For any fixed \(z\), all such \(p\), except finitely many depending on \(z\), avoid \(-1\bmod q\) for every odd prime \(q\le z\). By the Chinese remainder theorem and the prime number theorem for the fixed product modulus, their upper relative density among primes is at most \(\prod_{3\le q\le z}(1-1/(q-1))\). This tends to zero as \(z\to\infty\). Thus \(m=(1+o(1))\pi(B)\), uniformly in every exponent assignment. The four coefficients are \(3/4,5/16,7/36,11/100\). Their sum gives (2).

## Exact finite minima on the stored mesh

At fixed \(B,X\) initialize \(t_p=\max(1,\lfloor\log_p X\rfloor)\). Enumerate every subset of the admissible band reductions \(t_p=k\to k-1\) with \(k\ge3\) and \(3p^k\le B\le4p^k\). This includes orders of choosing primes different from the greedy tuning procedure. All subsets preserve the rank, the exact dyadic budget and odd-source support closure. The verifier also proves that all configurations in these six finite experiments are strictly deficient using an outward-rounded upper bound on the product with all optional powers lowered. It minimizes the **combined** excess, recomputing the binary contribution for each subset. The first three cutoffs are the three finite tunable-cutoff examples in the [earlier construction](../joint-budgets-20261204/CLOSED_LIMIT.md); the others use its basic cutoff \(2B-1\). The support interval is part of the minimization; these are not the minimum costs over arbitrary integers with the same rank.

| \(B\) | \(X\) | \(m\) | Subsets | \(E_3,E_5,E_7,E_{11}\) at a joint minimizer | Exact minimum | Lower bound from the unmodified tail |
|---:|---:|---:|---:|:---|---:|---:|
| 10,000 | 14,641 | 1,125 | 2 | 888, 380, 230, 129 | 1,627 | 1,592 |
| 40,000 | 51,529 | 3,898 | 2 | 3,125, 1,310, 810, 458 | 5,703 | 5,640 |
| 100,000 | 120,409 | 8,929 | 4 | 7,128, 2,991, 1,844, 1,057 | 13,020 | 12,935 |
| 300,000 | 599,999 | 24,401 | 4 | 19,423, 8,153, 5,056, 2,845 | 35,477 | 35,366 |
| 1,000,000 | 1,999,999 | 74,225 | 4 | 58,808, 24,547, 15,232, 8,620 | 107,207 | 107,032 |
| 5,000,000 | 9,999,999 | 331,605 | 8 | 261,131, 109,006, 67,718, 38,339 | 476,194 | 475,875 |

The last column is \(\sum_r\max(0,\sum_{\sqrt{2B}<p\le B}v_r(p+1)-\lfloor\log_r(2B)\rfloor)\) and holds even if the lower exponents are changed arbitrarily within the theorem's hypotheses. The [standard-library verifier](verify_mesh_capacities.py) reads back [mesh_capacities.csv](mesh_capacities.csv) and checks the five known unitary-perfect numbers have exact dyadic budgets and zero excess at all four primes. Their odd supports do not meet the large contiguous-support hypotheses in (1).
