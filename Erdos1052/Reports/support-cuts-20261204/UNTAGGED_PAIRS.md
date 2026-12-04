# Independent paired words without named binary factors

Fix $k\ge1$, two ordinary endpoints $b_i,f_i\ge3$ for each $i$, and positive integer source cofactors $C_B,C_F$. Independent words have multipliers $M_i=2^{H_i}5^{W_i}$, intercepts $0\le U_i\le M_i-1$, and outputs $u_i=M_i b_i-U_i$, $v_i=M_i f_i-U_i$. A word occurs once in each source at these endpoints; the words for different indices may differ arbitrarily. Assume the exact equations and budgets
$$C_B\prod u_i=2^a+1,\quad C_F\prod v_i=5^e+1,\quad a=a_0+2\sum H_i,\quad e=e_0+2\sum W_i,$$
with fixed nonnegative offsets. The conclusions require no factorization or individual description of any $u_i$. All implied constants are effective and depend on the fixed data. Because the endpoint ratios $v_i/u_i$ are bounded both above and away from zero, $e\log5=a\log2+O(1)$.

**Cut inequalities.** For any nonempty $J\subseteq\{1,\ldots,k\}$, put $T=1+\sum_{i\notin J}(H_i+W_i)$. For all sufficiently large $a$,
$$\min_{i\in J}W_i\ll T\log(2+a),\qquad \min_{i\in J}H_i\ll T\log(2+e).\tag{1}$$

Indeed $v_i-u_i=(f_i-b_i)M_i$. Put $w=\min_{i\in J}W_i$, $A=C_F\prod_{i\notin J}v_i$, $B=C_B\prod_{i\notin J}u_i$. Then $e\ge w$, and
$$5^w\mid A(2^a+1)-B(5^e+1),\qquad 5^w\mid A2^a-(B-A).\tag{2}$$
The logarithmic heights of $A,B,B-A$ are $O(T)$ for the nonzero entries. $B/A$ is bounded uniformly because the endpoints are fixed and $M_i(b_i-1)\le u_i\le M_i b_i$, with a corresponding bound for $v_i$. In particular the integer on the right of (2) is nonzero for all sufficiently large $a$, uniformly in $J$. If $B=A$, its valuation is $v_5(A)=O(T)$. If $v_5(A)\ne v_5(B-A)$ the same bound follows from the ultrametric inequality. Otherwise put $z=(B-A)/A$. It is a rational 5-adic unit of logarithmic height $O(T)$, and the desired valuation is $v_5(A)+v_5(2^a/z-1)$. Yu's estimate for the two rational 5-adic units $2,z$ bounds the latter by $O(T\log(2+a))$. Only one logarithmic height moves. The one-unit specialization $z=1$ also follows from LTE. Interchanging $(2,a,B)$ and $(5,e,A)$ proves the other half of (1). [Gherga–Siksek, Theorem 5.4, (24)](https://wrap.warwick.ac.uk/id/eprint/186509/1/WRAP-efficient-resolution-Thue-Mahler-equation-2024.pdf).

**Opposite imbalances are compulsory.** Write $L=\max_i H_i/(1+W_i)$. Greedily remove an index with smallest $W_i$ in the remaining set and let $T_j=1+\sum(H_i+W_i)$ over the first $j$ removed indices. From (1), $T_{j+1}\le C(1+L)\log(2+a)T_j$ with $T_0=1$. Since $T_k\ge(a-a_0)/2$, taking $k$th roots gives
$$\max_i\frac{H_i}{1+W_i}\gg \frac{a^{1/k}}{\log(2+a)},\qquad
\max_i\frac{W_i}{1+H_i}\gg \frac{a^{1/k}}{\log(2+a)}.\tag{3}$$
For the second estimate peel by $H_i$, and use $e\asymp a$. The two maxima occur at distinct indices for large $a$ since the two quotients at one index have product less than one. In particular one paired word cannot suffice.

**Two pairs.** For $k=2$, (1) on the full set gives $\min H_i,\min W_i=O(\log a)$. If both minima were attained at one index, (1) on the other singleton would bound its two charges by $O((\log a)^2)$; the exact budgets contradict $a\to\infty$. Thus, up to interchanging indices, every sufficiently large realization has
$$W_1,H_2=O(\log a),\quad H_1=(a-a_0)/2+O(\log a),\quad W_2=(e-e_0)/2+O(\log a).$$
There is no resulting contradiction for two words with charges distributed in opposite directions. Named binary factors, if available, permit a separate finite-rank argument. The one-pair exact controls from Wall's solution and arbitrary-subset congruences for synthetic multiword inputs are given in [the computation](verify_untagged_pairs.py). The five known solutions are independently checked in [the existing control log](WORD_EFFECTIVE_CHECKS.txt).
