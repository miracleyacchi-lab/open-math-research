# Superlinear growth of the binary direct-child product in odd-\(e\) H2

## Statement and scope

Consider the repository's FiveSupport H2 branch with odd \(e\). Its exact balance is
\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
   =2^{a+1}5^e\prod_{p\in P}p,
\]
where \(P\) consists of distinct primes other than \(2,5\). In this branch \(a=2s\), \(s\) odd. For a true binary root \(p\) (an ordinary prime supplied by \(2^a+1\)), let \(J_p\) be the product of its immediate ordinary child labels. Equivalently, \(p+1=2^{v_2(p+1)}5^{v_5(p+1)}J_p\). Write \(M_2=\prod_p J_p\) over all true binary roots. Empty child products equal \(1\).

There are absolute, effectively computable constants \(c>0\) and \(s_0\) such that every example in this branch with \(s\ge s_0\) satisfies
\[
 M_2\ \ge\ s\exp\!\left(\frac{c\log s}{(1+\log\log s)^5}\right).
\tag{1}
\]
In particular, for each fixed real \(A\ge0\) and \(C>0\) there is an \(s_1(A,C)\) such that \(M_2>C s(\log s)^A\) whenever \(s\ge s_1(A,C)\). For \(A=0\) there is also a proof using qualitative transcendence alone.

The argument uses the following results already recorded in the [squarefree signed packet proof](../squarefree-signed-20261204/README.md) and the [mixed-sign pairs proof](../mixed-sign-pairs-20261204/README.md).

* For composite \(s\), and for prime \(s\) outside the two exceptional residues \(67,3649\bmod 5000\), the preceding work gives \(M_2>s^2\), in the H2 range \(s\notin\{1,3\}\). It suffices to prove (1) when \(s=q\) is a prime in either exceptional class.
* With \(\chi(q)=(-1)^{(q^2-1)/8}\) and \(y=\chi(q)2^{(q-1)/2}\), put \(N=1+2y^2-2y,\ C_q=1+2y^2+2y,\ D=C_q/5\). The two signed packets \(N,D\) factor as disjoint products of actual binary roots. Their product is \((4^q+1)/5\), and \(D\equiv-1\bmod5\) in both exceptional classes.
* Each root in either packet has \(p=2\cdot5^wJ_p-1\) with even \(w\), and \(6q\mid5^wJ_p-1\). This last quantity is positive because \(p>1\). The nonfavorable-layer result provides a root \(p_0\) in \(N\) with **\(w=0\)**. This is stronger than the existence of a root with large \(J_p\). The two classes reduce to \(27,9\bmod40\), respectively, where the zero-charge result applies.

## Two simultaneous congruences

Write \(T=M_2/q\). There is a positive integer \(k\) with
\[
 J_0=1+6kq,\qquad p_0=1+12kq,\qquad k<T/6.
\]
Every other packet root has \(J_p\le M_2/J_0<T/(6k)\), since the product defining \(M_2\) includes both root factors. Consequently \(5^w J_p\ge 6q+1\) gives \(5^w>36kq/T\).

We may assume \(T<\sqrt q\), since the complementary case already gives (1) for large \(q\) after choosing \(c\le1/2\). Put \(m=\lfloor\log_5(36q/T)\rfloor\), which is positive and at least \(\tfrac12\log_5 q-O(1)\). Every packet root except \(p_0\) is \(-1\bmod5^m\). Their number may vary without bound; multiplying the congruences still introduces only a sign. Since \(D\equiv-1\bmod5\), its sign is negative. Thus for some \(\epsilon\in\{1,-1\}\),
\[
 D\equiv-1\pmod{5^m},\qquad N\equiv\epsilon(1+12kq)\pmod{5^m}.
\tag{2}
\]
In particular \(C_q+5=2(y^2+y+3)\) is divisible by \(5^{m+1}\). The roots of \(X^2+X+3\) are simple modulo \(5\), since the discriminant \(-11\equiv4\bmod5\). Hensel's lemma gives a root \(\alpha\in\mathbb Z_5^\times\) with \(v_5(y-\alpha)\ge m+1\). Define \(A=-1-5\epsilon-4\epsilon\alpha\). As \(N=C_q-4y\), the second congruence in (2) yields
\[
 12kq\equiv A\pmod{5^m}.
\tag{3}
\]
There are only two possible \(\alpha\)'s, both images of algebraic integers of norm \(3\) in \(K=\mathbb Q(\sqrt{-11})\).

Use the \(5\)-adic logarithm on units, normalized by \(\log_5 z=\tfrac14\log_5(z^4)\) on \(\mathbb Z_5^\times\); \(\log_5\) in this paragraph and below denotes this logarithm, while \(\log_5\) applied to a positive real in the definition of \(m\) denotes the real base-five logarithm. We have \(v_5(\log_5 2)=1\) by \(16=1+15\), and \(v_5(\log_5 y-\log_5\alpha)\ge m+1\). Furthermore \(2\log_5 y=(q-1)\log_5 2\). Substitution into (3) proves
\[
 {\cal L}=24k\log_5\alpha+(12k-A)\log_5 2,\qquad v_5({\cal L})\ge m+1.
\tag{4}
\]
Indeed \({\cal L}=24k(\log_5\alpha-\log_5 y)+(12kq-A)\log_5 2\).

## Qualitative conclusion

The numbers \(\log_5\alpha,\log_5 2\) are linearly independent over \(\mathbb Q\). A nonzero integral relation would give \(\alpha^u2^v\) a \(5\)-adic unit with logarithm zero, hence a root of unity. Taking the absolute field norm gives \(3^u4^v=1\), forcing \(u=v=0\). Baker–Brumer upgrades independence to the field of algebraic numbers. Therefore \({\cal L}\ne0\) for all \(k\ge1\), either embedding and either sign. See Dasgupta, [*Ranks of matrices of logarithms of algebraic numbers I*, Theorem 4.3](https://msp.org/ent/2023/2-1/ent-v2-n1-p05-p.pdf).

If \(q\to\infty\) along a sequence with \(T\) bounded, then \(m\to\infty\) and \(k<T/6\) stays bounded. The finite collection of nonzero values of \({\cal L}\) for these \(k,\epsilon,\alpha\) has bounded \(5\)-adic valuation, contradicting (4). This rules out every fixed linear slope, including on the two exceptional classes.

## Quantitative conclusion

Apply Fuchs and Pham, [*Commutative algebraic groups and \(p\)-adic linear forms*, Acta Arith. 169 (2015), 115–147, Theorem 2.1](https://doi.org/10.4064/aa169-2-2). The field is \(K\) at a place over 5, the group is \(G=\mathbb G_m^2\), and the algebraic point is \(\gamma=(\alpha^4,16)\). Both coordinates lie in \(1+5\mathbb Z_5\), with logarithm vector \(u=(4\log_5\alpha,4\log_5 2)\). For the standard torus exponential these are in its domain. If a strictly smaller fixed analytic chart is used, multiply \(u\) by a fixed power of 5 and replace \(\gamma\) by the corresponding fixed power. This changes only constants.

The hyperplane \(W_k\) is the kernel of the form with coefficients \((24k,12k-A)\), both in \(\mathcal O_K\). Its slope is irrational over \(\mathbb Q\), because the second coefficient contains a nonzero multiple of \(\alpha\), while the first is a nonzero integer. The torus is disjoint from \(\mathbb G_a\), and \((G,W_k)\) is semistable over \(\overline{\mathbb Q}\) as required in Theorem 2.1. Indeed every one-dimensional connected subtorus has a rational Lie line, and hence the projection of \(W_k\) to every one-dimensional quotient is surjective. Its slope ratio in the theorem's sense thus increases from \(1/2\) to \(1\). Quotients of dimension two preserve the original ratio.

The algebraic point has bounded height independent of \(k\), and the logarithmic heights of the two form coefficients are \(\le \log k+O(1)\). The group, basis, field and prime are fixed, and the two embeddings and two signs constitute a finite family. Theorem 2.1, in dimension \(n=2\) with fixed point and the above nonvanishing, gives the uniform effective estimate
\[
 v_5({\cal L})\ \ll\ \log(3k)\bigl(1+\log\log(3k)\bigr)^5 .
\tag{5}
\]
The exponent \(5\) is \(n+3\) in that theorem. The implied constant has not been evaluated numerically.

Since \(k<T/6\), (4) and (5) show, for \(T<\sqrt q\) and sufficiently large \(q\),
\[
 \log q \ll \log(3T)\bigl(1+\log\log q\bigr)^5.
\]
Absorbing the additive constant \(\log3\) gives (1). The cases \(T\ge\sqrt q\) and \(M_2>s^2\) have already been accounted for. Finally \(\log s/(1+\log\log s)^5\) grows faster than \(\log\log s\), giving the asserted exclusion of \(C s(\log s)^A\). This bound permits unbounded superlinear \(M_2\), provides no absolute bound for \(s\), and supplies no conclusion for general even \(e\).

## An elementary gap for distinct multipliers

Fix \(C>0\), \(0<\delta<1/2\), a residue \(q\bmod8\), and the sign \(\epsilon\) in (2). Consider examples with \(T\le Cq^\delta\) and sufficiently large \(q\). At precision \(m=\lfloor\log_5(36q^{1-\delta}/C)\rfloor\), (2) still holds. The inherited isometry
\[
 v_5(C_f/5-C_g/5)=v_5(f-g),\qquad f=g\bmod8,\ f\ne g
\]
fixes at most one \(q\bmod5^m\) from \(D\equiv-1\). Then \(q\bmod 8\cdot5^m\) fixes \(N\bmod5^m\) by Euler's theorem for the powers of 2, and \(5\nmid12q\) fixes \(k\bmod5^m\) from the other congruence. If a second example \(q'>q\) in this branch has a different \(k'\), then for large \(q\), \(0<k<Cq^\delta/6<5^m\) forces \(k'\ge5^m\). Therefore
\[
 q'\gg_{C,\delta} q^{(1-\delta)/\delta}.
\]
In particular, the number of distinct multipliers realized in a fixed branch by exponents up to \(X\) is \(O_{C,\delta}(1+\log\log X)\), by ordering their first occurrences and iterating the gap inequality. This counts multipliers, and leaves open how many distinct primes can realize the same multiplier.
