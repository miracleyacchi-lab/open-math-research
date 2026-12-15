# Plane compression, old kernels and a seven-unit rank test

**M.** In the notation of the preceding line-contact paper, suppose $a\ge5$, $b\ge300a$, $1\le d=E-L\le L-3$, $p<c$. Every hypothetical generic defect satisfies the additional test
$$
 \boxed{\min(am-H,7)s\ \le\ H w.} \tag{P}
$$
For example this excludes $m=2,H=3$ if $d\ge.44 L$ and $m=2,H=4$ if $d\ge.68L$: use $s=d-H+m+j,\ w=L-m-j$. The test has no restriction on the two projections of $J_i$. It uses the exact radial kernel and the sequential inequality (*) in the line-contact paper, and the lex shadow estimate cited in CONTACT_SHADOW.md.

## Plane compression

Suppose (P) fails. Take $a$ selected labels and distribute
$M_0=\min(am,H+7)$ dimensions as equally as possible among their $J_i$, using general subspaces of those dimensions. Each chosen dimension is at most $m$ and at most $b-a$ since $H<E\le2L$. Their tangent lifts are independent modulo the selected radials: the selected first marks form a basis, so any dependence requires each second velocity to lie in the span of the selected second marks. The second projection of a chosen plane is disjoint from that span modulo the own mark. Indeed for a fixed label, the outside second marks span its entire own quotient, and hence one can choose $a-1$ independent modulo that projection by the dimension bound. Generic permutation symmetry fixing the own label makes this true for any specified $a-1$ labels. Here one may choose auxiliary general subplanes of the given dimension at **all** marks before selecting that label; the finite choices of dimensions and labels are simultaneous open tests. Thus every second velocity is zero projectively. Independence of the selected second marks now forces the same for first velocities.

Let $H_0\le H$ be the span dimension of the projected planes. In a concatenation of their bases keep $\min(M_0,H_0+7)$ vectors spanning that same space, retaining a basis and then any needed additional vectors. There are $e_0=\min(M_0-H_0,7)$ scalar relations. Since $e_0s>H_0w$, the map summing tensors of these vectors with coefficients in the corresponding $P_i$ has nonzero kernel: its domain dimension $(H_0+e_0)s$ exceeds $H_0p$. Choose a general nonzero kernel element. By the exact radial argument the outside coefficients belong to $P_j$; summing several terms per selected label uses linearity of the derivative corrections. Some outside coefficient is nonzero by selected independence. The span of the outside coefficients has dimension $1\le e\le e_0\le7$, because the selected coefficient matrix has its rows in the ordinary scalar relation space. These operations preserve outside-label symmetry, by making basis choices on selected-space charts and taking generic kernel elements as in the line-contact paper.

## Uniform exclusion of the outside coefficients

Use the notation of (*) there with $R=r-a$; $ab-R\le2.02 b$, $R-a\ge(a-2.02)b$, and the ranks of the outside coefficients are at least $a-2$ as before. We have $f\le e-1\le6$, $b-f-z\ge.99b$. If $a\ge7$ then (*) gives, dividing by $b$,
$$
 .99\{a(a-1)/2-1\}-1.2\le 6(2.02)+12.25/300+a/100 ,
$$
impossible already at $a=7$ and thereafter.

Now let $a=5,6$. The pencil $C(x)v=F(v)^t x$ has generic rank exactly $f$: every $(f+1)$-minor vanishes on the $R$ generic first marks and has degree at most seven. Indeed $R\ge\binom{a-1+7}{7}$ and evaluation at that many generic projective points detects every homogeneous polynomial of degree seven (point evaluations span the dual since no nonzero polynomial vanishes identically); multiply lower degrees by a monomial. Thus $z=0$ by differentiating the constant rank at each mark. Then (*) gives
$$
 .99\{a(a-1)/2-1\}\le 2.02f+12.25/300+a/100 ,
$$
impossible for $a=6$ or $f\le4$.

It remains to handle $a=5,\, f=5,6,\, f+1\le e\le7$. Put
$$
 U=\langle x\otimes v:\operatorname{rank}C(x)=f,\ v\in\ker C(x)\rangle,\qquad h_0=\dim U .
$$
We have $h_0\ge19$ for $e=6$, and $h_0\ge22$ for $e=7$. To justify this choose a rational kernel frame $D(x)$ on a pivot chart. Its columns together as $x$ varies span $\mathbb C^e$, since this is true over the entire rank-$f$ open by the spanning outside coefficients, and any constant linear functional vanishing on a dense chart vanishes on the kernel throughout that open by local frames. Clear denominators homogeneously and take an indeterminate combination $D(x)u$ of its columns. Its $e$ coordinate polynomials are independent. After a constant basis change take distinct leading monomials. Products by the five first variables give at least the number of distinct monomials in their upper shadow as a lower bound for $h_0$, since the span dimension of all coordinate products equals the vector span dimension on the parameter domain. Group the monomials by identical $u$-exponent. In each group they have a common first-variable degree, so the lex shadow theorem in the normalization of CONTACT_SHADOW.md gives the bounds for group sizes $1,\ldots,7$:
$$
 5,\ 9,\ 12,\ 14,\ 15,\ 19,\ 22.
$$
These are obtained by multiplying the lex segment in five variables by all five variables. The list is subadditive up to seven by inspection, proving the claim after summing the disjoint groups.

Finally $F$ vanishes on $U$ after viewing it as a linear map $\mathbb C^a\otimes\mathbb C^e\to(\mathbb C^b)^*$. Allowing $h_0(ae-h_0)$ parameters for $U$ and $(ae-h_0)b$ for the map, while each second mark costs $f$ by orthogonality, dominance implies
$$
 R f\le h_0(ae-h_0)+(ae-h_0)b .
$$
But $R\ge2.98b$, $f\ge5$, $ae-h_0\le13$ and $h_0(ae-h_0)\le35^2/4$, impossible since $b\ge1500$. This proves (P).

**O.** (P) is not an exclusion of all higher contacts or of full support $p=c$.
