# A strict root disk for every genuine unique-supply forest

2026-12-07 JST. Extension of `continuation_positive_check.md`. The earlier completed manuscripts are unchanged.

**Outcome.** The bound previously proved using the odd-e, 3-free branch extends to every genuine ordinary-prime forest arising from the exact two-source balance, with no restriction on either source exponent's parity. Every complex root of every specialized tree polynomial lies in

\[
|z|<\rho,\qquad \rho^3-\rho^2-1=0,\quad 1<\rho<3/2.
\]

The prime-value irreducibility, charged-root irreducibility, and pairwise coprimality consequences therefore hold on all exact-E branches. The proof uses unique supply in an essential way to handle the only two weak vertices, 3 and 11. It does not give a degree bound, a bound on charge or forest size, or an upper bound on a or e. No optimal-radius claim or search is made.

## 1. Exact hypotheses and the role of unique supply

Let P be a finite set of distinct primes outside {2,5}. A genuine ordinary-prime forest on P has, at each vertex p,

\[
p+1=2^{h_p}5^{w_p}\prod_{q\in C(p)}q,
\qquad h_p\ge1,\quad w_p\ge0,
\tag{1}
\]

where h_p,w_p are integers, C(p) is precisely the set of ordinary prime factors in this row, and each ordinary prime occurs as a child in at most one row globally. All ordinary factors occur to exponent one. The children are themselves vertices, with their own complete rows. Since every child q satisfies q< p, the directed child graph is acyclic; the global uniqueness of the parent makes it a forest.

These properties follow for every actual exact two-source balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.
\tag{2}
\]

Indeed, taking the valuation at an ordinary prime shows that its total supply from the two sources and all rows is exactly one. A prime outside {2,5} that is not in P cannot occur on the left. Thus each ordinary row has exactly the form (1), with no repeated child, and different rows cannot supply the same ordinary prime. A root receives its unique supply from one of the two sources. The proof below uses only (1) and global unique supply, and therefore applies both to the binary-source forest D2 and to the five-source forest D5, as well as their union. The variable Z continues to represent the power of 2 in every row, including rows in D5.

For each vertex define the specialized tree polynomial

\[
F_p(Z)=5^{w_p}Z^{h_p}\prod_{q\in C(p)}F_q(Z)-1.
\tag{3}
\]

It has integer coefficients, positive leading coefficient, and constant term -1. Induction from (1) gives the actual prime evaluation

\[
F_p(2)=p.
\tag{4}
\]

Two immediate structural consequences will be used explicitly.

1. A subtree that contains no vertex 3 has root prime congruent to 1 modulo 3. Otherwise its root row would be divisible by 3, forcing a child 3 inside that subtree. The root is a prime different from 3, so its only remaining nonzero residue class is 1. The same statement holds for every vertex of that subtree.
2. At most one child subtree of any vertex can contain 3. The subtree rooted at 11 necessarily contains 3, because 11+1=4*3. In particular, 3 and 11 cannot simultaneously be children of the same vertex.

These facts require the actual complete rows and unique prime vertices. They are not assertions for arbitrary recursively defined polynomials or formal forests with repeated labels.

## 2. Constants and the three lower bounds

Let rho be the unique number greater than 1 satisfying

\[
\rho^2(\rho-1)=1.
\]

The left side is strictly increasing on r>1. Evaluation at sqrt(2) and at 3/2 shows

\[
\sqrt2<\rho<3/2.
\]

Set

\[
K=\rho^2=\frac1{\rho-1},\qquad A=K-1.
\]

Then K>2, A>1, and

\[
\rho K-1=K,\qquad
\rho^4-\rho^2-1=\rho,\qquad
\rho^3 A-1=K+\rho-1>K.
\tag{5}
\]

We will prove a bound with this fixed K for every complex z with |z|>=rho. The invariant does not vary with |z|.

**Theorem.** For every genuine forest satisfying (1) and global unique supply, and every complex z with |z|>=rho,

\[
\boxed{
|F_p(z)|\ \ge\ 
\begin{cases}
A,&p=3,\\
\rho,&p=11,\\
K,&p\notin\{3,11\}.
\end{cases}}
\tag{6}
\]

All three right-hand sides are positive. Consequently every complex root alpha of every F_p, and of every finite forest product, satisfies the strict bound

\[
\boxed{|\alpha|<\rho<3/2.}\tag{7}
\]

## 3. Proof of the theorem

Write r=|z|>=rho. We use induction over the actual tree, starting at leaves. All bounds are valid on the boundary r=rho.

### 3.1 The exceptional vertices 3 and 11

The actual row of 3 gives

\[
F_3(Z)=Z^2-1,\qquad |F_3(z)|\ge r^2-1\ge K-1=A.
\]

The actual row of 11 gives

\[
F_{11}(Z)=Z^2(Z^2-1)-1=Z^4-Z^2-1.
\]

Using the preceding estimate rather than assuming a uniform K bound at its child,

\[
|F_{11}(z)|\ge r^2|F_3(z)|-1
\ge \rho^2 A-1
=\rho.
\]

Thus both exceptions are nonzero throughout the closed exterior of the disk.

### 3.2 All other leaves

A pure leaf has w_p=0 and p=2^(h_p)-1. The possibility h_p=1 gives 1, not a prime, and h_p=2 gives precisely the already treated vertex 3. Every other pure leaf therefore has h_p>=3, so

\[
|F_p(z)|\ge r^{h_p}-1\ge\rho^3-1=K.
\]

A charged leaf has w_p>=1 and h_p>=1. It satisfies

\[
|F_p(z)|\ge5r-1\ge5\rho-1>K.
\]

The last inequality follows, for example, from rho>1 and K<9/4: the left expression exceeds 4 whereas K<9/4.

### 3.3 An internal vertex with child 3

Every other child subtree is 3-free by unique supply. In particular, no other child is 11, and all other children have the strong lower bound K by induction. Put d=|C(p)|>=1. If p is not the exceptional vertex 11, then

\[
|F_p(z)|\ge5^{w_p}\rho^{h_p}A K^{d-1}-1.
\tag{8}
\]

There are three possibilities.

- If w_p=0 and d=1, the actual label is p=2^(h_p)*3-1. The value h_p=1 gives the excluded ordinary label 5, and h_p=2 gives the already treated label 11. Thus h_p>=3, and (8) is at least rho^3 A-1=K+rho-1>K.
- If w_p=0 and d>=2, then h_p>=1 and K^(d-1)>=K. The same bound follows because rho*K=rho^3.
- If w_p>=1, then K^(d-1)>=1 and (8) is at least 5rho*A-1>5rho-1>K, because A>1.

This proves the strong bound for every nonexceptional parent with child 3.

### 3.4 An internal vertex with child 11

The child 11 has already supplied the only occurrence of 3, via its own row 11+1=4*3. Unique supply prevents 3 from also dividing the parent's row p+1. Therefore p is congruent to 1 modulo 3. Every other child subtree is 3-free, so its root is also congruent to 1 modulo 3, by Section 1. Reducing the exact parent row (1) modulo 3 gives

\[
2\equiv p+1
\equiv (-1)^{h_p+w_p}\,11\prod_{q\ne11}q
\equiv 2(-1)^{h_p+w_p}\pmod3.
\]

Consequently

\[
\boxed{h_p+w_p\text{ is even}.}\tag{9}
\]

This is the unique-supply restriction that restores the strong bound after the weak child 11. All other children have lower bound K. If w_p=0, then (9) implies h_p>=2, so

\[
|F_p(z)|\ge\rho^2\rho K^{d-1}-1
\ge\rho^3-1=K.
\]

If w_p>=1, then h_p>=1 suffices, giving

\[
|F_p(z)|\ge5\rho\rho K^{d-1}-1
\ge5K-1>K.
\]

### 3.5 All other internal vertices

If none of the d>=1 children is 3 or 11, each child has lower bound K by induction, regardless of whether a deeper descendant is 3. Then

\[
|F_p(z)|\ge5^{w_p}\rho^{h_p}K^d-1
\ge\rho K-1=K.
\]

The cases exhaust all vertices because children 3 and 11 cannot occur together. This proves (6), including its boundary values. The strict root disk (7) follows at once. The empty forest polynomial is 1 and has no roots. No bound on depth, branching, or total charge was used. □

## 4. Highest-five-degree coefficients also satisfy this disk

The previously proved identity for a genuine forest is

\[
[U^W]P_F(Z,U)=Z^{H(B)}\prod_T Q_T(Z),
\tag{10}
\]

where W>0 is its total five-charge, B is the ancestor closure of the vertices with positive five-charge, and the T are the maximal complete pure subtrees outside B, including whole pure root components. Here a different letter B is used for the ancestor set to avoid confusion with the constant A=K-1.

Each Q_T is the specialization of a genuine pure subtree. It therefore satisfies the all-branches theorem, whether or not it contains 3 or 11. Formula (10), and the zero roots of its monomial factor, imply the same strict disk for the highest-U coefficient on every branch. If W=0, the whole forest is pure and the conclusion follows directly. This use of (10) does not assert a polynomial identity between the source forest and Z^a+1.

## 5. Irreducibility and coprimality on every exact-E branch

For completeness, the consequences of the disk and the prime evaluation (4) are proved here without a parity restriction.

If G is a nonconstant integer polynomial whose roots alpha have real part less than 3/2 and G(1) is nonzero, then

\[
|2-\alpha|^2-|1-\alpha|^2
=3-2\operatorname{Re}\alpha>0.
\]

Multiplication over its roots, with the same absolute leading coefficient on both sides, proves

\[
|G(2)|>|G(1)|\ge1.
\tag{11}
\]

Thus monicity is not required. Let k_p be the exact multiplicity of Z-1 in F_p and set

\[
G_p(Z)=F_p(Z)/(Z-1)^{k_p}.
\]

This is an integer polynomial with constant term +1 or -1, hence is primitive. It has G_p(1) nonzero and G_p(2)=p, so it is nonconstant. All its roots satisfy (7). If it factored over Q, Gauss's lemma would give a product of two nonconstant integer polynomials. Neither factor vanishes at 1, so (11) makes the absolute value of each factor at 2 an integer at least 2, contradicting the prime value p. Hence

\[
\boxed{G_p\text{ is irreducible over }\mathbb Q.}\tag{12}
\]

If the vertex p itself has w_p>0, then

\[
F_p(1)=5^{w_p}\prod_qF_q(1)-1\equiv-1\pmod5,
\]

so k_p=0 and F_p itself is irreducible. Positive charge somewhere in the descendants is not sufficient for this particular argument; the condition concerns the vertex p itself.

For distinct genuine vertices p and q, their primitive irreducible G_p,G_q have positive leading coefficients. A common factor would therefore imply G_p=G_q, but evaluation at 2 would give p=q. They are consequently pairwise relatively prime. Any forest product, after removing all of its factors Z-1, is squarefree over Q. These statements now apply equally to D2 and D5. A forest product with several roots is not thereby claimed to be irreducible.

## 6. Exact scope and remaining limitation

This proof assumes the actual prime labels, complete rows, and global unique supply that follow from exact E. It neither assumes odd e nor excludes 3 from the forest. The exceptional rows at 3 and 11 and the parity restriction (9) replace the earlier branch restriction. No assumption e>=41 is required, so the conclusion applies in particular to both parity branches of H2.

The new assertion is a degree-independent bound on the complex roots and a precise rational factorization of each tree polynomial. It is not a bound on that polynomial's degree. The multiplicity of Z-1, the degree of G_p, the number of tree components, total charge, and the source exponents remain unbounded by this argument. The source relation is an equality after evaluation at Z=2; no step promotes it to a polynomial identity. Consequently neither a finiteness theorem for the original family nor a solution of H2 has been obtained here.

The comparison point is the earlier `continuation_positive_check.md`: its root disk and prime-value consequences were proved on the odd-e branch, where the absence of 3 avoided these exceptional cases. The present manuscript supplies the missing all-branches argument. The proof is elementary and does not invoke a new external analytic or irreducibility theorem. The previous manuscripts remain unchanged, and no new search for an optimal radius, finite parameter exclusion, or formal Lean acceptance is claimed.
