# A uniform complex-root bound from the pure-leaf minimum

2026-12-07 JST. Positive follow-up to `continuation_global_arithmetic.md`. The completed earlier manuscript is unchanged. Starting repository snapshot `1762870128a1b99e1c045990fb5279046d46560a`.

**Outcome.** A genuine unconditional inequality was obtained on the odd-e branch: every complex root of the specialized binary forest polynomial P_(D2)(Z,5), and of its highest-five-degree coefficient, has modulus less than rho_3, where rho_3^3-rho_3^2-1=0 and rho_3<3/2. It uses the actual absence of 3 in D2 and requires no bound on degree, depth, branching, number of pure components, or total five-charge. A consequence of the actual prime value at Z=2 is that each rooted-tree specialization, after removing all factors Z-1, is irreducible over Q. These results do not give an upper bound on a, e, X, or the charged ancestor set; they do not assert that positive real roots greater than 1 are absent.

## 1. The correct branch and the inherited comparison

In an actual exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\]

with distinct ordinary primes outside {2,5}, odd e places the ordinary prime3 in the five-source. Unique supply therefore excludes3 from D2. This is the **odd-e** branch. If a is odd, then 3 divides the binary source instead; odd-a must not be substituted for odd-e in this claim. The literal H2 includes both e parities, so the application below does not cover its even-e branch by this argument.

Every completely pure subtree has rows p+1=2^h product(children), h>=1. Its leaf is p=2^h-1. Since3 is excluded, h cannot equal2; h=1 gives1 and is not prime. Thus every pure leaf in the odd-e binary forest has h>=3. In fact its exponent is an odd prime, but the proof uses only h>=3. Pure internal row exponents are also odd on this branch; that stronger restriction is not needed.

The complete original `Reports/root-disk-residual-20261205/PROOF.md` was read. Its general recursive estimate gives radius2 in the unscaled binary case by maintaining modulus at least1. The new estimate below keeps a larger positive invariant determined by the minimum pure-leaf exponent. The highest-U coefficient factorization is from Section5 of the preceding manuscript; the following elementary bound is not a further assumption of that factorization. Targeted searches did not locate the same rho_m bound, but no exhaustive priority claim is made.

## 2. Uniform root disk for every pure recursive tree

Let T be any nonempty finite rooted tree. Put a positive integer h_v at every vertex and assume h_v>=m at every leaf, where m>=1 is a fixed integer. Define

\[
Q_v(Z)=Z^{h_v}\prod_{u\in C(v)}Q_u(Z)-1.
\]

No primality is needed for this polynomial lemma. Let rho_m be the unique real number greater than1 satisfying

\[
\boxed{\rho_m^{m-1}(\rho_m-1)=1,}
\qquad\text{equivalently }\rho_m^m-\rho_m^{m-1}-1=0.
\tag{1}
\]

It exists and is unique because r^(m-1)(r-1) increases strictly from0 to infinity on r>1. One has rho_1=2 and 1<rho_m<2 for m>=2.

**Theorem.** Every complex root alpha of every Q_v satisfies

\[
\boxed{|\alpha|<\rho_m.}\tag{2}
\]

More precisely, for rho_m<=r<=2 and every complex z with |z|=r,

\[
\boxed{|Q_v(z)|\ge\frac1{r-1}>0.}\tag{3}
\]

**Proof.** Set K=1/(r-1). On this interval K>=1. From r>=rho_m,

\[
r^{m-1}(r-1)\ge1,
\qquad r^m-1\ge\frac1{r-1}=K.
\]

For a leaf, h_v>=m and the reverse triangle inequality give |z^(h_v)-1|>=r^(h_v)-1>=K. Suppose v has d>=1 children and their moduli are at least K. Then

\[
|Q_v(z)|
\ge r^{h_v}\prod_u|Q_u(z)|-1
\ge rK^d-1
\ge rK-1
=K.
\]

This proves (3) by induction, including the boundary r=rho_m. For r>=2, the simpler induction |Q_v(z)|>=1 applies: the leaf has modulus at least r-1>=1, and every internal row has r^(h_v)>=2, so its value has modulus at least2*1-1=1. Consequently there are no zeros with modulus at least rho_m, proving the strict inequality (2). For m=1, the first interval consists only of r=2, and the same proof covers it. □

This bound also applies to a product of any finite number of these tree polynomials. Root multiplicities, repeated formal tree shapes, and arbitrary branching do not affect the estimate.

## 3. Application to the highest-five-degree coefficient

For the actual binary forest define, with integer h_v>=1 and w_v>=0,

\[
P_v(Z,U)=U^{w_v}Z^{h_v}\prod_{u\in C(v)}P_u(Z,U)-1,
\qquad P_{D_2}=\prod_{r\text{ root}}P_r.
\]

Let W=sum_(D2)w_v>0. Let A be the ancestor closure of the charged vertices w_v>0 and let T range over the maximal complete pure components of D2\A, including any whole pure root component. The previous exact identity gives

\[
L(Z):=[U^W]P_{D_2}(Z,U)
=Z^{H(A)}\prod_T Q_T(Z).
\tag{4}
\]

On the odd-e branch every T is3-free, and its pure leaves have h>=3. Applying (2) with m=3 to every factor gives

\[
\boxed{L(\alpha)=0\quad\Longrightarrow\quad
|\alpha|<\rho_3<\frac32.}\tag{5}
\]

The zero roots from Z^(H(A)) satisfy this too. The rational upper bound follows directly by evaluating r^3-r^2-1 at r=3/2, which gives1/8>0. Numerically rho_3 is about1.46557, but that decimal is not used in the proof.

If W=0, the whole binary forest is pure and (2) applies directly to P_(D2)(Z), without defining a nonempty charged ancestor set. If the binary forest is empty, its polynomial is1 and there are no roots, so the statement is vacuous. Thus the actual inequality does not rely on silently assuming W>0.

More generally, whenever all pure off-ancestor components have leaf exponents at least m, (4) places their roots inside rho_m. The generic pure ordinary case has m>=2 and gives rho_2=(1+sqrt5)/2; the odd-e,3-free case improves this to rho_3. For large m the root radius approaches1, but no uniform large m for H2 is claimed.

## 4. The same disk for the entire specialization, including charged vertices

The restriction to the leading U coefficient is unnecessary for the root bound on the odd-e branch. Write

\[
F_v(Z)=P_v(Z,5)=5^{w_v}Z^{h_v}\prod_{u\in C(v)}F_u(Z)-1.
\]

Every pure leaf has h_v>=3, while a charged leaf has w_v>=1 and h_v>=1. Let rho_3<=r<=2 and K=1/(r-1). A pure leaf satisfies the preceding m=3 estimate. A charged leaf satisfies

\[
|F_v(z)|\ge 5^{w_v}r^{h_v}-1\ge 5r-1\ge K,
\]

because 5r-1>=1/(r-1) is equivalent, for r>1, to r>=6/5. We have rho_3>6/5 since (6/5)^2(6/5-1)=36/125<1. At an internal vertex with d>=1 children,

\[
|F_v(z)|\ge 5^{w_v}r^{h_v}K^d-1\ge rK-1=K.
\]

For r>=2 the modulus-at-least-1 induction remains valid. Thus every F_v, and any product of these tree polynomials, has all its complex roots strictly inside the same disk:

\[
\boxed{F_v(\alpha)=0\quad\Longrightarrow\quad
|\alpha|<\rho_3<3/2.}\tag{6}
\]

This theorem includes arbitrary five-charge at internal vertices and leaves; it is not a theorem only for pure trees or bounded W. It also covers W=0 and, vacuously, an empty forest. The general m pure-tree lemma and this m=3 charged-tree specialization have been stated separately: for arbitrarily large m the charged-leaf threshold 6/5 must not be silently dropped.

## 5. Prime-value irreducibility after removing all Z-1 factors

We use the following elementary implication of the disk, not an external irreducibility theorem. If G is a nonconstant integer polynomial, all its complex roots alpha satisfy Re(alpha)<3/2, and G(1) is nonzero, then

\[
|2-\alpha|^2-|1-\alpha|^2=3-2\operatorname{Re}\alpha>0
\]

for every root. Expressing both evaluations as the absolute leading coefficient times the product of these distances gives

\[
\boxed{|G(2)|>|G(1)|\ge1.}\tag{7}
\]

No monicity is required: the same leading coefficient occurs on both sides.

Now let v be any actual vertex in the odd-e binary forest. Its specialization F_v has integer coefficients and constant term -1, so it is primitive, and the actual recursive prime labels give F_v(2)=p_v, an ordinary prime. Let k_v>=0 be the exact multiplicity of Z-1 in F_v and put

\[
G_v(Z)=\frac{F_v(Z)}{(Z-1)^{k_v}}\in\mathbb Z[Z].
\]

The quotient is integral because the divisor is monic. It has constant term +1 or -1, is primitive, has G_v(1) nonzero, and satisfies G_v(2)=p_v. In particular it is nonconstant. Its roots retain (6).

**Corollary.** G_v is irreducible over Q. Consequently the complete rational factorization of F_v consists of (Z-1)^(k_v) and one primitive irreducible factor occurring with multiplicity one.

**Proof.** A nontrivial factorization over Q gives, by Gauss's lemma and primitivity, F=AB with nonconstant A,B in Z[Z] for F=G_v. Since G_v(1) is nonzero, neither A(1) nor B(1) is zero. Each factor has roots among those of G_v, so (7) gives |A(2)|>1 and |B(2)|>1. Their absolute values are integers at least 2, contradicting the prime identity |A(2)B(2)|=p_v. This proves the claim, including the exclusion of repeated nonconstant factors of G_v. □

If the vertex v itself is charged, w_v>0, then F_v(1)=5^(w_v) product_(children u) F_u(1)-1 is congruent to -1 modulo 5 and cannot vanish. Thus k_v=0 and F_v itself is irreducible over Q. The condition here is positive charge at the root v of this tree, not merely positive total charge somewhere in its descendants.

The actual prime evaluation is indispensable here. This is a conclusion for the tree polynomial of each true prime vertex; the product over several roots ordinarily has several irreducible factors. A single pure tree is included as a special case.

Moreover, the irreducible polynomials G_v associated with distinct actual vertices are pairwise relatively prime over Q. Their leading coefficients are positive. If two shared an irreducible factor, their irreducibility and primitive positive-leading normalization would force equality; evaluating at 2 would then give p_v=p_u, contradicting distinctness of the actual prime labels. In particular, with K=sum_(roots r) k_r, the source forest specialization

\[
\frac{P_{D_2}(Z,5)}{(Z-1)^K}=\prod_{r\text{ root}}G_r(Z)
\]

is squarefree over Q. This is a polynomial factorization statement for the actual tree encoding, not an asserted polynomial identity between the forest and Z^a+1.

Prior local reports already use root bounds plus prime values at a sufficiently large moving evaluation scale to obtain irreducibility; see `root-disk-residual-20261205/PROOF.md`, Section 2, and the passages in `simultaneous-compression-20261204/PROOF.md`, Section 3. The present conclusion works at the fixed actual evaluation point 2, using the 3-free disk and the comparison with the integer evaluation at 1, and explicitly retains all factors Z-1. No literature-wide priority claim is made.

## 6. What the inequalities and irreducibility do and do not establish

The bounds use the actual odd-e source allocation of 3; for the leading coefficient they also use its complete pure-subtree factors. They remain true with arbitrarily many internal pure components, including components with positive real roots greater than 1. Those roots now lie in the narrower interval (1,rho_3), rather than being incorrectly excluded. The e>=41 lower bound is not used: the statements hold on every actual odd-e branch, but this argument gives no corresponding rho_3 conclusion for the even-e branch of H2.

The known exact-E example (a,e)=(18,4), used in the preceding manuscript, is an even-e example. Its pure component containing3 need only obey the generic rho_2 bound, so it does not contradict the odd-e improvement. This distinction is about the source allocation of3, not about any numerical exclusion of small exponents.

However, a polynomial can have arbitrarily large degree while all of its roots lie inside this fixed disk. The estimates and factorization statement do not bound H(A), the number of pure components, the multiplicity at 0 or 1, the degree of the remaining irreducible factor, or the minimal number of terms in a source expansion. The old resultant method at a moving scale retains degree, residual charges, and leading-coefficient costs; replacing a radius constant does not remove those costs. No step here turns (5), (6), or (7) into a uniform upper bound on a.

Accordingly this is an unconditional structural inequality on a real branch of the original target, not a proof of H2 or a new assumed-complexity finiteness theorem. No finite exclusion search, new Lean acceptance, or numerical-root computation is used as proof. The earlier completed manuscript has not been altered.
