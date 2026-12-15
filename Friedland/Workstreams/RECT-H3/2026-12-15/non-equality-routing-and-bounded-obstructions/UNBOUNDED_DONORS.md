# Arbitrarily many negative donors, without a minimum-rank cap on the number of donors

Retain the notation of the single- and multiple-negative proofs. This is an alternative incidence argument. Its hypotheses do not require $r\ge m(a+b-m)$ or $m\le a-1$.

**Theorem.** Take a positive target $S$ of size $s\ge1$ and $m\ge2$ disjoint negative donors of the same size $t$, with $\kappa_s>0>\kappa_t$, $\delta=-\kappa_t$, $2t<a$. Suppose $s+mt\le b$ and
\[
 N=r-s-mt\ge4a-6,\qquad
 f(s)-s-2t+(m-2)t(t-2)\ \ge\
 \max_{2\le h\le m}h(a-\delta). \tag{5}
\]
Then the exact simultaneous transfer rank is $\min(\kappa_s,m(tL-E))$, using the same genuine perturbation as in the single-negative theorem. A simple sufficient regime in place of (5) is
\[
 2t<a\le t(t-2),\qquad b\ge a+2t+3,\qquad s+mt\le b .
\]
Indeed $t\ge5$, $a\ge11$, $b\ge24$ there, and $N>ab/3-b\ge4a-6$ by the bound on $r$ in the single-negative proof. Also $f(s)-s\ge L-1$ and the left side in (5) is at least $ma$. This permits arbitrarily large $m$ even for fixed $a,t$.

**Proof.** The rectangle independence needed in the preceding arguments follows from $s+mt\le b$ and $s<t<a/2$. Put $C=mt(t-1)$. If $\delta>N$, use the single-negative theorem plus the other crosses as in (3) of the multi-negative proof. Otherwise suppose the surviving space has positive generic dimension. Work at a general point of its projectivized bundle over the constant-rank open of the actual pair space. This space is irreducible and invariant under permutations of the $N$ unassigned exterior labels, since all those labels impose identical types of conditions. Thus the ranks of evaluations of any fixed sublist of $F,G_1,\ldots,G_m$ at $x_\ell$ are constant over those exterior labels. Here $F\ne0$ is the surviving covector, and $G_i$ are its unique lifts exactly as in the single-negative proof. Every $F$ has rank at least two there, and no $G_i$ is its scalar multiple.

For the $N$ generic exterior first factors $x_\ell$, no nonzero quadratic form of rank at most four vanishes on all of them. Indeed symmetric matrices of rank at most four have affine dimension $4a-6$ (choose the support and the internal symmetric form). Projectivize and charge one scalar condition at each independent point. In particular a quadratic of the form $L_1M_2-L_2M_1$ for linear forms vanishing on all the exterior points is identically zero.

If $F^t x_\ell,G_1^t x_\ell,\ldots,G_m^t x_\ell$ are independent at all exterior labels, each corresponding $y_\ell$ costs $m+1$ conditions **after every $x_\ell$ is fixed**. The original independent-lift parameter bound (4) therefore applies without a minimum-rank condition. It suffices to exclude the other case. Since $F^t x_\ell\ne0$ generically by symmetry and spanning of the exterior $x_\ell$, choose a minimal dependent subset of the $G_i^t x_\ell$ modulo the line of $F^t x_\ell$, the same subset for every exterior label. Relabel it $G_1,\ldots,G_h$. At each such label the rank including $F$ is $h$ and the unique projective relation
\[
 \alpha_{0,\ell}F^t x_\ell+\sum_{i=1}^{h}\alpha_{i,\ell}G_i^t x_\ell=0 \tag{6}
\]
has $\alpha_{i,\ell}\ne0$ for each $i\ge1$. If $h=1$, all two by two minors of the two evaluation vectors vanish at the exterior points, hence identically by the quadratic observation. Two linear maps whose values are everywhere proportional are proportional when one has rank at least two: first use two inputs with independent images under that map and their sum, then compare every other input with either of them. This contradicts nonproportionality. Hence $h\ge2$.

Consider the two homogeneous row spaces $U_i=\langle x_j:j\in T_i\rangle^\perp\subset A^*$ for $i=1,2$, each of dimension $g=a-t$. Evaluate their linear forms at the $N$ exterior first factors, multiplying every coordinate by $\alpha_{i,\ell}$. The two image spaces intersect in dimension at most $a-2t$. Indeed if there are two independent common words, write their preimages as $L_1,L_2\in U_1$ and $M_1,M_2\in U_2$. Evaluation is injective by general position and the nonzero weights. The quadratic $L_1M_2-L_2M_1$ therefore vanishes at every exterior point and is identically zero. Since $L_1,L_2$ are independent linear forms, $M_1,M_2$ are common scalar multiples of $L_1,L_2$. The same argument with any independent pair shows every common word has its first preimage in $U_1\cap U_2$, of dimension $a-2t$. If there is only one common word up to scale the bound also holds since $2t<a$.

Consequently the sum of the two weighted image spaces has dimension at least $a$. Choose $a$ exterior positions at which the sum surjects to $\mathbb C^a$ by an ordinary maximal minor. This is a finite choice. On these positions each individual weighted space still has dimension $g$, since any $a$ exterior first factors are independent. Their intersection after restriction now has dimension exactly $a-2t$.

We count parameters after all first factors and the named groups' second factors have been fixed. The freedom of $F$ is $N+\kappa_s-C$ before the exterior second-factor tests. Discard all nonselected lifts (retain the rectangle and radial constraints on $F$), and count $G_3,\ldots,G_h$ for at most $(h-2)(N-\delta)$ parameters. Charge at most $ha$ parameters for the projective coefficients in (6) on the $a$ selected positions only. For fixed coefficients and the previously counted matrices, the remaining pair $(G_1,G_2)$ has affine freedom at most $(a-2t)(b-2t)$. To see this, ignore even the other radial conditions on these two lifts. Their homogeneous differences lie in $U_i\otimes V_i$ where $V_i=\langle y_j:j\in T_i\rangle^\perp\subset B^*$. Under the $a$ selected equations (6), each map is injective onto the corresponding weighted image space tensored with $V_i$. The kernel of their sum therefore has dimension the dimension of the intersection of these two tensor products, namely $(a-2t)(b-2t)$ by the weighted intersection and general position on the second axis. We used here $(P_1\otimes Q_1)\cap(P_2\otimes Q_2)=(P_1\cap P_2)\otimes(Q_1\cap Q_2)$, obtained by choosing adapted bases.

All $N$ exterior second factors still cost $h$ independent conditions each. The generic incidence after projectivizing thus has relative dimension at most
\[
 N+\kappa_s-C+(h-2)(N-\delta)+ha+(a-2t)(b-2t)-1-hN\le-1 .
\]
For the last inequality substitute
$N-\kappa_s+C=(a-2t)(b-2t)-2t+f(s)-s+(m-2)t(t-2)+2\delta$
and (5). This excludes the dependent case, proving the stated formula.

### Example with unbounded donor count and a full global assembly

Take $b$ a multiple of five, $b\ge2000$, and $(a,b,c)=(12,b,7b/5)$. Then $r=7b-29$, $L=b+10$, $E=5b+29$: the upper ceiling inequality gives $r(L+c)-abc=2b/5-290\ge0$ and this difference is less than $L+c$. Hence $t=5$, $\delta=1$ and each negative donor contributes $21$. Use seven positive groups of size one and one of size four; use $c-8$ groups of size five. The label count is $7+4+5(c-8)=5c-29=r$. Each size-one receiver needs $\lceil(4b+19)/21\rceil$ donors, and the size-four receiver needs $\lceil(b+1)/21\rceil$, since $f(4)=4b+28$. Their total is at most $(29b+134)/21+8\le 7b/5-8$ for $b\ge2000$. Also $5\lceil(4b+19)/21\rceil+1\le b$ and $5\lceil(b+1)/21\rceil+4\le b$. Thus disjoint donor lists exist, and each satisfies the displayed simple regime. Use the simultaneous open-intersection and genuine perturbation argument of the single-negative proof, ignoring any unused transfers. The original differential is onto; the usual integer-grid argument applies. This exhibits actual unbounded demand on the transfer construction, not a claim that this family was inaccessible by every other H3 method.
