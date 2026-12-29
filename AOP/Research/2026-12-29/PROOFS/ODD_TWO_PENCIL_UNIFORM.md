# Uniform odd-rank shared-quotient coupling for two pencils

Status: mathematical proof over C, independently audited below for dependence reduction, multidegree gcd, configuration-dependent polynomials, and rounded invariant bounds. No Lean verification and no claim of bibliographic novelty. This is not the unrestricted all-k conjecture.

## Theorem A (a flexible two-pencil lifting criterion)

Let Y be a Segre product of m≥4 nontrivial factors of vector dimensions d_i≥2. Work in its affine ambient tensor space V over C. Put M=∏d_i, L=Σ(d_i−1), D=L+2. For a nonempty subset I of its factors denote the corresponding Segre product by Y_I, the ambient vector dimension by M_I, the affine tangent dimension by D_I=1+Σ_{i∈I}(d_i−1), and a verified integer filling rank by γ_I (i.e. γ_I general affine tangent spaces span its entire ambient space). Let X=P¹×Y in vector dimensions (2,d_1,…,d_m).

Assume:
1. M=tD+2 for an integer t≥1.
2. Y has independent tangent spaces at rank t, and fills at rank 2t.
3. For every nonempty proper subset I and complementary subset J, at least one of the inequalities
   `t − (M_I−2) ≥ γ_J` or `t − (M_J−1) ≥ γ_I` holds.

Then all secants of X have the expected dimension. The first two assumptions must be verified at their exact ranks; they cannot be replaced by a weaker generic-rank estimate. The γ_I may come from any proved filling theorem, and are not assumed to be the expected rank.

## 1. The even lower critical rank and the shared codimension-two pencils

Because m≥4, D≥6, and the expected critical rank quotient for X is 2M/D = 2t+4/D. Hence the floor is 2t and the ceil is 2t+1. Choose two lists U=(u_i)_{i=1}^t and V'=(v_i)_{i=1}^t of general nonzero pure points of Y. Define subspaces of V

```
A0 = Σ_i T_(u_i) Y + span(v_1,...,v_t),
B0 = Σ_i T_(v_i) Y + span(u_1,...,u_t).
```

Here T denotes the affine tangent to the pure cone, including the line of the point. Both spaces have dimension t(L+1)+t=tD=M−2: use independence of t tangents, then add t generic pure vectors modulo the tangent sum, possible because the pure cone spans V and each image can be chosen independently up to quotient dimension. The two conditions hold simultaneously by the intersection of nonempty Zariski opens on the same irreducible parameter space for U,V'. Also A0+B0=V since it contains all 2t tangent spaces and the filling condition in assumption 2 is a further nonempty open on that parameter space.

Placing U in the e0 slice of P¹×Y and V' in the e1 slice now gives exactly A0⊗e0 ⊕ B0⊗e1, by distributing last-axis directional fibers into both slices. Thus the lower critical rank 2t gives 2(M−2) independent columns, its expected affine rank.

The upper critical rank will use one more point p⊗(e0+e1). With A=A0+Kp and B=B0+Kp, the exact tangent sum is
`(A⊗e0) ⊕ (B⊗e1) + {z⊗(e0+e1): z∈T_pY}`.
For generic p outside both A0 and B0, A and B have codimension one in V. It suffices to prove that the actual shared-point diagonal projection
`T_pY/Kp → V/A ⊕ V/B`
is surjective (rank two).

Choose bases a0,a1 of A0^⊥ and b0,b1 of B0^⊥. On a dense affine product chart of Y (first homogeneous coordinate one in each factor), these are polynomials of total degree ≤1 in each block of factor coordinates. Write f=a1(p)/a0(p) and g=b1(p)/b0(p). Both rational functions are nonconstant because each pair gives independent linear forms, and the Segre cone spans V. At a general p avoiding their denominators, the projected tangent direction onto the one-dimensional V/A is represented, up to nonzero scalar, by df: the numerator of its derivative is the evaluation of a0(p)a1−a1(p)a0, the nonzero linear form vanishing on A. The analogous statement holds for dg and V/B. Thus it is enough to prove these two rational functions algebraically independent over C. Indeed characteristic zero ensures that algebraically independent rational functions have linearly independent differentials over the function field, so on a dense open of the affine chart the same point p gives rank two. This produces an actual full tangent witness at the upper critical rank.

## 2. Dependence forces a common reduced pencil with disjoint factor degrees

Suppose for contradiction that f and g are algebraically dependent. Because f is nonconstant, there is some chart variable x on which it depends over the field F generated over C by all other chart variables. Its degree in x is at most one (a ratio of multilinear polynomials). Thus f is an invertible linear fractional expression in x over F, with numerator and denominator linearly independent as degree≤1 polynomials. In particular F(x)=F(f) and f is transcendental over F. The other chart variables remain algebraically independent over C(f): the full function field C(all variables) is F(f), a purely transcendental extension with those independent generators together with f. Consequently C(f) is relatively algebraically closed within F(f). Here the elementary fact used is that a purely transcendental extension of a field contains no new elements algebraic over the field: a rational fraction nonconstant in one free variable is transcendental over the field generated by all other free variables, a fortiori over the base field.

Algebraic dependence means g is algebraic over C(f) (both are nonconstant). Therefore g=β(f) with β in C(T). Since g is nonconstant globally, β is nonconstant. Precomposing β with the invertible linear fractional expression f(x) does not change its degree as a rational map in x over F. But g(x) has degree at most one. Thus β has degree exactly one. This also rules out the case in which g were independent of the chosen x: composition with nonconstant β would make it vary there. We have proved that f and g differ by a Möbius transformation over C.

Use the polynomial UFD on the affine chart. Removing the gcd of a0,a1 gives a pair of coprime nonzero polynomials u,v and nonzero polynomial h_A with A0^⊥ corresponding to h_A span_C(u,v). The Möbius relation implies that, after an invertible constant change of basis of the b-polynomials, their reduced pair equals u,v up to a common scalar: an invertible 2×2 constant combination of a coprime pair is still coprime, and reduced numerator and denominator of a rational fraction in a UFD are unique up to units (here nonzero constants). Absorb the scalar to obtain h_B nonzero and B0^⊥ corresponding to h_B span_C(u,v).

For a factor i, let deg_i denote total degree in its coordinate block, with coefficients polynomial in all other blocks. For nonzero polynomials deg_i of a product is the sum of deg_i's (the leading homogeneous components multiply nontrivially in an integral domain). Both a-polynomials and both b-polynomials after the constant basis change have deg_i≤1. Therefore if max(deg_i u,deg_i v)=1 then deg_i h_A=deg_i h_B=0. Let I be exactly these factor indices and J its complement. The polynomials u,v depend only on I, and h_A,h_B only on J. They have the correct degree≤1 in every respective factor group and thus rehomogenize to legitimate multilinear sections on Y_I and Y_J; the same holds even if some group degrees are actually zero (multiply by the first homogeneous coordinate in that group). The reduced pair u,v is linearly independent. I is nonempty; otherwise f would be constant. If J is empty, both h_A and h_B are constants, and A0^⊥=B0^⊥, contradicting A0+B0=V. Hence I and J constitute a nontrivial bipartition.

## 3. Genericity and double-point counting rule out such a factorization

In choosing the general U,V' lists in §1, impose the following additional simultaneous conditions on projections of U for every nonempty proper subset S of factors:
- Any subset of min(t,M_S) points whose size is at most M_S is linearly independent (equivalently impose this for every feasible subset of size M_S and of size M_S−1). Nonempty open conditions because each projected pure cone spans its ambient vector space.
- For every subset of size γ_S≤t of the projected U points, its full tangent span is the entire ambient vector space of Y_S. This is a nonempty open by the given filling theorem, and remains true for any larger subset.

The projections from the U,V' configuration space to each relevant subset of each factor product are surjective on the corresponding affine charts. Each condition therefore pulls back to a nonempty open. There are finitely many factors and finitely many subsets of the fixed finite t-mark set, so these conditions intersect one another and the rank opens in §1. This is a single genuine configuration condition fixed before considering u,v,h_A,h_B; it is not an assumption that a polynomial chosen from the point data is independent of those points.

At U points the members of A0^⊥ vanish with all first derivatives, so h_A u and h_A v vanish doubly there.

Case I. The simultaneous zero set of u,v contains at most M_I−2 of the I-projected U points: any M_I−1 independent such points would have a one-dimensional annihilator in the M_I-dimensional section space, contradicting the two independent sections u,v. If M_I−1 exceeds t, the asserted bound is automatic. At each of the at least t−(M_I−2) remaining U points at least one of u,v is nonzero. From the vanishing and first derivatives of its product with h_A we get that h_A vanishes with all first derivatives in the J-coordinate blocks, at the J-projected point. If the first inequality of assumption 3 holds, the projected tangent span fills by the prearranged genericity. Thus the corresponding nonzero section h_A annihilates the whole ambient tensor space, contradiction.

Case J. The nonzero h_A vanishes at at most M_J−1 of the J-projected U points, by the same linear independence count (automatic if M_J>t). At every remaining U point, h_A is nonzero, so both u and v vanish with their first derivatives in the I-coordinate blocks. If the second inequality of assumption 3 holds, the projected tangent span fills and both corresponding sections must be zero, contradiction.

For each bipartition at least one of these contradictions applies by assumption 3. Therefore a common reduced pencil cannot exist, so f,g are algebraically independent. By §1 the upper critical affine tangent rank is 2M. The lower critical rank was independent. Deleting some points or adding points to the spanning configuration settles all other ranks. This proves Theorem A.

## Theorem B (unconditional uniform family via invariant nondefectivity)

Under the setup of Theorem A, suppose M≡2 mod D and
`M ≥ max(D³,144D²)`.
Then all ranks of P¹×Y are nondefective.

**Verification.** Use Blomenhofer–Casarotti, Theorem 1.1/Corollary 3.5 of https://arxiv.org/pdf/2312.12335 over C. A Segre cone of ambient dimension B and affine tangent dimension E is an invariant irreducible affine cone in the irreducible module of the product of the factor general linear groups. That theorem directly guarantees independence at integer s≤B/E−E and filling at integer s≥B/E+E. In particular choose γ_S=ceil(M_S/D_S+D_S), a verified integer filling rank for every nonempty factor subset S. This is an upper bound only, not necessarily sharp. The same theorem applies even for one factor; alternatively a single pure point already fills its linear ambient cone.

Set t=(M−2)/D≥1. Since D_Y=D−1, the difference M/(D−1)−t equals
`(M+2(D−1))/(D(D−1))`, which is at least D−1 by M≥D³. The gap
`2t−M/(D−1)−(D−1)= M(D−2)/(D(D−1))−4/D−(D−1)`
is strictly positive: D≥6 and M≥D³ give a lower bound `D²−2D−1−4/D>0` by D²/(D−1)≤D+2. Thus assumption 2 holds with integer ranks t and 2t, without any rounding gap.

For any nontrivial bipartition write A for the smaller of M_I,M_J and B for the larger, and D_A,D_B for the corresponding tangent dimensions. Then A B=M, D_A+D_B=D, D_A≤A, D_B≥2. We claim
`(A−1) D_B−D_A ≥ A D_B/6`.
If A≥3, divide by D_B and bound the left-hand side below by A−1−A/2 = A/2−1 ≥ A/6. If A=2, the smaller product is exactly one binary factor; m≥4 implies the other group has at least 3 nontrivial factors, so D_B≥4 and the bound follows from D_B−2≥D_B/2≥2 D_B/6.

It follows that
```
t − B/D_B
= [B((A−1)D_B−D_A)−2 D_B]/(D D_B)
≥ (M/6−2)/D
≥ 2 sqrt(M) − 2/D
> sqrt(M)+D
≥ (A−1) + D_B.
```
The middle bound uses sqrt(M)≥12D, which is equivalent to M≥144D². The strict comparison is immediate since sqrt(M)≥12D, D≥6. Therefore the integer t−(A−1) is strictly larger than B/D_B+D_B and hence ≥ its ceiling. If A=M_I, this proves even the stronger t−(M_I−1)≥γ_J; if A=M_J it proves t−(M_J−1)≥γ_I directly. Either of the required conditions holds. This verifies every assumption of Theorem A with correct integer rounding.

This theorem uses BC for the lower-order input only, not to assert nondefectivity in its own exceptional critical band.

## Concrete infinitely many mixed formats

For every odd prime p≥3 put m0=2p. Let Y have exactly two vector dimensions 4 and 2^m0−7 vector dimensions 2. Append a new binary factor to obtain X. Its D=2^m0+1 and M=2^(2^m0−3). Fermat's little theorem gives 2^{2p}≡4 mod p, and 2^{m0}−4≡0 mod4. Thus 2m0=4p divides 2^{m0}−4. Consequently M=2^{1+2m0*j}≡2 mod(2^{m0}+1) because 2^{m0}≡−1 there. For m0≥6, M≥max(D³,144D²): D<2^{m0+1}, 144<2^8, and 2^{m0}−3≥max(3m0+3,2m0+10) by elementary monotone induction starting m0=6. These mixed, balanced formats satisfy Theorem B. The binary-axis odd upper split in AOP fails its sign condition, since the upper rank s=2t+1 has room −(D−4) while a binary split with odd s requires room absolute value ≥D−2. Other axes could admit different splits. The common-site two-pencil proof is genuinely an odd binary coupling alternative, not a claim that these formats have no possible split on any axis. The earlier room-one family remains untreated.

## Lean-oriented decomposition

(1) Exact tangent block identity and two-dimensional pencil differential criterion; (2) one-variable degree and relative algebraic closure for purely transcendental extensions; (3) UFD gcd factorization by block degree; (4) finite simultaneous projected rank-open conditions, elementary product rule at a nonzero point; (5) BC invariant-irreducible filling theorem as a separately cited analytic dependency, with eventual proof if formalizing it; (6) elementary integer inequalities and floor/ceil. The theorem does not need to form any huge finite Jacobian witness, nor does it restart or alter H3. Greater quotient dimensions q>1 remain open; linear projection ranks individually do not by themselves imply joint rank.

## Independent mathematical audit (2026-12-30 00:01 JST)
Certificate lane audited Theorems A/B, the BC theorem hypotheses and strict integer comparisons, linear-fractional reduction and relative algebraic closure, UFD blockwise gcd, and simultaneous generic projected subset opens, all passed. Clarify §3's linear independence condition: impose independence for every *actually existing* subset of size M_S−1 or M_S and, equivalently for the stronger convenience condition, all feasible smaller subsets via independent generic pure products. If fewer points exist, the M_S−1 / M_S bounds used in the contradiction are automatic. No assertion that an empty list of large subsets forces independence of smaller subsets. This clarification does not change either theorem. Mathematical proof reviewed; no Lean or priority claim.
