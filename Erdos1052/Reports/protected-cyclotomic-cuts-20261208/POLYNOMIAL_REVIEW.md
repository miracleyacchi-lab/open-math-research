# Independent audit and protected cyclotomic truncations

2026-12-08 JST. Author: independent polynomial-cut audit agent. This is a paper derivation and finite arithmetic controls, not a Lean proof, an official checker acceptance, or an absolute H2 bound.

## Sources and scope

Reviewed current `polynomial-cut-20261208/PROOF.md`, immutable blob `cae8b3eb459eaa396fd2ee104d0f32564ba11a88`, at repository main `b595734ad19fa1f9a2a4811d6fc5111cd3d101fe`. Also read the supplied arbitrary-packet-freezing and hierarchical-source-defects papers and searched the complete current ledger (blob `e23bc7fdf7b81710d8efd5cbc029f39e41895d2b`) for polynomial cuts, primitive cuts, protected factors, and coefficient/truncation overlap. Earlier protected-core-ancestral-cut uses a different approximate polynomial comparison and residual degree cost; no claim of an archive-wide reproof or worldwide novelty is made.

Classical coefficient source: P. Moree, *Numerical Semigroups, Cyclotomic Polynomials, and Bernoulli Numbers*, American Mathematical Monthly 121 (2014), 890-902, DOI 10.4169/amer.math.monthly.121.10.890, Theorem 11 and Corollary 2. Primary PDF: https://pure.mpg.de/pubman/item/item_3120557_3/component/file_3120558/Moree_Numerical%20semigroups_oa_2014.pdf . The current use of this classical alternation in protected actual source cuts is distinguished from the coefficient fact itself.

External analytic input: J.-H. Evertse, *The p-adic Subspace Theorem* (May 2011), Theorem 1.1, printed page 1, https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf . The full PDF text was retrieved in this audit. The normalized product used below is the standard fixed-form p-adic Subspace Theorem for primitive integer vectors. The theorem is ineffective. All coefficient and cyclotomic identities below are proved directly.

## 1. Audit of the existing deficient-cut theorem

Fix beta,gamma equal to 2,5 in either order, x=beta^g with g tending to infinity, and a fixed monic Q in Z[X] of degree d>=1. Suppose Q(x)=gamma^c R is a genuine selected source factor in an actual solution of (E), with complete ordinary-prime forest D and F(D)<2. Write S(A)=beta^{H(A)} gamma^{W(A)} and F(A)=product_{p in A}(p+1)/p.

For a downward-closed A subset D, U=D\A nonempty, let T be the product of the top vertices of A. Then

    S(A)=T F(A),
    L=gamma^c S(U) T=Q(x) F(U)>Q(x).

The prime-to-10 part of L is exactly T: all ordinary labels are distinct primes outside 2,5. Since the product of all row multipliers is S(D)<2Q(x), and each row multiplier is at least 2, |D|=O(g). Also L<2Q(x)=O(x^d).

If min_{p in U}(p+1)>=x^t, then

    0 < (L-Q(x))/L = 1-1/F(U)
      <= sum_{p in U} 1/(p+1) = O(g)x^{-t}.

For the primitive vector z=(L,1,x,...,x^d), choose the forms (L-Q,1,x,...,x^d) at infinity and coordinate forms at beta and gamma. Each form system is linearly independent. The unnormalized local-form product is exactly

    (L-Q(x)) x^{d(d+1)/2}
      * |L|_beta |L|_gamma x^{-d(d+1)/2}
    = ((L-Q(x))/L) T.

Thus T<=x^{t-epsilon} gives O(g)x^{-epsilon}, which is <=H(z)^{-delta} for some fixed delta>0 and sufficiently large g. The fixed-form theorem puts all such z into finitely many proper rational subspaces. A subspace recurring infinitely often must have a relation with nonzero L coefficient: otherwise a fixed nonzero polynomial in x would vanish at infinitely many x. Therefore L=P(x) on each infinite branch, for one of finitely many fixed rational polynomials P. Since L/Q(x)->1, P is monic of degree d.

Let j be the least index of a nonzero coefficient of P. The beta-adic valuation is jg+O(1), because eventually its lowest monomial has uniquely least beta-adic valuation. The gamma-adic valuation is o(g). To justify the latter, clear fixed denominators of P, apply the same theorem to (1,x,...,x^d), use coordinate forms at infinity and beta, and at gamma replace a coordinate whose coefficient in P is nonzero by P. The local product, up to a fixed factor, is |P(x)|_gamma. A positive linear gamma-adic valuation would force a fixed nonzero polynomial relation on infinitely many x, impossible.

Consequently log_x T -> d-j <=t-epsilon. The bound L-Q=O(g)x^{d-t} makes the coefficients of P and Q agree at every degree >d-t, hence at every degree >=j. P is therefore the exact leading truncation of Q below j. The largest omitted nonzero coefficient of Q is negative, because P(x)>Q(x).

One clarification to the concise original argument: j>=1 uses t<=d on every infinite sequence of nonempty high complements. Every label in D is at most Q(x), since it is a source root or a strictly smaller descendant. Thus min_U(p+1)>=x^t is impossible for fixed t>d and all sufficiently large g. This is automatic in the actual forest setting; it should be stated in a full proof.

**Audit conclusion:** no substantive defect found in the deficient-cut theorem or its ST normalization. Its constants and exceptional threshold may depend on Q,t,epsilon. It is a uniform ineffective assertion over actual cuts for each fixed Q,t,epsilon, not a statement uniform in changing polynomial degree.

For a general Q, if P_j=sum_{i>=j} c_i X^i and i_*<j is the largest omitted nonzero coefficient index, a deficient-cut exception necessarily has c_{i_*}<0 and

    d-j < t <= d-i_*.

The upper inequality follows from P_j-Q asymptotic to -c_{i_*}x^{i_*}; the lower follows from the deficient frontier assumption. This records the exact scope of possible exceptional scale intervals.

## 2. General protected companion-factor criterion

Suppose additionally that K is a fixed odd positive integer, Q divides X^K+1 in Z[X], and the actual host exponent is Kg (or an odd multiple of Kg). Put C=(X^K+1)/Q. The ordinary-prime forests supplied by Q(x) and C(x) are disjoint, including all descendants. This follows from the valuation-one ordinary supply in exact (E), not merely from polynomial coprimality.

Consider a candidate leading truncation P. If

    gcd(P,C) has positive degree,

then P(x)=L cannot occur for all sufficiently large g.

Proof. Choose a nonconstant monic G in Z[X] dividing both P and C; Gauss's lemma gives such an integral divisor. Because G divides X^K+1, its constant term is +/-1, and v_beta(G(beta^g))=0. By the fixed-polynomial gamma-adic valuation lemma in Section 1, v_gamma(G(beta^g))=o(g). Its absolute size is beta^{g deg G+o(g)}. Therefore its prime-to-10 part tends to infinity, and in particular has an ordinary prime divisor for all sufficiently large g. That prime divides C(x), so is a root supplied by the companion source, while it also divides L and thus T, a vertex belonging to the Q-forest. Disjointness is contradicted.

The criterion applies to either orientation. It requires a genuine companion source factor: a random cyclotomic factor not dividing the actual same source is not protected. Its conclusion is eventual exclusion, with an ineffective threshold in this general formulation.

For beta=5, another exact exclusion is available: every ordinary row has positive 2-adic valuation. Since U is nonempty, L is even. Therefore a candidate P with P(1) odd is impossible, because x=5^g is odd.

It follows that for a fixed Q, if every candidate leading truncation either has odd P(1) or shares a nonconstant factor with the actual companion C, then the five-source forest has no deficient cuts at any fixed scale. This is a finite algebraic criterion for each fixed polynomial; it is not an assertion that every polynomial passes it.

## 2A. General alternating-coefficient source criterion

Let K be fixed and odd, and let A in Z[Y] be a nonconstant monic divisor of Y^K-1. Suppose its nonzero coefficients, ordered from the constant coefficient to the leading coefficient, alternate +1,-1,...,+1. Then A(1)=1, so Y-1 is not a factor. Every root of A is a K-th root of unity other than 1; none is -1 because K is odd. Complex conjugation pairs the roots, so deg A is even. Hence Q(X)=A(-X) is monic and divides X^K+1. Also Q(-1)=A(1)=1, so the companion (X^K+1)/Q contains X+1.

For any leading truncation P_j of Q, the value P_j(-1) is an upper partial sum of the nonzero alternating coefficients of A and is therefore either 0 or 1. If it is 1, P_j(1) is odd and P_j(5^g) is odd. If it is 0, X+1 divides P_j. The parity and protected-companion arguments of Section 2 exclude both cases for a genuine five-source cut with nonempty high complement.

Therefore every such Q has the five-source all-scale law of Section 4, with degree d=deg A. This is a sufficient coefficient-and-divisibility criterion, not a claim that every cyclotomic or numerical-semigroup polynomial satisfies it. In particular, a cyclotomic numerical-semigroup polynomial with repeated factors is not automatically a divisor of a fixed squarefree Y^K-1. Alternation is an assumed classical property here; the conclusion uses exact ordinary-source disjointness.

## 3. An all-size coprime semigroup coefficient lemma

Let u,v>1 be any fixed coprime odd integers. Put

    A(Y)=((1-Y^{uv})(1-Y))/((1-Y^u)(1-Y^v))=sum_{n=0}^d a_n Y^n,
    d=(u-1)(v-1),
    Q(X)=A(-X)=((X^{uv}+1)(X+1))/((X^u+1)(X^v+1)).

This A is a monic integer polynomial: the gcd of Y^u-1 and Y^v-1 is Y-1, and their least common multiple divides Y^{uv}-1. The classical numerical-semigroup coefficient alternation is prior, for example Moree 2014, Theorem 11 and Corollary 2; an elementary proof is repeated here to make the application self-contained.

For n>=0 let r(n) be the number of pairs (i,j) of nonnegative integers with iu+jv=n, and set r(-1)=0. For n<uv, r(n) belongs to {0,1}: if two representations differ, their i-coordinates differ by a nonzero multiple of v and their j-coordinates by the opposite multiple of u, forcing one representation to have value at least uv.

The elementary identity

    A(Y)=((1-Y^{uv})(1-Y))/((1-Y^u)(1-Y^v))

therefore gives, for 0<=n<=d<uv,

    a_n=r(n)-r(n-1).

Also A(1)=1 by cancellation and the limit at Y=1. Hence for every 1<=j<=d,

    sum_{n=j}^d a_n = 1-r(j-1) in {0,1}.

Writing c_n=(-1)^n a_n and P_j(X)=sum_{n=j}^d c_n X^n, we obtain the exact identity

    P_j(-1) in {0,1}.

If P_j(1) is even, then P_j(-1) is even and must be zero. Therefore X+1 divides P_j. If P_j(1) is odd, its value at 5^g is odd. These two alternatives cover every leading truncation, not only those whose omitted coefficient has the necessary negative sign.

This is a proof for arbitrary fixed coprime odd u,v, not an extrapolation from a finite coefficient search. The coefficient alternation itself is classical; the new application below combines it with actual source-forest disjointness.

## 4. Five-source mixed coprime packets and primitive corollaries

Let x=5^g and Q=Q_{u,v} from Section 3, with u,v>1 fixed coprime odd integers. This Q divides X^{uv}+1; its companion is (X^u+1)(X^v+1)/(X+1), which contains X+1. Assume Q(x) is a genuine source factor (automatic if the host exponent divided by g is an odd multiple of uv).

Every candidate P_j is excluded. If P_j(1) is odd, parity contradicts nonempty U. Otherwise X+1 divides P_j. The ordinary part (5^g+1)/2 is greater than 1 for every g>=1, since v2(5^g+1)=1. A prime from that part is supplied by the separate x+1 factor and cannot belong to the Q-forest frontier. This second exclusion is elementary and exact in g; only the preceding reduction to finitely many leading truncations uses the ineffective theorem.

Consequently, for every fixed t>0 and epsilon>0, all sufficiently large g and every actual downward cut with U nonempty and min_U(p+1)>=x^t satisfy

    T > x^{t-epsilon}.

For the label cutoff A_t={p in D:p<=x^t}, this implies

    liminf log_x S(A_t) >= min(t,(u-1)(v-1)),
    limsup log_x S(D\A_t) <= max((u-1)(v-1)-t,0).

When the high complement is empty, S(A_t)=S(D) and its logarithmic scale is d+o(1). When it is nonempty, the preceding cut theorem applies because p>x^t implies p+1>x^t. These two cases establish the stated liminf/limsup without assigning a value to a minimum over an empty set.

When u=p and v=q are distinct odd primes, Q_{u,v}=Phi_{2pq}, giving the primitive two-prime case. The same primitive-factor law holds for radical 1 and a single odd prime. Radical 1 uses Q=X+1, whose proper leading truncation omits a positive coefficient and therefore cannot exceed Q. For Q=Phi_{2p}=X^{p-1}-X^{p-2}+...-X+1, an admissible truncation must start at an even degree, because its last omitted coefficient is negative. It then contains an odd number of alternating terms and evaluates to an odd integer at odd x. Thus parity excludes it.

For every fixed odd d, let R=rad(d). The identity

    Phi_{2d}(X)=Phi_{2R}(X^{d/R})

follows from the cyclotomic root factorization (or from the Mobius product formula). Thus all fixed d with at most two distinct prime factors satisfy the same law after changing the variable from 5^g to 5^{g d/R}. The degree in 5^g is phi(d).

## 5. Four-packet amplification for any coprime split

Fix any odd K=uv with u,v>1 coprime, and e=Kg. The four monic integer source factors

    X+1,
    (X^u+1)/(X+1),
    (X^v+1)/(X+1),
    Q_{u,v}(X)

have product X^K+1 and degrees 1,u-1,v-1,(u-1)(v-1). Their actual ordinary forests are disjoint. The first three satisfy the preceding polynomial-cut paper's full-source and arbitrary fixed odd-quotient five-source laws; Section 4 covers the fourth. Therefore, at cutoff 5^{te},

    liminf log S(D5_low)/(e log5) >=
      min(t,1/K)+min(t,(u-1)/K)+min(t,(v-1)/K)
      +min(t,(u-1)(v-1)/K).

The complementary high charge has limsup at most one minus this quantity. This result does not restrict the number of distinct prime factors of K. It holds for each fixed coprime split; no uniform threshold for varying K is asserted. It refines both two-step quotient-chain partitions, because each of their larger final packets is split into two nonnegative degree weights. The gain is strict whenever the cutoff separates a genuine pair of those weights.

## 6. Refined complete five-source primitive-packet law

Fix an odd K with omega(K)<=2, and consider any sequence of actual (E) solutions with e=Kg and g tending to infinity. The decomposition

    5^e+1 = product_{d|K} Phi_{2d}(5^g)

partitions the complete five-source ordinary forest into disjoint complete packet forests D_d. There is no bound on their sizes, branching, depth, transfers, or the opposite exponent a.

At the common label cutoff 5^{te}, t>0 fixed, put

    G_K(t)=sum_{d|K} min(t,phi(d)/K).

For d with R=rad(d), the local variable is x_d=5^{g d/R}; the cutoff exponent in that variable is tKR/d. The local law therefore gives

    liminf [log S(D_d intersect {p<=5^{te}})/(e log 5)]
      >= min(t,phi(d)/K).

There are finitely many packets for fixed K, so summation is valid. Since sum_{d|K}phi(d)=K and the full five-source combined charge has logarithmic size e log5+O(1),

    liminf [log S(D5_low)/(e log5)] >= G_K(t),
    limsup [log S(D5_high)/(e log5)] <= 1-G_K(t).

These are bounds on combined charge H log5+W log2. They do not become bounds on H alone unless an additional control on W is established. The direct factor 2 in the full source changes the normalized logarithm by o(1).

The primitive partition refines every chain of quotient packets with the same K. For nonnegative weights, min(t,u)+min(t,v)>=min(t,u+v), so this lower bound is at least the previous chain bound, and can be strictly stronger. For K=11*17=187 and t=16/187, the primitive weights are 1,10,16,160 divided by 187, giving G_K(t)=43/187. The stronger of the two previous two-step quotient-chain partitions gives 33/187. This is a comparison of exact bound coefficients, not an assertion that any H2 solution with this exponent pattern exists.

All thresholds depend on the fixed K,t,epsilon. The proof does not allow K to vary with g inside the Subspace Theorem. It does not force any fixed divisor pattern, settle the bounded-e branch, control the remaining total charge, or prove an absolute bound on a.

## 7. Boundary of the parity-plus-companion argument

The extension to all odd squarefree R does not follow from this coefficient lemma. For R=105, Phi_{210} has an admissible leading truncation at degree 43:

    P_43(X)=X^43 (X^2+1)(X^3-X^2+1).

Its largest omitted nonzero coefficient is negative, P_43(1)=2 is even, and it is coprime to (X^105+1)/Phi_{210}(X). Thus neither elementary filter excludes this truncation. This is an obstruction to the present proof extension, not an actual forest or a counterexample to a scale law or H2. A separate arithmetic argument would be needed for such candidates.

## 8. Verification status

`independent_cyclotomic.py` uses Python's standard library only, constructs cyclotomic polynomials by recursive exact monic division, and checks coefficient representation identities, all nonzero leading truncations, parity/protected divisibility, prime-power composition, degree sums, refinement comparisons, and the R=105 boundary. It does not import the root's checker or SymPy. Finite controls supplement the proofs above; they are not a proof of the analytic theorem or evidence of H2 solutions.

