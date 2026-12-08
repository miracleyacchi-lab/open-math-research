# Protected polynomial source cuts and two-axis packet bounds

2026-12-08 JST. Status **M/C/O**: paper proofs with exact finite arithmetic controls; the original literal H2 remains open. No new Lean or official-checker acceptance is claimed.

## Sources and scope

Reviewed current `polynomial-cut-20261208/PROOF.md`, immutable blob `cae8b3eb459eaa396fd2ee104d0f32564ba11a88`, at repository main `b595734ad19fa1f9a2a4811d6fc5111cd3d101fe`. Also read the supplied arbitrary-packet-freezing and hierarchical-source-defects papers and searched the complete current ledger (blob `e23bc7fdf7b81710d8efd5cbc029f39e41895d2b`) for polynomial cuts, primitive cuts, protected factors, and coefficient/truncation overlap. Earlier protected-core-ancestral-cut uses a different approximate polynomial comparison and residual degree cost; no claim of an archive-wide reproof or worldwide novelty is made.

Classical coefficient source: P. Moree, *Numerical Semigroups, Cyclotomic Polynomials, and Bernoulli Numbers*, American Mathematical Monthly 121 (2014), 890-902, DOI 10.4169/amer.math.monthly.121.10.890, Theorem 11 and Corollary 2. Primary PDF: https://arxiv.org/pdf/1308.3972 . The current use of this classical alternation in protected actual source cuts is distinguished from the coefficient fact itself.

External analytic input: J.-H. Evertse, *The p-adic Subspace Theorem* (May 2011), Theorem 1.1, printed page 1, https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf . The full PDF text was retrieved in this audit. The normalized product used below is the standard fixed-form p-adic Subspace Theorem for primitive integer vectors. The theorem is ineffective. All coefficient and cyclotomic identities below are proved directly.

## 0. Literal target and exact source forests

The unchanged target is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`; its exact declaration is [TARGET_H2.txt](TARGET_H2.txt), Git blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`. Both parities of e and every original filter are retained. The target is an absolute bound on a, not on an assumed bounded forest class.

Write n=2^a 5^e product_(p in P)p, where P consists of distinct primes outside 2,5. All arguments concern actual solutions of

    (2^a+1)(5^e+1) product_(p in P)(p+1)
      =2^(a+1)5^e product_(p in P)p.                     (E)

Every ordinary prime has valuation exactly one on the right, hence occurs once in exactly one source or row factor on the left. The ordinary children of p divide p+1 and are smaller than p. Thus the graph is a forest; source factors determine disjoint complete descendant forests. This strong disjointness, rather than mere coprimality of source integers, is essential below. For every subset A, F(A)=product_(p in A)(p+1)/p<2, since F(P)=2/[(1+2^-a)(1+5^-e)]<2.

On the five-source forest define h_p=v5(p+1), w_p=v2(p+1)>=1, M_p=5^h_p 2^w_p, S(A)=product_(p in A)M_p. Every charge statement in this report concerns log S, a combined 5-adic/2-adic charge. It is not a bound on the 5-adic part alone. The total log S(D5)=e log5+O(1), because (5^e+1)F(D5)=2S(D5).

The main new step is the exclusion of all exact truncation exceptions for protected alternating polynomial factors. The classical coefficient alternation and the prior deficient-cut theorem are explicitly attributed. The grid construction then combines genuinely disjoint source factors. It does not add bounds from overlapping decompositions.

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

## 8. Two-axis grid theorem for arbitrary fixed odd K

### The protected input and actual setting

Write F_n(X)=X^n+1. For odd k>=3 put Q_k(Y)=F_k(Y)/F_1(Y). For coprime odd u,v>1 put

    D_(u,v)(Y) = F_(uv)(Y) F_1(Y)/(F_u(Y) F_v(Y)).

The input says that the source factors F_1(5^h), Q_k(5^h), and D_(u,v)(5^h), when supplied by an actual E forest, have the full all-scale low-prefix law: with fixed polynomial P of degree d and h->infinity,

    liminf log_5 S({p<=5^(z h)})/h >= min(z,d)

for every fixed z>0. The first two inputs are the previous `polynomial-cut-20261208/PROOF.md`; the third is the current protected generalized-binary result. The actual complete ordinary forests of distinct factors are disjoint by unique ordinary supply. This is the five-source orientation, retaining all literal H2 e parities.

### 1. General grid identity

Let K=UV be ANY fixed odd integer with gcd(U,V)=1, and choose chains

    1=U_0 | U_1 | ... | U_r=U,
    1=V_0 | V_1 | ... | V_s=V,

with proper steps u_i=U_i/U_(i-1)>=3 and v_j=V_j/V_(j-1)>=3. Either axis may be empty when its endpoint is 1. The numbers u_i can have many primes; the condition gcd(U,V)=1 guarantees gcd(u_i,v_j)=1 for every cell.

Define polynomial factors

    B_00(X)=F_1(X),
    B_i0(X)=F_(U_i)(X)/F_(U_(i-1))(X),
    B_0j(X)=F_(V_j)(X)/F_(V_(j-1))(X),
    B_ij(X)= F_(U_i V_j)(X) F_(U_(i-1)V_(j-1))(X)
             /[F_(U_i V_(j-1))(X) F_(U_(i-1)V_j)(X)]
                 (i>=1,j>=1).

Every factor is protected:

    B_i0=Q_(u_i)(X^(U_(i-1))),
    B_0j=Q_(v_j)(X^(V_(j-1))),
    B_ij=D_(u_i,v_j)(X^(U_(i-1)V_(j-1))).

In particular, polynomiality follows from the coprime two-generator factor and substitution. There is no use of coefficient alternation for three generators.

The protection is preserved under substitution: D_(u,v)(-1)=1, by canceling the simple zeros in its displayed quotient, so gcd(D_(u,v)(Y),Y+1)=1 for every integer Y. In an interior cell Y=5^(g U_(i-1)V_(j-1)), and Y+1 is also the product of the lower-left grid rectangle. Since Y=1 mod4 and Y>=5, Y+1 has v2=1 and an odd factor greater than1. Thus the protected-factor proof's obstruction to a truncation divisible by Y+1 remains applicable in every grid cell.

The product telescopes exactly:

    product_(i=0..r,j=0..s) B_ij(X)=F_(UV)(X)=X^K+1.      (G1)

Proof: the product of column j=0 is F_U. For each j>=1 the product over i>=1 is F_(UV_j) F_(V_(j-1))/(F_(UV_(j-1)) F_(V_j)); multiplying B_0j leaves F_(UV_j)/F_(UV_(j-1)). The remaining product over j telescopes to F_(UV).

Define increments A_0=C_0=1, A_i=U_i-U_(i-1) for i>=1, and C_j=V_j-V_(j-1) for j>=1.  Then

    degree B_ij=A_i C_j,
    sum_i A_i=U, sum_j C_j=V,
    sum_(i,j) degree B_ij=K.                              (G2)

### 2. All-scale law for arbitrary fixed K

Consider ANY sequence of actual E solutions with e=Kg->infinity. Set X=5^g and let D_ij be the full ordinary forest of B_ij(5^g). At a global label cutoff 5^(t e), each protected-factor law, with its fixed substitution exponent accounted for, gives

    liminf log_5 S(D_ij intersect {p<=5^(t e)})/e
      >= min(t, A_i C_j/K).

There are finitely many cells because K and the chosen chains are fixed. Their forests are disjoint, so smooth row charges multiply and logarithms add. Therefore

    liminf log_5 S(D5 intersect {p<=5^(t e)})/e
      >= G_(U,V)(t):=sum_(i=0..r,j=0..s) min(t,A_i C_j/K). (G3)

The total normalized charge is 1+o(1), giving the corresponding high-prefix upper bound 1-G_(U,V)(t). No restriction on root counts, depth, branching, X, or the number of distinct primes in the FIXED K is used. Thresholds may depend on K,t and the protected polynomials; (G3) is not uniform for arbitrarily moving K.

With a_i=A_i/U and b_j=C_j/V, the weight partition is the tensor product (a_i b_j). Its entries sum to one. Thus G_(U,V) is explicit, increasing and concave, and equals 1 once t reaches max_(i,j) a_i b_j.

### 3. Strict improvement over the corresponding quotient chain

First traverse all U steps, then all V steps. The earlier one-dimensional quotient-chain partition consists of

    a_i b_0 (0<=i<=r), and b_j (1<=j<=s).

The grid keeps the first group and splits each b_j into (a_i b_j)_(i=0..r). Hence

    G_(U,V)(t) - F_concat(t)
      = sum_(j>=1) [sum_i min(t,a_i b_j)-min(t,b_j)] >=0.   (G4)

If U,V>1, the inequality is strict for every

    0<t<max_(j>=1)b_j=(v_s-1)/v_s.

Indeed b_j>t and a nontrivial positive split imply sum_i min(t,a_i b_j)>t. The reverse concatenation is handled symmetrically.

For one step on each axis, u>=v, the grid degrees are (1,u-1,v-1,(u-1)(v-1))/uv. Compared to the better of the two orders of these fixed steps, u then v, only the outer weight c=(v-1)/v is split into a=(v-1)/(uv) and b=(u-1)(v-1)/(uv), a<=b. The improvement is exactly

    t              for 0<=t<=a,
    a              for a<=t<=b,
    a+b-t          for b<=t<=a+b,
    0              for t>=a+b.                            (G5)

### 4. Optimal axis chains and unrestricted prime count

For fixed U and V, splitting all composite steps into primes, and then ordering each axis's prime factors in nonincreasing order, maximizes G_(U,V)(t) simultaneously for all t.

Proof for one axis: splitting ab replaces (ab-1)c by (a-1)c and a(b-1)c, preserving total and increasing sum min. If adjacent a<=b are swapped, the pair proportional to (a-1,a(b-1)) becomes (b-1,b(a-1)); its smaller entry increases and larger entry decreases. Thus its min sum cannot decrease. Repeat swaps. Tensoring preserves domination because

    sum_(i,j)min(t,a_i b_j)=sum_j b_j sum_i min(t/b_j,a_i).

For any K with at least two distinct primes, split its ordered prime factors into a nonempty large-prime group U and a nonempty small-prime group V, with every power of a given prime kept on one axis. Then the concatenated optimized chains reproduce the optimal one-dimensional prime chain for K; (G4) gives a strictly stronger grid envelope in the indicated interval. Consequently this improvement works for arbitrary fixed odd K, with no bound of two on its distinct-prime count.

If K=p^a q^b has exactly two distinct primes, choose U=p^a,V=q^b and one prime per step. The grid is exactly the full primitive partition, since its cell degree is phi(p^i q^j) and its polynomial is Phi_(2p^i q^j)(X). For three or more distinct primes, the grid generally groups several primitive factors; no claim to the full totient envelope is made.

Example K=105, U=15 with U-steps (5,3), V=7: the grid degrees are (1,4,10,6,24,60), summing to105. The full primitive degrees are (1,2,4,6,8,12,24,48). The grid's larger60 cell is protected as D_(3,7)(X^5); it is not silently treated as a single three-prime cyclotomic factor.

### 5. Limits

The result is an all-size necessary mass-distribution theorem conditional only on actual E and a fixed divisor K of e. It gives no absolute e or a bound. It does not establish that e has a fixed nontrivial divisor along every escaping family. The K=1 case recovers the full-source law. Disjointness and analytic thresholds are not extrapolated from finite tests.


### 8A. Finite maximization and uniform finite menus

For each fixed odd K, optimize the prime-descending axis chains for every coprime split K=UV. There are only finitely many splits (each full prime power is assigned to one axis), so at each fixed t one may take the maximum of the grid envelopes:

    G*_K(t)=max_(UV=K, gcd(U,V)=1) G_(U,V)(t).

The low-charge liminf is at least G*_K(t). Different splits need not be ordered uniformly in t: this is a pointwise finite maximum, not an asserted universally optimal split. Bounds from overlapping grids are maximized, never added.

For every fixed integer B>=1 and fixed t,epsilon>0, there is an ineffective E0(B,t,epsilon) such that every actual solution with e>=E0 satisfies

    log S({p in D5:p<=5^(t e)})/(e log5)
      >= max_(odd K<=B, K|e) G*_K(t)-epsilon.

Proof: take the maximum of the finitely many exceptional thresholds for K<=B; the relation e=Kg converts each local threshold on g to a threshold on e. K=1 is always present. This treats varying exponents without assuming a common nontrivial divisor, but B is fixed first. It does not justify taking B=e or allowing arbitrary moving polynomial degree.

## 9. Other investigated directions and retained limitations

[STRUCTURE.md](STRUCTURE.md) derives an exact all-subset inequality from a finite rational cut-deficiency parameter and the existing arbitrary-cut theorem. It yields simultaneous combined-charge inequalities S_k+log M_k<=N log beta+o(N), including the binary direct-factor-one case. The earlier CONCENTRATION already proves the main individual size/charge principle and fixed-rank concentration in its separating-factor scopes; those principles are not counted as new. Previous exact five-own-charge inequalities are also retained. Neither child-product iteration nor unrestricted path length is eliminated.

[CHAIN_LIMITS.md](CHAIN_LIMITS.md) records exact chain optimization, valid fixed-divisor diagonal limits, and an elementary effective low-degree support bound usable for moving K. Its uniform cyclotomic magnitude estimate is an inherited/background identity, not a new discovery. In particular, small phi(u)/u may put the entire source forest at subexponential label scales; the new exponential-scale laws are compatible with that situation and give no contradiction there.

The genuine remaining gaps are: (i) deriving a global contradiction from the allowed mass profiles; (ii) handling a->infinity with e fixed; (iii) controlling polynomial-dependent thresholds when factor patterns change without a fixed finite menu; (iv) ruling out unrestricted prime paths/branching. No absolute a, e, cross-transfer, or forest-complexity cap has been established.

## 10. Verification and proof status

See [verification.json](verification.json) for exact commands, versions, output hashes, counts, and independent reviews. The primary checker uses SymPy exact polynomial division/factorization; independent coefficient and grid checkers use only standard-library integer and rational arithmetic. The exact (E) controls (a,e)=(2,1),(6,1),(18,4) all have e<41 and are outside H2. No new H2 witness was found. Finite coefficient, integer-evaluation, and forest checks supplement the all-size proofs; they do not prove the analytic Subspace Theorem or supply an effective exceptional threshold.

The environment has no local lean or lake. No new Lean file, build, kernel/axiom audit, or official checker run is claimed for this report. Existing active verification modules are preserved.
