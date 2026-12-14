# Cumulative path-charge cutoff for arbitrary unitary-perfect forests

2026-12-15 JST. General paper theorem for arbitrary exponents and arbitrary numbers, sizes and branching patterns of ordinary vertices. No finite range of X,e,a is assumed. It yields a new antichain inequality, two local half-exponent bounds and a charged-chain-width recurrence. It does not complete Erdős 1052, the assigned H2 or either R2 hypothesis. No Lean/formal certification or official submission is claimed.

## 1. Source decomposition for arbitrary hubs

A unitary perfect integer satisfies prod_{p^f||n}(p^f+1)=2n. It is even: if n were odd, taking v2 forces exactly one prime-power component, whose abundance is less than 2. Call 2 and every odd prime of exponent at least two hubs. For the binary-source conclusions below assume at least one odd hub (the squarefree odd-part case is already covered by Graham).

Every ordinary odd exponent-one prime has a unique supplying numerator, of multiplicity one. A row for ordinary prime p assigns all ordinary prime divisors of p+1 as children. These have labels smaller than p. Hence ordinary vertices form disjoint forests owned by the source numerators beta^E+1 of the hubs beta (E=v_beta(n)). For the forest of one hub, write

    beta^E+1 = D prod_{r root} r,
    p_v + 1 = m_v beta^w_v prod_{q child of v} p_q.

Here D and m_v are positive beta-coprime integer products of the foreign hubs. The full multiplier m_v beta^w_v is even, at least 2. All ordinary labels are positive odd primes. For odd beta, D and every m_v are even. Write

    W = sum_v w_v,
    I = E-W,
    M = D prod_v m_v,
    A_beta = (1+beta^(-E)) prod_v (1+1/p_v).

For an odd hub I is its total incoming external beta-charge by valuation, so I>=0. For beta=2, I is incoming external dyadic charge less one, hence I>=0 when another hub exists. Exact cancellation of ordinary numerators and denominators gives

    M = beta^I A_beta.
    
The group abundances A_beta multiply to 2, each strictly larger than 1. Since at least two groups exist,

    beta^I < M < 2 beta^I.                                  (1)

For odd beta, M>=2 implies I>=1. No upper bound on foreign multiplier magnitudes, foreign hubs, charge or number of ordinary vertices is imposed.

In the single-five problem, use a=v2(n), e=v5(n), X=total incoming five-charge from the binary forest, Y=total binary height of the five forest. Then for the five source beta=5, E=e, I=X, W=e-X, M=2^(Y+1). For the binary source beta=2, E=a, I=Y, W=a-Y, M=5^X. In particular 2^Y<5^X<2^(Y+1), Y=floor(log2 5^X).

## 2. Two elementary cutoff lemmas

A cut C is any nonempty antichain of ordinary vertices in the ancestor order. Replace each vertex in C by value -1, ignoring its descendants; evaluate the still visible rows recursively by p_v=m_v beta^w_v prod(child values)-1. Denote D times the product of the resulting root values by F_C. Put f=|C| and define the visible quantities

    S_C = sum of w_v over visible vertices,
    M_C = D prod of m_v over visible vertices.

Every truncated subtree value is a nonzero odd integer. Define d(v) as the cumulative own charge sum along the path from its root through v, including both ends. Denote t= min_{v in C} d(v).

### 2.1 Cumulative modulus

    F_C == beta^E+1 (mod beta^t).                            (2)

Proof: replacing a cut vertex v by -1 changes that subtree value by p_v+1, which is divisible by beta^w_v. At each strict ancestor, the change is multiplied by that ancestor's own multiplier m_u beta^w_u and the other child values. Thus the change at its tree root is divisible by beta^d(v). Sequentially replacing the cut vertices is legitimate: antichain vertices do not overwrite one another, and all sibling values after previous replacements are integers. Multiplying by other roots and D preserves divisibility. Summing these successive changes proves (2). Each d(v)<=W<=E, hence

    beta^t divides F_C-1.                                  (3)

For t=0, this is the trivial modulus one, which is allowed.

### 2.2 Uniform magnitude including signed cuts

For a truncated subtree let x be its value, A the product of all its visible full multipliers, and k the number of its frontier cut holes. Then

    |x| + 1_{x<0} <= 2^k A.                                (4)

Moreover sign(x)=(-1)^k. The cut value -1 has A=1,k=1 and satisfies (4) exactly. A fully visible leaf with multiplier m>=2 has x=m-1>=1 and satisfies the inequality. For a visible internal vertex, all child values are nonzero odd integers. If their product is positive, the new value is positive and its absolute value is at most the multiplier times their absolute product. If their product is negative, choose one negative child. Its bound (4) has at least unit slack; multiplying by the other absolute values (all at least one) and the parent's multiplier (at least two) gives slack at least two. This exactly absorbs the +1 in |x| and the additional +1 in (4). The sign rule also follows because m>=2 and the child product is a nonzero odd integer. This proves the induction.

Apply (4) to all roots, and multiply by D. If F_C<0, at least one root has unit slack and the product still has at least unit slack after multiplication by D. If F_C>0, subtraction of 1 does not increase its absolute value. In either case,

    |F_C-1| <= 2^f M_C beta^S_C,   sign(F_C)=(-1)^f.         (5)

In particular, a singleton cut always gives F_C<0, regardless of whether its source itself is odd or even. Unlike a crude product of rowwise (m+1) bounds, the only correction factor is 2 per cut hole; it does not grow with the length of a visible unary path or with the number of visible vertices.

## 3. General antichain inequalities, with no bound on the exponents

### Odd hub

Since each cut vertex is excluded from M_C and has even foreign multiplier m_v>=2, 2^f M_C<=M. Also F_C is even because D is even, so F_C-1 is nonzero. By (1),(3),(5),

    beta^t <= |F_C-1| <= M beta^S_C < 2 beta^(I+S_C)
            <= beta^(I+S_C+1).

As t is integral,

    min_{v in C} d(v) <= I + S_C.                          (A)

This is valid for EVERY nonempty antichain in EVERY odd-hub forest of ANY UPN. Its constant I is the incoming external charge, not the total foreign multiplier or the exponent E. In particular it accommodates moving odd repeated primes and arbitrary foreign transfers.

For single-five this is t<=X+S_C. The earlier five-frontier-valuation report bounded ordinary row charge via cutting by its own local charge and a magnitude bound 3^H. Here the modulus is cumulative along the entire path, and the sharper magnitude estimate removes the width/height-dependent correction from the constant.

### Binary hub

For beta=2, foreign multipliers need not be even. We still have M_C<=M. If F_C !=1, equations (1),(3),(5) give

    2^t <= |F_C-1| < 2^(I+S_C+f+1),

so

    min_{v in C} d(v) <= I + S_C + |C|.                    (B)

This holds, in particular, for every singleton cut, every odd-cardinality cut, and every cut if D>1. In single-five, I=Y and D=5^v5(2^a+1), so the latter applies automatically when v2(a)=1.

Exact obstruction for even cuts: F_C=1 is possible only if D=1, the number of cut roots is even, every visible full multiplier equals 2, and every visible vertex has an even number of cut children; these conditions are also sufficient. Necessity: all truncated root absolute values must equal one. Every visible vertex with absolute value one must be +1; it requires full multiplier 2, each child absolute value one, and positive child product. Apply this recursively, noting that only cut children are negative in this situation. Sufficiency is the same induction. In particular once any nontrivial multiplier is visible in an increasing reveal process, the exceptional equality is impossible in all subsequent cuts. We do not discard the exceptional case by supposition.

## 4. Local half-exponent constraints and off-path charge control

For any ordinary vertex v, take the singleton cut {v}. Let T_v be its full descendant subtree, including v. Then the visible charge sum is W - W(T_v). Both (A) and (B) apply unconditionally in their corresponding source. Substitution of I+W=E gives:

    odd source:    d(v)+W(T_v) <= E;                        (C)
    binary source: d(v)+W(T_v) <= E+1.                      (D)

In particular both d(v) and W(T_v) contain w_v, so

    odd source:    2 w_v <= E,
    binary source: 2 w_v <= E+1.                           (E)

For single-five, every five-side row has 2*v5(p+1)<=e, and every binary-side row has 2*v2(p+1)<=a+1. No restriction on v2(a), e parity, or the other H2 filters is needed.

More specifically, let A_v be the strict ancestors of v and let Z_v be the own charge on all vertices outside A_v and T_v. These sets are disjoint and their union with A_v,T_v is the forest. Equations (A),(B) imply

    odd source:    w_v <= I+Z_v;
    binary source: w_v <= I+1+Z_v.                         (F)

For any chosen ancestor chain P containing v, all of P is contained in A_v union T_v. Consequently Z_v<=W-W(P). If charge W-T lies on a single chain and its number of positive-charge vertices is k_P, then

    odd source:    W <= T + k_P(I+T);
    binary source: W <= T + k_P(I+1+T).                     (G)

The same statements apply to any arbitrary chains, not only pure unary paths. This gives a necessary dispersion condition for large own charge: outside a highly charged chain there must be enough charge, unless that chain has many positive rows.

## 5. Arbitrary charged-width recurrence for an odd source

Let K be the number of positively charged vertices, and r the number of those having no strictly descendant positively charged vertex. If K=0 then E=I. Otherwise 1<=r<=K; these r charge-terminal vertices form an antichain. Assign every positive vertex to one charge-terminal descendant; vertices assigned to the same terminal form a chain. This partitions all K positive vertices into r ancestor chains even if the ordinary forest has arbitrarily many additional zero-charge branches.

Reveal a forest from the roots downward. At each stage the unrevealed subtrees have an antichain of frontier holes; choose a hole with smallest cumulative own charge d(v) and reveal just its row, exposing its children. Every actual complete forest admits this ordering. The visible charge sum S is the sum of charges already assigned. Let S_i be the already revealed charge in the chain containing a positively charged chosen vertex v. All these earlier chain vertices are ancestors of v, so d(v)>=S_i+w_v. Equation (A) therefore gives

    w_v <= I+S-S_i,  S_i(new) <= I+S.

A zero-charge reveal leaves every counter unchanged. Starting r counters at zero, we perform K updates with each chosen counter replaced by a value <= I+sum of the current counters; all others stay unchanged.

Define t_j=0 for j<=0, t_j=1+sum_{i=1}^r t_(j-i) for j>=1, and G_r(K)=sum_{i=0}^{r-1}t_(K-i). At every step the sorted counter vector is dominated componentwise by the greedy vector that replaces its smallest counter by I+sum of the greedy counters. Proof: the other r-1 coordinates of any sorted vector x after one removal are bounded by its r-1 largest coordinates, which are in turn bounded by the r-1 largest coordinates of any dominating vector y. The new coordinate is <=I+sum y, the largest of the greedy update. Sorting preserves this domination. Induction proves the claim. Greedy replacement introduces I*t_j at step j, retaining the last r such values (and initially zeros). Thus

    E <= I[1+G_r(K)].                                       (H)

This is an explicit general paper theorem, with arbitrary K,r, no computational enumeration and no fixed exponent/hub magnitude assumption.

For r=1, G_1(K)=K, hence E<=I(K+1). For r=2, t_j=Fib_(j+2)-1 (Fib_0=0,Fib_1=1), hence E<=I(Fib_(K+3)-1). For r>=2 let lambda_r in (1,2) be the unique real number with sum_{i=1}^r lambda_r^(-i)=1. The function is strictly decreasing and has endpoint values r>1 and 1-2^-r<1. Adding 1/(r-1) to t_j turns the recurrence into a homogeneous one, with constant initial values for j<=0; induction bounds

    t_j+1/(r-1) <= lambda_r^(j+r-1)/(r-1).

Summing the last r coordinates gives

    E-I <= I lambda_r^(K+r)/(r-1).                          (I)

Also, since the greedy sum increases by at most its previous value plus I, E<=I*2^K regardless of r. For fixed charged width r and growing K the sharper bound (I) has a base strictly smaller than 2 (r=2 gives the golden ratio). These bounds are compatible with unbounded E when I,K grow, and do not give an absolute exponent bound.

### Single-five corollaries

For beta=5, I=X, E=e, and K<=Y-1: at least one root has charge zero since if all roots were -1 mod 5 then 2 times their product would be ±2, not 1. Each row has height >=1. In particular,

    e <= X[1+G_r(K)],  K>=ceil(log2(e/X)).

If the positive charges all lie in one ancestor chain (r=1),

    e <= X(K+1) <= X Y.                                     (J)

Since Y=floor(X log2 5), this is a quadratic bound rather than the earlier universal exponential e<5^X. With arbitrary r>=2, equation (I) supplies an explicit width-sensitive growth law. The result needs no restriction on e or a, so includes both H2 parity branches and the 8|e sibling. The universal bound e<5^X from the preceding report may be combined by taking the smaller upper bound. No inference that r is bounded, or that e grows at the maximal rate, is made.

For the binary side the singleton theorem (D) applies even if c=v5(2^a+1)=0; it controls heights on any one ancestor chain by the total height off that chain and Y+1. For general cuts the exact exceptional pattern from Section 3 remains. These are restrictions on divergent solutions rather than a bound on a.

## 6. Exact regressions and unsuccessful alternate route

check.py verifies the signed magnitude/slack rule, the cumulative divisibility at every cut, sign and binary-exception characterization, counter dominance by exhaustive finite small counter-state enumeration, recurrence formulas, and actual known unitary perfect examples. Additional checks vary the odd source base (synthetic polynomial forests, not actual prime forests) and check the generalized odd source in n=90, where beta=3. Two identical exact runs are recorded in check.log and check2.log. Finite tests do not prove a universal theorem or establish primality of unbounded configurations; the universal proof is in Sections 1--5.

An alternate attempt extending the source-free pure-forest abundance-gap certificate to mixed multipliers 2^h5^w with 3 isolated did not close. An exploratory prefix search with upper tails had 2,5,13,139,2894 surviving states at cutoffs 32,128,512,2048,8192; the next stage was stopped. Those exploratory states have not been independently audited and no exclusion is claimed from them. No reliance on that search in the above paper theorem.

The unbounded X branch and the fixed-X multiple-ray binary escape remain unresolved. Neither a uniform ordinary leaf bound nor a uniform nonmodal-row bound is established. In particular, no unconditional proof of the assigned H2 or original conjecture is asserted.

Sources reviewed: exact assigned H2 and R1/R2 open steps, https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; original problem https://www.erdosproblems.com/1052 ; previous five-frontier-valuation-20261215; rare-multiplier-dispersion-20261214; weighted-packet-gap-20261214; pure-forest-gap-20261209; asynchronous-sparse-convolution-20261213; Graham 1989 https://www.fq.math.ca/Scanned/27-5/graham.pdf . Selective verification, no exhaustive archive or priority review. The source-and-forest definitions are those of the preceding exact balance reports.
