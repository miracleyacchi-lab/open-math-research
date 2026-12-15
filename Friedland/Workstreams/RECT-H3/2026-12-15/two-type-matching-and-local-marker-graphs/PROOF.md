# RECT-H3 G45 — two-type matching; marker-coordinate local blocks with arbitrary full graphs

2026-12-15 JST. Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. These are mathematical sufficient theorems for unrestricted sizes within their stated inequalities, NOT a complete proof of H3. Initial shared main 7fe6a581168a37a7a54b99521214dc6bac3c16d7; both shared ledgers read, including G44. The latest parallel dual-contact-collective-span proof's orthogonality approach is distinct from this construction.

## 0. Definitions and fixed genuine-row dependencies

Let A=2s>=6, B>=5, L=A+B-2<C<(A-1)(B-1), R=ceil(ABC/(L+C))=sm+q, 0<q<s, m>=B. Either nonlargest tensor axis may be A. Take j=s-q groups with M_h=m owned rank-one labels and q with M_h=m+1. Write K_h=2B-M_h>=2, D_h=M_h-B. The tangent quotient formalism, generic realizability of K_h-by-B quotient pencils (P_{h,1},P_{h,2}), and lift to the bounded integer witness are G38/G39, with exact pooled rank and ordinary recovery from G43B/G41D. For source h with full receiver set F_h (not containing h), let f_h=sum_{g in F_h}(K_g-2)<=D_h and d_h=D_h-f_h. Each g quotients third space by its own labels and those of its full incoming sources, with generic remaining dimension

    ell_g=max(0,C-M_g-sum_{h:g in F_h} M_h).

For ell_g>0 put N_g=R-M_g-sum_{h:g in F_h} M_h. Ordinary rows from exterior label i are P_{g,1} y_i tensor z_i and P_{g,2} y_i tensor z_i in the projected third quotient. G41C proves the actual full-normalization kernel projects onto the coordinates of ANY prescribed collection of at most d_h marker labels, at every unmarked evaluation label. Marker j is assigned to one partial recipient g(j) outside F_h and h. Perturb its first factor toward e1 of that recipient, zero on other non-full recipient coordinates, and use the full quadratic perturbations on F_h with the G41C hierarchy.

For each unmarked i choose a genuine normalized kernel vector w with marker coordinates one at j and zero at all other markers of source h. The completed divided difference to a partial target g is

    sum_{k != i} w_k [P_{g,1} y_k (v_{k,1}-v_{i,1})
                    +P_{g,2} y_k (v_{k,2}-v_{i,2})]/(t_k-t_i).

Thus after scaling by t_j-t_i the vector is exactly P_{g,1} y_j if g=g(j), and zero at every other partial recipient. The genuine full components have already been eliminated by normalization. Distinct tags at the same i are independent kernel rows by their prescribed coordinate projections. Nothing is assumed about generic independence of arbitrary formal divided-difference rows. This is the fixed G41C support identity, not a new proof of G41C or of the earlier lifting lemmas.

## 1. G45A — exact arithmetic for dedicated two-type routing

Here use no full edges and no tags; each source may send all its genuine partial rows to at most one other group. Write n_0=j, n_1=q, M_0=m, M_1=m+1, K_t=2B-M_t, and

    Delta_t=max(0,K_t*(C-M_t)-2*(R-M_t)),
    G_{ut}=M_u*min(M_u-B,K_t-2), u,t in {0,1}.

For every recipient g of type t choose nonnegative integers l_g,h_g. The following is an exact criterion for feasible dedicated routing of these donor counts and sufficient to prove H3:

    l_g <= n_0 - [t=0],  h_g <= n_1 - [t=1],
    l_g*G_{0t}+h_g*G_{1t} >= Delta_t,
    sum_g l_g <= n_0,    sum_g h_g <= n_1.                      (1)

No high-ordinary hypothesis is needed. Necessity for a dedicated graph with these gains is immediate: a sender is used at most once, and cannot send to itself. For sufficiency, make l_g slots (resp. h_g) for each recipient and join them to all type-0 (resp. type-1) sources except that recipient itself. Hall holds for each type: a nonempty subset of slots belonging to one recipient has at most n_u-[t=u] slots; a subset belonging to two or more distinct recipients has ALL n_u sources in its neighbor union, hence at least as many neighbors as slots by the aggregate inequality. Match each type independently. The result assigns each donor to at most one recipient and has no self edges. A group can both send and receive. Receiver g has total ordinary capacity 2*(R-M_g) and extra capacity at least Delta_t; by G43B (unconditional no-full-edge pool) and G41D (all labels of each main donor) the actual target rank is full. The nonzero rank conditions are separately nonempty opens in the same unrestricted raw graph parameter space. Their finite intersection and the G39 lift prove H3. The criterion is necessary only for the stated capacity architecture, NOT for H3 itself.

This reduces graph search to integer arithmetic in two inventories. For each t and admissible l, choose the least h with h*G_{1t}>=max(0,Delta_t-l*G_{0t}) (if the gain is zero, set h=0 only when the right side is zero). Discard h violating the singleton constraint, and use a one-dimensional inventory DP: at each step record for each total low-donor usage the minimum high-donor usage, dropping states over either total budget. This is exact because larger high usage at the same low usage never helps a future assignment. No graph enumeration, no high-ordinary gate, and no cross-receiver nonincidence constraint are required. routing.py implements it; match() reconstructs actual edges with augmenting paths.

## 2. G45B — independent marker directions and paired deficient coordinates

Local lemma: let B>=K>=3, d>=4 even, 2<=r<=d-2 even, 1<=p<=K-2. Let

    n=(K*d-p*r)/2.

There are n exterior ordinary labels, p prescribed distinct marker labels assigned to this target, and u distinct sources supplying these p tags. Choose r unmarked labels of EACH of these u sources, with different sources' labels distinct; the same r labels of one source may serve every tag of that source. They must be disjoint from the p markers. We prove full local K*d rank provided

    n>=p+u*r,
    F >= u*r,                                                   (2)

where F is the number of slots free of all deficient coordinates in the explicit graph below. In particular u=1 always satisfies the free-slot inequality. There is no requirement that all source labels be included in the local ordinary block.

### 2.1. An ordinary graph with at most K oriented edge types

Designate coordinates 1,...,p deficient of degree d-r. All others have degree d. Use repeated slots of oriented edges, each edge type realized by a distinct basis vector of the B-dimensional middle factor: on that basis vector P1 and P2 are the two coordinate covectors at its tail and head. No loops. We describe a graph with at most K such types.

- Pair deficient vertices in order. Each pair (a,b) carries oriented edge a->b of multiplicity 1 and b->a of multiplicity d-r-1. Both positive since d-r>=2. This uses only two edge types for two deficient vertices, and provides a marker slot with tail at EACH of them.
- If p is odd, the last deficient vertex a must use regular vertices. If the number K-p of regular vertices is even, take two regular vertices b,c; use triangle a->b, b->c, c->a with respective multiplicities (d-r)/2,(d+r)/2,(d-r)/2. If K-p is odd (hence >=3), take regular b,c,e; use a->b with d-r, b->c and b->e with r/2 each, c->e with d-r/2. Each construction has the required degrees and a positive marker edge at a.
- Pair the remaining regular vertices, one oriented edge of multiplicity d for each pair. When there is an odd number of remaining regular vertices (only possible when p was even), use a regular triangle of edge multiplicities d/2 and pair the rest. K-p>=2 ensures that an odd regular-count case has at least three.

The degree sum is K*d-p*r, so exactly n slots. The number of edge types is at most K<=B: each paired deficient block contributes 2 types on 2 vertices, a triangle 3 on 3, the 4-block 4 on 4, and regular pairs 1 on 2. Every deficient vertex has a distinct marker slot with its tail there. F, the number of slots neither endpoint of which is deficient, is

    F=(K-p)*d/2                   if p is even,
    F=((K-p-1)*d+r)/2             if p is odd.

This follows by counting the edges incident to deficient pairs and to the possible lone deficient vertex. Thus F>=r. It is much less restrictive than requiring three distinct vertices per tag and using r_total selected labels for all p tags.

Place the p named markers at their distinct tail slots. Place the u disjoint selected-label sets at free slots, possible by (2); fill other slots arbitrarily with the other ordinary labels. Give all n third vectors general linear position in C^d (e.g. a moment curve). Each deficient coordinate has d-r ordinary rows from distinct labels, and receives r further rows from its own tag at the selected labels of that source. These labels do not meet it in the ordinary graph. They sum to d distinct third vectors; in that coordinate their rank is d. Each regular coordinate has d ordinary third vectors from distinct labels, also rank d. All these tests are coordinate-separated. The local total rank is exactly Kd. The derivative rows have vector P1 y_j=e_a in this witness. They do not mix markers into one Cauchy row; each is a distinct actual kernel extraction direction.

### 2.2. Legitimacy as generic actual rows

The coordinate witness is a nonzero minor of a polynomial matrix whose rows are genuine ordinary pairs and the scaled target-only marker rows from §0. That matrix uses free middle source labels, the free target pencil, and free projected third vectors. Its proof does not require the special coordinate assignment itself to have full middle rank or full normalization minors. The nonzero polynomial open intersects the G38 realizable-pencil open; via actual own-label radial products it is nonempty in the true factor parameter space. The generic normalization onto marker coordinates of G41C is another nonempty open in that same unrestricted factor space and does not constrain this selected target-only row formula beyond the scaled identity. Intersect both. The third vectors of the source labels not selected for the local block are unconstrained here and may be placed elsewhere. Additional markers at this source for other receivers are excluded from the r selected labels by definition, so the exact zero off-target formula holds also when some of those markers are outside the local block.

This proves the lemma uniformly for arbitrary local d,p,r, without a size cutoff. It includes p>K/3, and r_total=p*r may exceed the number of available unmarked source labels: r, not p*r, is the needed number per source, because each selected evaluation uses p (or fewer) independent true kernel vectors.

## 3. G45C — arbitrary full edges, dedicated donors and multiple tagged donors

Use arbitrary F_h as in §0 and assign a total P_h<=d_h markers to allowed partial destinations. Let p_g be the number arriving at g, u_g the number of distinct tag senders to g. In addition allow a set of dedicated sources with NO full outgoing edges and NO outgoing tags, each dedicated to a single other target. For target g let T_g be its dedicated donor set. These sources are exterior at g. Define

    Q_g=sum_{h in T_g} M_h,
    G_g=sum_{h in T_g} M_h*min(D_h,K_g-2),
    Delta_g=K_g*ell_g-2*N_g-G_g.

If ell_g=0 target is already cleared. For every other target require either no markers and Delta_g<=0, or the following:

    1<=p_g<=K_g-2, choose even d>=4, even 2<=r<=d-2,
    d<=ell_g,  p_g*r>=Delta_g,
    P_h+r<=M_h for each source having a tag to g,
    n=(K_g*d-p_g*r)/2 <= N_g-Q_g,
    p_g+u_g*r<=n,    u_g*r<=F(K_g,d,p_g).                    (3)

These are sufficient for H3. They may be chosen differently at each target, with a single shared marker assignment. In particular no local requirement ell_g<=M_h-P_h (G41C global-span condition), no restriction to one shared donor, no need for all labels of each tagged source to enter the local block, and no requirement that all receivers have the same ordinary budget. This is an alternative to the general full-edge fractional-pool rank proof, not a proof that its nonincidence restriction can be removed for arbitrary dedicated full donors.

Proof for a fixed g: Choose its own and full incoming third factors generically spanning the removed space. In the resulting quotient of dimension ell_g split V+W of lengths d and ell_g-d (for p_g>0). Each tag source has r unmarked evaluation labels as required; select these, its markers assigned to g, and enough other exterior labels outside dedicated donors to obtain n local labels. By (3) all fit. Put these projected vectors in V, all other exterior labels in W. No target-specific restrictions are imposed on the third factors of other groups in their own quotients at this stage.

V has full rank by §2, using 2n ordinary rows and p_g*r distinct genuine normalized marker rows. Every dedicated donor is entirely in W. The ordinary and dedicated capacity in W is

    2*(N_g-n)+G_g = K_g*(ell_g-d) + p_g*r-Delta_g
                  >= K_g*(ell_g-d).

For no dedicated sources, ordinary pair rank suffices: assign consecutive coordinate pairs cyclically on K_g coordinates (at most K_g edge types) and put all projected third vectors in general linear position. If 2N>=K*l, each coordinate occurs at least l times and the rank is full. The same ordinary proof works for p_g=0 and K_g=2. For dedicated donors, G43B exact no-full-edge pooled rank plus G41D ordinary recovery suffice, since all their labels stay in W. Other exterior labels here contribute ordinary rows only. The selected ordinary recovery proof G40/G41D uses the actual full-window quotient, not any fictitious independent generic full-normalization directions. Its nonempty rank opens and the local V rank open are taken on the same target-specific third splitting and unrestricted other raw factors: each sees only its own free projected third coordinates, and the shared middle/first-factor rank conditions are nonempty opens, not fixed specializations of the other block. The full incoming third space has generic rank and the choice of bases of V,W is free. Hence intersect them.

Return to the unrestricted common raw parameter space after this target-specific witness. Ordinary rows, the exact normalized tag rows, and genuine dedicated rows are target-only modulo full and ordinary constraints by §0, independent of the other targets' third splittings. Every target's full-rank condition is a nonempty open in the same unrestricted raw graph space. Intersect all of them with all G39/G41C normalization/pivot opens. By the actual tangent limiting matrix and G39 lift H3 holds. No single marker row is counted in two different targets or twice within a target; different tag vectors at the same i are distinct genuine rows. The integer witness follows as before from a nonzero polynomial minor of degree <=2ABC, applying iterated interpolation on {0,...,2ABC}.

The p_g=0 case needs only full-count dedicated and ordinary recovery. Formula (3) can be certified by a small integer flow: fix d,r,p_g and bound total tags of source h by min(d_h,M_h-r) for a common r; allow edges to all non-full distinct receivers; verify the extra local free-slot inequalities for the actual resulting number u_g. marker_route.py gives one such search, not a claim that a solution exists for all inputs.

## 4. G45D — two explicit unrestricted-size families

### 4.1. All receivers may have positive deficits (no full edges)

For any s>=3,u>=1 and any integer B>=100*s*(s+u)^2, put

    A=2s, C=B+2s+2u-1, L=A+B-2,
    m=B+u, q=ceil(s/2), R=s*m+q.

These are strict rectangular formats A<B<C<(A-1)*(B-1), with C-L=2u+1. Indeed

    ABC/(L+C) = sB + sB(2u+1)/(2B+4s+2u-3).
 
The second term is su+s/2 minus a strictly positive quantity less than
(3*s*u*(s+u))/B < 1/2, so its ceiling is su+q. K_0=B-u, K_1=B-u-1, D_0=u,D_1=u+1. The clipping min(D_u,K_t-2) never clips since B>=2u+4. Direct subtraction gives signed deficits

    Delta_0=(u+1)B-2q-4su-u^2+3u,
    Delta_1=uB-2q-4su-2s-u^2+3u+4.

Both positive at the stated B. Also Delta_0>G_{00}=u(B+u) there, but

    G_{10}-Delta_0 = 2q+4su+2u^2-u+1 >0,
    G_{01}-Delta_1 = 2q+4su+2s+2u^2-3u-4 >0.

Hence each low receives one high, each high receives one low or high (high gain at least low), using all s donors. There are q highs available for s-q lows needing high donors, and at most one excess high. The assignment of one donor per recipient satisfies (1) (both types nonempty; if q>s-q choose its remaining high recipient arbitrarily distinct from its spare high source by Hall). H3 follows. Both high and low deficits positive, so the previous high-ordinary star/split gates G43C/G44C/G44D do not apply on this chosen orientation. No priority/nonoverlap claim against all other methods.

In the layer notation E=AB-R=s(B-u)-q, f(t)=t(L-t+1), the bound on B gives f(s-1)<E<f(s) and E>(s-1)L, since
E-f(s-1)=B-su-q-s(s-1)>0,
f(s)-E=s(s-1)+su+q>0,
E-(s-1)L=B-su-q-2(s-1)^2>0.
Thus the family has unbounded negative-layer t=s-1 and unbounded m-B=u, and it includes every odd additive width >=3. This is a joint unbounded family, not a finite verification.

### 4.2. Full-window cyclic family with residual third quotient exceeding source length

Let K>=4,w>=2, 2<=x<=w+1 be integers with K dividing 4-8wx. Set

    s=w+x+1; A=2s; B=K+w*(K-2);
    m=2B-K; R=s*m+1; L=A+B-2;
    C=(w+1)*m+(2*x*m+4)/K.

The divisibility follows since m=K+2w(K-2) is congruent to -4w mod K. Verify strictness directly:

    K*(C-L)=2*[w*(w+1)*K*(K-2)+2*w*x*(K-2)+2] >0,
    K*((A-1)*(B-1)-C)=2*x*[w*(K-2)^2+K*(K-2)]-K-4 >0.

Also R*(L+C)-ABC=L+C-4s>0 since C>L and B>=5; it is <L+C. Hence R is the exact critical ceiling, q=1, all low K_g=K, the single high K_g=K-1. Put high group at index s-1 (zero-based) and full edges from every h to its next w groups cyclically. Costs are w*(K-2)=D_low unless the low sender has the high among its full receivers (cost one less). High has D_high=D_low+1, so also has one spare. There are w low predecessor senders and the high with >=1 spare.

For a low target without high incoming, define ell0=C-(w+1)m=(2*x*m+4)/K, N0=R-(w+1)m=x*m+1. Exactly K*ell0-2*N0=2. Such targets are g=w,...,s-2 (there are x). A low receiving the high has ell=ell0-1,N=N0-1, signed deficit 4-K<=0. High itself also has ell=ell0-1,N=N0-1, smaller K-1, thus strictly negative signed deficit. Assign one marker from h=g+1 to each positive target g, no other partial tags. As x<=w+1, all these h are high or low within w preceding groups of high, so they have at least one spare kernel dimension. The edge g=h-1 is neither a self edge nor a full edge (w<s-1), and each h sends at most one tag.

For each positive target use p=1,d=4,r=2,n=2K-1, u_g=1. Here ell0>=4 since x>=2 and m>=K, N0>=2K+1, each source has >=3 labels, F>=r, n>=p+r. Inequalities (3) hold (no dedicated donors); all other targets are ordinary. Therefore H3 holds.

This provides rectangular examples with unbounded K,w, and residual length ell0 greater than every source length. For example choose ANY odd K>=5 and w=(2v+1)K+1 for integer v>=1; let x be the least integer >=ceil(w/2) congruent to (K+1)/2 modulo K. Then x<=w, 4-8wx divisible by K, w even makes B odd while A is even. Here x>=1.5K, hence ell0>m+1: the old global-span marker condition for this full graph is impossible at its positive receivers. The proof instead uses the local rank d=4 and arbitrary remaining ordinary extent. For K=4 every w>=2, w+4<=s<=2w+2 also gives examples (take x=s-w-1). Then A>B, B=2w+4, E=4s-1, f(1)<E<f(2) and E>L, a negative t=1 family with arbitrarily many full edges. The proof works with K>=4, not just K=4. No claim of nonoverlap from unrelated earlier proofs.

## 5. Status

G45A fully characterizes existence of dedicated no-full graphs with the given scalar gains. G45B/C permit several independent marker channels at the same selected label, several tagged senders per receiver, arbitrary full edges on these senders, and a complementary dedicated pool. G45D gives two analytic families. The all-format construction of such graphs is still unproved; the partial full-source/nonincidence problem for general fractional pools, odd/odd first axes, remaining arbitrary Gale obstructions and unrestricted H3 remain open. All finite modular and integer checks are regressions, not a substitute for the arbitrary-size arguments. No independent referee audit, Lean formalization, or official acceptance is claimed.
