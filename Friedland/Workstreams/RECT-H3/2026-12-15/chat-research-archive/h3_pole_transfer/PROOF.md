# RECT-H3: simultaneous quotient-pole transfer from pure slices to owner rectangles

2026-12-15 JST. Symbolic extension of the preceding `friedland_h3_column_completion_20261215.zip`, Section 7 (independent owner axes and projection-tight theorem). In this continuation the spare pure-complement constraints really do transfer, including a nonzero remainder and multiple owners. This is not a universal H3 proof. The new proof below is independent of the earlier pure two-arm rank theorem; it builds literal tangent factors. Official H3: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 .

## 1. Main theorem

Work over C. A mixed tangent space in dimensions (d,y,z) has p full owners, beta-p additional B-only arms, gamma-p additional C-only arms, and q additional A-only arms. The three arms of a full owner at (a,b,c) are A tensor b tensor c, a tensor B tensor c, a tensor b tensor C. The B-only arm is a tensor B tensor c, and so on. All factors can vary freely except for the prescribed owner incidences. Put

    d=p+D,  p>=1, D>=0, y>=2, z>=3,
    1<=k<=z-2, r>=0,
    B=z-k, m=B-1, ell=p+r,
    q=yk+r, beta=p+D B, gamma=p,
    s=(y-1)(z-1)-yk-(p-1+r) = ym-(z-1)-(p-1+r).

Here B is an integer, NOT the vector space on the second axis (which we denote Y). Assume

    ell <= yk,
    B >= ell + ceil(ell/p).                              (G)

**Theorem (arbitrary simultaneous transfer).** The exact generic codimension of the genuine mixed tangent space is

    [p*s - D*ell]_+ .                                    (1)

In particular it is full at its dimension-count threshold D ell >= p s. The theorem does not require r=0 or p<=y. It permits arbitrary d through D, and arbitrary s in the stated range. The first yk exterior A-probes are supported by Y rows, but the remaining r A-probes and all owner Y factors are freely generic, NOT supported on rows. Note the difference from the previous column-completion theorem: no helper-line capacity condition, and no reliance on a pure two-arm maximal-rank assumption.

The dimension-count lower bound on codimension is exactly (1), by substituting into [dyz-d(p+q)-y beta-z gamma+2p]_+. Each full tangent at a nonzero product has dimension d+y+z-2; the bound also holds at zero factors. We prove a genuine specialization attaining it.

## 2. Independent owner axes and pure donor axes

Split A into p scalar owner axes e_o and D scalar donor axes e'_j. Full owner o has A factor e_o, with (b_o,c_o) freely generic in Y x C. Give the first yk exterior A-probes B factors the y coordinate vectors of Y, exactly k per row i, and C factors an arbitrary basis of a generic k-plane U_i subset C. The r remaining exterior A-probes have freely generic (b,c), shared across all axes.

For donor j choose a B-plane V_j subset C with basis v_{ja}. Its B-only arms have A factors of the form

    e'_j + sum_o mu_{jao} e_o                            (2)

and C factors v_{ja}. The owner full tangents have no donor component in their B or C arms. Write a dual tensor as owner matrices F_o:Y x C -> C and donor matrices G_j:Y x C -> C, one bilinear form for each scalar axis. Temporarily assume V_j intersects every U_i trivially (since dim V_j+k=z, they are complements). Let pi_{ji}:C->V_j be projection along U_i. Define P_{jo}:V_j->V_j diagonal in the basis v_{ja}, eigenvalues mu_{jao} (same basis for all o, independent coefficients). The first yk A-probes force EVERY row of all owner and donor bilinear forms to vanish on its U_i. The B-only arms (2) give

    G_j(e_i,v) = -sum_o F_o(e_i,P_{jo} v)  for v in V_j.

Consequently all donor forms are uniquely solved by

    G_j(e_i,c) = -sum_o F_o(e_i,P_{jo} pi_{ji} c).       (3)

The only additional constraints on these solved donor forms are the ell=p+r freely generic A-probes: the p owner (b_t,c_t) and the r exterior ones, indexed together t=1,...,ell. On a donor j their evaluations, up to a sign, are precisely the ell scalar equations

    T_{jt}(F)=sum_{i,o} b_t[i] F_o(e_i,P_{jo} pi_{ji} c_t)=0. (4)

All owner constraints remain explicit and independent of the donor choice. Thus (3)-(4) are exact, not a first-order approximation. Ordinary B arms in (2) are genuine rank-one fixed pairs; no independently assigned abstract block coefficients are assumed.

## 3. Exact row-test spaces of each owner rectangle

On owner o, its own B-arm kills c_o in every row, its C-arm requires sum_i b_o[i] F_o(e_i,-)=0, and the first yk probes kill U_i in row i. The own A-probe is redundant after these. The other p-1 owner A-probes and r exterior A-probes give p-1+r generic decomposable scalar conditions on the surviving owner matrix. For fixed b_o,c_o and generic U_i, the row spaces of possible row covectors are the annihilators of U_i+<c_o>, independently generic m-planes in the (z-1)-dimensional annihilator of c_o. The b_o[i] are all nonzero. For any row subset I the rank of the C-arm sum on those rows is min(|I|m,z-1): generic m-planes span up to ambient dimension, verified by coordinate subspace witnesses. Thus before other scalar conditions the supported residual dimension is [|I|m-(z-1)]_+.

Rank-one evaluations span the full dual of ANY bilinear form subspace (coordinate products span the tensor product). Independent generic such tests attain min(count,dimension) by sequentially choosing a test nonzero on any nonzero remaining subspace. The p-1+r other probes are genuinely freely generic conditional on this owner and the U_i. Therefore after them the residual supported on I has exact dimension

    [|I|m-(z-1)-(p-1+r)]_+.

These finitely many generic statements hold simultaneously for every owner and row subset: each defines a nonempty Zariski open in the same irreducible space of U bases and owner/exterior pairs. Let E_o denote that owner's residual (direct sum over o prior to donor equations), dimension [s]_+. If s<=0 the entire original mixed space is full with no donor transfer. Assume s>0 below. For J a subset of rows, the space spanned in E_o* by tests F_o(e_i,c) with i in J and arbitrary c in C has dimension

    s - [ (y-|J|)m-(z-1)-(p-1+r)]_+ = min(s,|J|m).     (5)

In particular, any nonnegative row quotas not exceeding m, with sum at most s, can be realized as independent tests by choosing generic C-vectors for the quota slots. To justify this, repeat each row test space according to its quota. Every collection of repeated spaces has span dimension >= its cardinality by (5), so the linear independent representative lemma applies. For completeness: induct on the size of the list; if a proper nonempty tight sublist exists, solve it first and quotient its span, verifying the remaining inequalities by adjoining the tight sublist; if none exists, choose any nonzero representative and quotient its line, leaving all other inequalities valid. The generic independence follows from a nonzero minor. This does not assert that arbitrary fixed choices of C-vectors work.

## 4. An integer allocation with simultaneous owner, donor and row capacities

Let N=min(p s,D ell). We allocate exactly N tests, at most ell on each donor, at most s on each owner, at most ceil(ell/p) for a given donor-owner pair. Enumerate N slots consecutively, donor index floor(n/ell), owner index n mod p, n=0,...,N-1. Each bound holds, including each owner's total ceil(N/p)<=s.

Color these slots by y row indices in such a way that each donor receives at most k slots of one color and each owner at most m slots of one color. This is always possible. Regard slots as edges of a bipartite multigraph donor--owner. Split the incident edges of each vertex into groups of size at most y, replacing the vertex by a clone per group; at most k donor clones (ell<=yk) and at most m owner clones (s<=ym). The resulting bipartite multigraph has maximum degree <=y. It has a proper y-edge-coloring: add isolated dummy vertices to balance the two part sizes, pair degree deficits until it is y-regular, and repeatedly remove a perfect matching by Hall's theorem (each left subset sends y times its size edges into neighbors of degree y). Discard dummies and collapse clones. Each original vertex has at most one edge of each color per clone, proving the quotas. This elementary construction works for repeated donor-owner pairs, even p>y.

For donor j let t_j<=ell be its number of slots and h_{ji}<=k its multiplicity on row i, with sum_i h_{ji}=t_j. The allocation specifies a row i and an owner o for each slot, with possibly repeated row/owner pairs. We will obtain precisely the allocated independent tests (up to invertible output combinations and degeneration). No need for the slot count to equal ell on the last donor.

## 5. A true simultaneous quotient-pole specialization

Fix a donor with t=t_j>0 slots. Pick h_i independent vectors u_{i,l} in each U_i (l=1,...,h_i), one for each slot assigned that row, with joint span Q of dimension t. Generically Q intersects U_i exactly in the span Q_i of these h_i vectors, including Q_i=0 for unselected rows. Existence: first choose all t independent vectors, then choose U_i as generic k-plane containing Q_i; in the quotient C/Q_i the dimension count k-h_i+t-h_i<=z-h_i follows from t<=B-1, so no other intersections occur. Equivalently, for generic U_i and chosen ordered frames within them the same simultaneous open holds. Choose a generic (B-t)-plane V complementary to Q in V_j^0=Q+V. Since dim V_j^0=B, its intersection with each U_i is exactly Q_i (apply generic quotient intersection in C/Q), giving H_i=U_i+V_j^0 codimension h_i. The choice space is irreducible on these full-rank open conditions, using bases of V and frames in U_i as parameters. Different donors have independent such basis variables on common U_i.

For each row i with h_i>0 choose perturbation directions a_{i,l} whose classes form a basis of C/H_i. Deform each slot vector u_{i,l} to u_{i,l}(epsilon)=u_{i,l}+epsilon a_{i,l}, leaving the basis of V fixed. Their span with V is the B-plane V_j(epsilon), complementary to every U_i for generic epsilon!=0. For i with h_i=0, pi_{ji}(epsilon) is regular at zero. For active i, let g_{i,l} be the dual basis on C/H_i, pulled back to C*. Then

    lim_(epsilon->0) epsilon pi_{ji}(epsilon)c
           = sum_l g_{i,l}(c) u_{i,l}.                   (6)

Proof: compute projection by solving the basis of V_j(epsilon) in the quotient C/U_i. Exactly the h_i columns corresponding to Q_i vanish at zero and become epsilon times independent directions modulo H_i/U_i. Dividing these columns by epsilon produces a matrix invertible at zero; its corresponding inverse coordinates at zero are g_{i,l}(c). All other columns are regular. Lifting the projection back to C proves (6), including simultaneous h_i>1. This is simply a rational inverse of the actual quotient matrix, not a formal independent-pole assumption.

### A simultaneously diagonalizable set of true transfer operators

For every slot a=(i,l), choose w'_a in V, and set w_a(epsilon)=u_{i,l}(epsilon)+w'_a. These t vectors together with the fixed V basis form an actual basis of V_j(epsilon) (triangular change of basis). For owner o take P_{jo}(epsilon) to be the projection onto the w_a for slots assigned to o, killing all other w_a and V. All p operators are simultaneously diagonal in this same basis, with eigenvalues 0 or 1. At zero,

    P_{jo}(0)u_{i,l} = w_a(0) if a assigned to o; else 0.

Use this basis for the genuine B-arm C factors v_{ja} in (2), with these eigenvalues. In particular the A factors are literally e'_j+e_o for slot basis vectors of owner o and e'_j for the other vectors. No arbitrary independent operator on the same plane is presumed. Since F_o(e_i,U_i)=0, multiplication of (4) by epsilon and use of (6) gives the limit

    lim epsilon T_{jt}(F)
           = sum_(slots a=(i,l,o)) b_t[i] g_{i,l}(c_t) F_o(e_i,w'_a). (7)

Here t indexing the output runs over ALL ell owner and extra A-probe pairs. The ell-by-t_j coefficient matrix in (7) has full column rank generically: the t_j tensors e_i^* tensor g_{i,l} in Y* tensor C* are independent (for each i the g are independent, and distinct i have disjoint Y coordinates). The evaluations at ell>=t_j genuinely free rank-one pairs have full column rank by the coordinate-evaluation spanning argument. The pairs include actual owner factors, so choose them generically on the common factor parameter space; (7) does not require them independent of their own owner constraints afterward. The nonzero-minor condition for this coefficient matrix is a nonempty open before imposing other generic opens.

### Independence of all allocated tests, even for repeated owner slots

Fix one owner o. In a given donor its assigned slots number at most ceil(ell/p). By (G), the dimension B-t_j of V is at least ceil(ell/p). Jointly varying its generic V basis and the w'_a for this owner's slots can realize any generic tuple of that many independent vectors of C: choose V containing the tuple and complementary to Q. The required genuine intersection conditions with the U_i are nonempty open, so their incidence over tuples is dense. More explicitly V may be parametrized by B-t_j ordered independent vectors; choose the first as many of those vectors as the owner's slot count, and the intersection-open condition on that basis is dense. This gives dominance of the tuple even with Q fixed generically. For different donors these choices are freely independent. Thus for each fixed owner the allocated row tests can be made independent, by (5) and the coloring quotas, on a nonempty open of the common donor choices and w'_a. Simultaneous independence for all owners follows by finite intersection of nonempty opens on the irreducible parameter space (V bases, ordered U frames, w'_a coefficient vectors, quotient perturbation directions and all rank-one pairs). The choice of g_l, via a quotient inverse on a chart, is rational, so its full column rank conditions are likewise open; each was proved nonempty. This step avoids the invalid inference that separately generic operators sharing an eigenbasis are independent. For a single owner, any repeated donor-row slots can use independently varying w'_a because its total slot count at that donor fits in V.

The rows in (7) now span all the N allocated independent tests on direct sum E_o, one block per donor with a full-column-rank coefficient matrix. A nonzero N-minor of the epsilon-scaled equations at zero gives rank>=N at some finite nonzero epsilon (all denominators avoided), and hence at a genuine actual complex factor specialization. For donors with no slots use a generic complementary plane, with P=0; (3) still solves the corresponding forms. The residual dimension is at most p*s-N and the original counting bound forces equality. This proves (1). It also explicitly proves generic nondefectivity in this sector, rather than merely calculating a limit of unrelated subspaces. QED.

## 6. Arithmetic implications for arbitrary owner multiplicity and remainder

For r=0 the gate becomes p<=yk and z-k>=p+1, and (1) is [p(s-D)]_+. Thus in this large arbitrary mixed region the whole gap between the projection-tight boundary and smaller q is filled at its correct budget. The case p>y is permitted whenever these gates hold. For r>0 the gain is ell=p+r per donor, strictly more than p. In particular r may be the genuine remainder q mod y if r<y, not a fictitious dimension multiplier. The gates are sufficient, NOT necessary.

## 7. Original H3 full exact and rounded budget families

As in the prior grid theorem, if alpha=p+q, beta, gamma are multiples of p, split A,Y,C into alpha/p,beta/p,gamma/p equal blocks of dimensions d,y,z, place p owners per grid cell, and use the mixed local result. Each fixed cell receives the exterior arms from disjoint fibers plus its p owners, with all local factors freely realizable on the common supported factor space. A full local minor pulls back to a nonempty Zariski open in that common space; finitely many coexist. The genuine global tangent span contains the supported span on every cell, hence is onto. For an exact local budget d alpha+y beta+z gamma-2p=dyz the global format has S=dyz/p and n=alpha beta gamma/p^2; it is a perfect dimension-count budget. (Here gamma=p.)

Choose arbitrary integers p>=1, t>=1, v>=0, u>=t+2. Put

    k=p t, r=p v, ell=p(1+v), B=p(1+v)u, z=k+B,
    y >= z+p(1+v),  y == 2-p t (mod 1+v),
    s=y(B-1)-z-p(1+v)+2, D=s/(1+v), d=p+D.

The congruence makes D integral because B is a multiple of 1+v. The lower bound on y implies D>= y(B-2)/(1+v)>=y>0. Also ell<=yk, and B>=ell+ceil(ell/p) since p u>=p+1. Thus Theorem 1 applies at D ell=p s, exactly. The local alpha=p(1+yt+v), beta=p(1+D(1+v)u), gamma=p are all multiples of p.

The resulting original sorted dimensions are

    a=z,
    b=d(1+v+yt),
    c=y(1+D(1+v)u),
    n=p(1+v+yt)(1+D(1+v)u).                             (8)

Here z>=4 and b>z since d>=y>=z+p(1+v). Moreover

    c-b=D[y((1+v)u-t)-(1+v)]+y(1-pt)-p(1+v)>0,

because (1+v)u-t>=2, y>=1+v and D>=y, so the RHS >= y(y+1-pt)-p(1+v)>0. We have n>c because p(1+v+yt)>y, and n is EXACTLY abc/(a+b+c-2) by the local budget. Thus c<(a-1)(b-1), giving strict H3. This construction has arbitrary owner multiplicity and a nonzero remainder r whenever v>=1 (r<y by the chosen lower bound). It has unbounded d,y,z and no assumption of even dimensions. The claim is a symbolic infinite family, not a claim each resulting format was previously unsolved.

For every such perfect format, projecting the largest factor from c to c-j, any integer j>=1 with c-j>b and j*ab*(a+b-2)<S*(S-j) preserves the dimension-count ceiling n, since n-ab(c-j)/(S-j) is strictly between 0 and 1. The original genuine full tangent projects onto the smaller one. Thus this also provides the corresponding rounded interval (possibly empty for some choices), using the already proved projection argument. No rounding assumption is used in the local formula (1).

For each full original witness (perfect or rounded) the standard polynomial grid lemma yields the exact official bounded-coordinate version: a nonzero abc-row minor of the actual complex tangent Jacobian has total degree <=2abc, so by successive univariate root bounds it is nonzero somewhere on {0,...,2abc} in each factor variable. Choose these integer factors once, before arbitrary T, and solve the surjective linear system. This is the correct H3 quantifier order. The dimension count is its generic-rank lower bound, not a claim every tensor has ordinary CP rank <=n.

## 8. Limitations, verification and provenance

The theorem removes the helper-line and projection-tight constraints in the stated sector, and genuinely couples all p owner rectangles through spare pure donor conditions. Sections 1--8 use beta=p+D(z-k), gamma=p and gate (G); Section 9 permits unequal donor quotient capacities and arbitrary beta within an interval, and weakens (G) for sufficient spare capacity. Arbitrary numbers of C-only arms, still larger quotient imbalances, and all-format assembly remain open. In particular no proof of unrestricted H3 or formal Lean proof/Left to Solve submission is claimed. The latest prior local column-completion and row-Gale papers were read for context, and the official H3 page and Friedland paper metadata retrieved. This is not an exhaustive fresh audit of the entire research repository or a novelty/priority claim. The new proof uses only elementary rank and linear algebra including a proved edge-coloring and independent representative lemma; no unverified prior maximum-rank theorem is needed.

`check.py` constructs the stated literal mixed tangent matrices over finite fields with actual owner factors, coordinate probes, simultaneous moving C bases and shared eigenvectors, checks both the no-transfer baseline and final ranks, and checks the arithmetic global family. All finite controls supplement, not replace, Sections 1--7.

References: S. Friedland, On the generic and typical ranks of 3-tensors, https://arxiv.org/abs/0805.3777; H. Abo, G. Ottaviani, C. Peterson, Induction for secant varieties of Segre varieties, https://arxiv.org/abs/math/0607191; official H3 link above; prior local `h3_column_completion/PROOF.md`, Sections 7--9, `h3_row_gale/PROOF.md`; earlier paired/multi-slot archives (retained, not used as lemmas here).

## 9. Stronger arbitrary complement-defect and unequal donor theorem

The preceding theorem still used exactly B=z-k B-only arms on every donor. This equality can be removed, and (G) can be weakened if fewer than all spare donor equations are needed.

Keep d=p+D, q=yk+r, gamma=p and s,m,ell as in Section 1, but choose arbitrary integers e_j>=0 for j=1,...,D satisfying

    y e_j <= ell, B_j=B-e_j>=0,
    beta=p+sum_j B_j.

Define the actual spare capacity C_j=ell-y e_j and construction capacity

    T_j=min(C_j, yk, floor(p B_j/(p+1))).

**Theorem 2 (unequal donors).** The generic residual is bounded ABOVE by

    max(0, p*[s]_+ - sum_j T_j).                        (9)

The dimension-count LOWER bound is [p s-sum_j C_j]_+. In particular it is exact whenever these bounds coincide. Fullness follows from p[s]_+<=sum_j T_j. In the original gate (G), EVERY T_j=C_j, since e_j>=0 and y>=2: B_j>=ell+ceil(ell/p)-e_j>=C_j+ceil(C_j/p), and C_j<=ell<=yk. Hence under (G) this is an exact formula for arbitrary integers e_j in [0,floor(ell/y)]:

    codim = [p*s-D*ell+y*sum_j e_j]_+.                   (10)

The aggregate beta can therefore take every integer from p+D(B-floor(ell/y)) to p+D B (with nonnegative B_j; under (G) this is automatic), rather than only the previous single value. No divisibility restriction on beta remains within this interval. If s<=0, the upper bound is zero even outside (G) under the donor admissibility above. We continue to require p independent owner axes and gamma=p; not all mixed profiles.

Proof. Choose N=min(p[s]_+,sum T_j), take donor quotas t_j<=T_j summing N, and enumerate their slots consecutively with owner n mod p. The edge-coloring of Section 4 still applies because each donor has degree <=yk, each owner <=[s]_+<=ym, and each donor-owner pair has at most ceil(t_j/p) slots. Thus B_j>=t_j+ceil(t_j/p), so whenever t_j>0 its helper complement V of dimension B_j-t_j has sufficient size for simultaneous generic w'_a of any one owner. If no slots, use a generic B_j-plane. The root count and independent test spaces of the owners in Section 3 are unchanged.

For a donor j, replace its old plane by a B_j-plane V_j^0 with the same Q subset and generic complement V, as in Section 5. Its intersection with each U_i is exactly Q_i of dimension h_i, since now its dimension is even smaller. The space H_i=U_i+V_j^0 has codimension e_j+h_i. For each row choose h_i perturbation vectors a_{i,l} and e_j completion vectors L_{ia}, whose union is a basis modulo H_i. This choice is free per row. For the perturbed plane V_j(epsilon), for generic nonzero epsilon the decomposition

    C = U_i direct_sum V_j(epsilon) direct_sum span(L_{ia})

holds. Let pi_{ji}(epsilon) now project onto V_j(epsilon) ALONG U_i+span(L_{ia}), and let lambda_{ia}(epsilon) be the e_j coordinate covectors on the L summand (zero on U_i and V_j(epsilon)). The same scaled quotient-basis argument gives the pole formula (6), with g_{i,l} the duals of a_{i,l} modulo H_i+span L. The lambda are REGULAR at zero: they are rows of the inverse of the scaled quotient matrix corresponding to the unscaled L columns. Their limits are the coordinate duals of L modulo H_i+span a_{i,l}. Thus the combined h_i+e_j covectors g and lambda(0) are a basis of H_i's annihilator. This also covers h_i=0, e_j=0 and B_j=0 (no slots if B_j=0).

All genuine B-arm constraints and first yk A-probes are solved exactly by

    G_j(e_i,c) = -sum_o F_o(e_i,P_{jo} pi_{ji} c)
                         +sum_a x_{jia} lambda_{ia}(epsilon)c.

The same simultaneous diagonal projectors as before give (7) for the first summand. The scalars x are the y e_j truly free donor variables. Multiply the ell extra A-probe equations by epsilon and make the invertible change of variables x' = epsilon x (for nonzero epsilon). At zero the coefficient matrix has columns corresponding to the t_j allocated owner tests with tensors e_i^* tensor g_{i,l}, AND to the y e_j donor free variables with tensors e_i^* tensor lambda_{ia}(0). These are all independent since the g,lambda(0) are independent within each row, and rows are separate. The number t_j+y e_j<=ell. Consequently the ell genuine free rank-one evaluations attain full column rank generically. All generic rank conditions coexist as before; the w'_a choices have exactly the same dominance argument, with B_j-t_j>=ceil(t_j/p). When t_j=0 use the unperturbed plane directly; evaluation of the free donor variables is full column rank, by independent row covectors and ell>=y e_j. There is no pole necessary in that case.

The limiting system kills N independent owner tests and all sum y e_j donor free variables. The nonzero-minor argument at finite epsilon proves this same rank lower bound on genuine mixed tangent matrices, giving (9). Substitution into the original universal dimension count gives the stated lower bound. Since the count differs from the construction only by unused potential capacity, equality follows precisely in the asserted coincidence cases. QED.

### Arbitrary-beta arithmetic form

Given D>=1 and any total deficit E between 0 and D floor(ell/y), distribute E as e_j integers in [0,floor(ell/y)] (elementary bounded composition). Under (G) no choice matters for (10). Thus for the whole integer interval beta=p+D B-E, codim is [p*s-D*ell+yE]_+. This is a simultaneous exact local rank formula in the mixed parameters, not a sequence of finite-dimensional examples. The new main obstruction remains the number and type of A-probe outputs rather than one beta-divisibility constraint.

## 10. New exact original family with a donor count independent of the owner residual

Here is a concrete consequence of the UNEQUAL-donor theorem, not obtainable by imposing its old single beta value and D ell=p s. Take arbitrary p>=1, y>=2 a multiple of p with y>=p, t>=2, and let

    z=2+y t, k=1, r=y-p, ell=y, B=1+y t,
    s0=(y-1)t-1, s=y*s0.

The gate (G) holds because ell=y=yk and B>=y+ceil(y/p). Choose ANY integer D>=max(z,p*s0), with no divisibility condition on D. Let E=D-p*s0, and take exactly E donors with e_j=1 and p*s0 donors with e_j=0. These are allowed because floor(ell/y)=1. Then (10) is exactly zero at the dimension count, since p*s-D*ell+y E=0. Define

    d=p+D, q=2y-p, alpha=2y, gamma=p,
    beta=p+D*y*t+p*s0.

All alpha,beta,gamma are multiples of p, since p|y. The grid gives the original sorted format

    a=2+y t,
    b=(p+D)*(2y/p),
    c=y*(1+s0+D*y*t/p),
    n=2y*(1+s0+D*y*t/p).                               (11)

Here a>=6, b>a as D>=z, and

    c-b=y*(s0-1 + D*(y*t-2)/p)>0

since s0>=1 and y*t>=4. It is a perfect budget by the local count, and n=2c>c gives c<(a-1)(b-1). Indeed (11) has a+b+c-2=ab/2 (equivalent to exact n=2c), so c=(a-2)(b-2)/2. These families are nontrivial infinite diagonal-ratio sectors; the identity n=2c also explains why some may already be covered by earlier width-two/ratio methods. We make no novelty claim for the individual original formats. The significance is the new *local* arithmetic flexibility: D is genuinely arbitrary above a bound, and the aggregate number of B-only arms adjusts exactly via E, rather than requiring the unique D=s/(1+r/p). For y>p the remainder r=y-p is positive. The projection interval of Section 7 applies again. Verification `extra_family.log` checks this arithmetic for unbounded sampled D, including D with no relation to p.
