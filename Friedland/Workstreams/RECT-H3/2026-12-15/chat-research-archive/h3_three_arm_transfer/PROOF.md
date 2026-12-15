# RECT-H3: three-arm transfer with arbitrary target capacities and exact cut formula

2026-12-15 JST. Continuation of `friedland_h3_quotient_pole_transfer_20261215.zip` (Sections 2--5 and 9). Main extension: independent receiving axes carrying C-only arms, B-only arms, or no arms, as well as full-owner axes. These are all actual three-direction mixed tangent profiles. Allow unequal donor quotient deficits and heterogeneous target demands, and replace the uniform capacity gate by a finite sorted-cut formula. The theorem is symbolic for arbitrary parameter sizes in its stated domain; it is not an unrestricted proof of original H3.

## 1. Statement and precise profiles

Work over C. Let the ambient dimensions be (d,y,z), with y>=2,z>=3, and choose 1<=k<=z-2, r>=0. Set B=z-k, q=yk+r and ell=p+r. Here p>=0 is the number of full owners. Let I denote a set of receiving scalar A axes, consisting of:

* p owner axes, each carrying exactly one full owner;
* any number of additional scalar axes a carrying b_a B-only arms and h_a C-only arms, with 0<=b_a<=B, 0<=h_a<=y and b_a*h_a=0. An empty axis is allowed. (The non-overlap condition is to avoid losing expected rank, rather than a claim that it is necessary in every mixed problem.)

Let D>=0 be the number of donor scalar axes, d=|I|+D>=1. Donor j carries B_j=B-e_j B-only arms, where 0<=e_j<=B and y e_j<=ell. Donors carry no C-only arms or full owners. In total the mixed tangent space has

    alpha=p+q, beta=p+sum_(non-owner a)b_a+sum_j B_j,
    gamma=p+sum_(non-owner a)h_a.

Counts alpha,beta,gamma include the corresponding arms of the p full owners. All q extra A-only arms and all factors of the full owners/ordinary arms are generic except for the genuine owner-incidences; we will construct a specialization.

For each owner receiving axis define

    m_a=B-1,  s_a= y(B-1)-(z-1)-(ell-1).

For each non-owner receiving axis define

    m_a=B-b_a, s_a=y m_a - h_a(z-b_a) - ell.

Put sigma_a=[s_a]_+, S=sum_a sigma_a. The remaining spare equation count at donor j is C_j=ell-y e_j. Choose any integers t_j with

    0<= t_j <= min(C_j,yk,B_j),

and put v_j=B_j-t_j. A donor may use fewer slots than the formal upper bound t_j. Sort sigma in decreasing order sigma_(1)>=...>=sigma_(M), M=|I|. Define

    R(t)=max_{0<=h<=M} [ sum_(a=1)^h sigma_(a) - sum_j min(t_j,h v_j) ].  (1)

The h=0 term is zero. Empty sets and zero capacities are permitted.

**Three-arm transfer theorem.** The exact generic codimension K of the original genuine mixed tangent space satisfies

    [sum_a s_a - sum_j C_j]_+ <= K <= R(t)                 (2)

for every allowed slot bound vector t. In particular the upper bound may be minimized over t. The lower bound is its usual expected dimension count. Whenever the bounds agree, the expected generic rank is proved, not assumed. In particular FULLNESS is proved precisely by this sufficient cut test:

    sum_(a=1)^h sigma_(a) <= sum_j min(t_j,h(B_j-t_j))
                                      for h=1,...,M.     (3)

There are no row-independent-owner constraints such as p<=y. No divisibility restrictions on the individual target capacities or the aggregate beta/gamma besides those explicit in the construction. The theorem also allows p=0. The previous pole-transfer theorem is recovered by taking only owner receivers and using a choice of t and flow satisfying its uniform gate. The new point is the arbitrary receiving-axis types and nonuniform cut capacity, not simply adding a formal max-flow test to a rank conjecture.

A closed simple corollary: if C_j<=yk and B_j>=2 C_j for every donor, take t_j=C_j, so min(t_j,h v_j)=C_j for every h>=1. Then

    K <= [S-sum_j C_j]_+ .                               (4)

If every s_a>=0, this is the exact expected codimension. If some s_a<0, the displayed upper bound is still valid, but local saturation may waste some formal budget. More generally (1) can certify much weaker B_j than 2C_j, and t_j can be varied even if t=C fails.

## 2. Receiving-axis lemma: exact row-subset test rank for all four types

Use independent scalar A axes for all receivers and donors. On a full owner axis its A factor is that axis, with (b,c) free. On a non-owner axis the fixed A factors of its b_a B-only and h_a C-only arms are that axis. Their C or Y factors are freely generic. Give the first yk extra A-probes coordinate Y factors, exactly k per row, and a basis of a generic k-plane U_i in C as C factors. The remaining r extra A probes are freely generic. Along with all owners' A probes, they give ell free rank-one evaluations on each scalar axis, except that a full owner's own A probe is already redundant on its owner axis. All these factor choices live on one irreducible affine parameter space, restricting to open full-rank basis conditions when necessary.

For a non-owner receiving axis with b=b_a, let W be the span of its b ordinary B-arm C factors (dimension b). After its fixed B arms and coordinate A probes, row i of its dual matrix belongs to (U_i+W)^perp, an m=B-b-dimensional generic subspace of the n=z-b-dimensional space W^perp. Conditional on W, these m-planes are independently generic because the U_i project generically to C/W (k<=z-b). For an owner, do the same with W=<c_o>, n=z-1,m=B-1. For owner C arm use its own free Y factor, and h=1; on non-owner axis the h=h_a C-arm Y factors are free and independent of W and U_i. For any set J of rows, the simultaneous C-arm equations are the map

    direct_sum_(i in J) M_i --> C^h tensor W^perp,
    (f_i) --> sum_i d_i tensor f_i,

where M_i=(U_i+W)^perp and d_i in C^h is the column of h Y factors at row i. This map has generic rank min(|J|m,h n). Proof: take all d_i full-spark (any <=h independent), and choose each M_i supported on m DISTINCT coordinate axes in W^perp, distributing |J|m coordinate incidences cyclically through n axes. Each coordinate receives floor(|J|m/n) or ceil(|J|m/n) incidences. If |J|m<=hn each receives <=h and all input dimensions contribute; otherwise each receives >=h and every output coordinate is filled. Cases m=0 or h=0 trivial. These plane choices are realizable by lifting the U_i to C. Each individual J has a nonzero-minor witness; all rank conditions hold simultaneously by finite intersection of nonempty opens on the common actual factor space.

After these C conditions the residual supported on J has dimension [|J|m-hn]_+. Impose the ell generic rank-one A evaluations (ell-1 for a full owner's own redundant one omitted). Rank-one evaluation tensors span the entire matrix dual, thus any fixed nonzero matrix subspace is reduced by min(number,dimension) independent freely generic evaluations. For an individual axis its relevant other owner probes and all r extra probes are free conditional on the axis's local fixed factors and U_i. Consequently for all row subsets simultaneously the residual on J has exact dimension

    [|J|m_a - H_a]_+,
    H_a=h_a(z-b_a)+ell   (non-owner),
    H_a=(z-1)+ell-1      (owner),

where b=1,h=1 are used only for own full owner in the latter. On all y rows this gives sigma_a=[s_a]_+. If a receiving axis is zero there are no tests to transfer. For any row subset J, the rank in its residual dual of the spaces of all evaluations on those rows is

    sigma_a - [(y-|J|)m_a-H_a]_+ = min(sigma_a,|J|m_a).  (5)

The equality holds also if sigma_a=0. Thus any quotas <=m_a per row summing at most sigma_a admit independent actual C evaluations on the specified rows. Indeed, repeat each row test space by its quota; every sublist satisfies the independent-representative inequality by (5). Elementary proof of that lemma: induct on list length, first solve a proper tight sublist and quotient its span if one exists; otherwise quotient the line of any nonzero representative, preserving all remaining inequalities. Independence of genuine evaluations follows because they span the indicated row test spaces, and a generic tuple then attains the same rank. Again, simultaneous across receivers is an open condition on the same actual parameter space and not an independence assumption on unrelated abstract residual matrices.

For counting, a non-owner with b*h=0 has exactly s_a=y(z-k)-y b-z h-ell in the raw count. The owner raw count is y(z-k)-y-z-ell+2. Summing over all axes (each donor raw count y e_j-ell) gives precisely dyz-d alpha-y beta-z gamma+2p. Hence the lower bound in (2) is rigorous for all factors. If both b,h>0 on an additional single axis, raw count would lose bh relative to this special witness; we do not claim its equality in that case.

## 3. Exact cut formula and row coloring

Make a flow graph with source-->donor j capacity t_j, donor j-->every receiver a capacity v_j=B_j-t_j, receiver a-->sink capacity sigma_a. A cut determined by the set J of receivers on the sink side has the least possible capacity

    sum_(a notin J) sigma_a + sum_j min(t_j,|J| v_j).

To see this, fix the receivers in J, then independently put each donor on either side to pay t_j or |J|v_j. Every cut arises this way or has at least this capacity. At fixed h=|J| the least cut corresponds to the largest h demands. Thus the max integral flow is S-R(t), by max-flow min-cut and integer capacities. Both the cut argument and integrality can alternatively be proved by the elementary augmenting path algorithm (unit augmentations until no path, then reachable nodes give a saturated cut). This establishes the exact best number of slots for these capacities; it is not a claim of the exact tensor rank in every profile.

For any maximal integral flow, donor j actually has t'_j<=t_j assigned slots, each receiver total n_a<=sigma_a, each pair count <=v_j<=B_j-t'_j. View these slots as edges of a bipartite multigraph. Split each original vertex's incident edges into groups of size <=y, obtaining at most k donor clones since t'_j<=yk and at most m_a receiver clones since n_a<=ym_a. Properly y-edge-color the clone graph: add dummy vertices and edges to equalize both parts and make it y-regular, repeatedly remove perfect matchings by Hall's counting condition, discard dummy entries. The colors are the actual row assignments. After collapsing clones we have <=k slots per donor-row and <=m_a slots per receiver-row. No need for quotas uniform across receivers, no need for a restriction on the number of receivers versus y, no need for p>0.

## 4. A literal simultaneous pole transfer with the new targets

We restate the needed specialization to show why having extra C-only arms does not introduce artificial independent coefficients. Each receiving axis F_a has precisely the constraints of Section 2. Pick actual donor B arms with A factors e'_j+sum_a mu_{jla} e_a and C factors a basis of a B_j-plane V_j(epsilon), choosing the mu as eigenvalues of simultaneously diagonal projectors below. These additional arms never alter the owner/other B and C equations that were used in Section 2; their contributions are exact equations coupling G_j to the F_a.

For each donor let t'=t'_j, with h_i assigned slots in row i. Select h_i independent slot vectors u_{i,l} inside U_i. Their joint span Q has dimension t', intersects U_i in precisely these vectors, and together with a general (B_j-t')-plane V forms V_j^0=Q+V. Then V_j^0 intersects U_i in exactly that span, by generic dimension on the quotient C/Q. Existence of these simultaneous open conditions follows by first prescribing the independent slot vectors, extending U_i to generic k-planes around them and then taking generic V; t'<=B_j<=B=z-k ensures the dimension inequalities, including t'=B_j=B. If t'>0 the flow implies B_j-t'>=1 for any assigned receiver, so in fact t'<B_j. For t'=0 use a generic V_j^0 directly. Put H_i=U_i+V_j^0, of codimension e_j+h_i.

Choose h_i perturbation vectors a_{i,l} and e_j completion vectors L_{i,b} whose joint classes form a basis C/H_i. Deform u_{i,l}(epsilon)=u_{i,l}+epsilon a_{i,l}, holding V and the L vectors fixed. For generic nonzero epsilon, C is the direct sum U_i, V_j(epsilon), and span L_{i,b}. Let pi_{ji}(epsilon) project to V_j(epsilon) along the other two, and lambda_{i,b}(epsilon) be the coordinate covectors of the L summand. Solve the genuine quotient matrix in C/U_i: the h_i columns of the chosen slots in U_i are zero at epsilon=0; divide them by epsilon, producing an invertible matrix at zero. Its inverse shows

    epsilon pi_{ji}(epsilon)c -> sum_l g_{i,l}(c) u_{i,l},
    lambda_{i,b}(epsilon) -> lambda^0_{i,b},

where the combined g,lambda^0 are the dual of the a,L quotient basis modulo H_i. In particular they are independent. For inactive rows h_i=0 no pole. This proof identifies actual rational matrix inverses, not independent formal Laurent symbols.

For each slot assigned receiver a choose w'_{i,l} in V and set w_{i,l}(epsilon)=u_{i,l}(epsilon)+w'_{i,l}. The w vectors together with V form the genuine moving basis. Define P_{ja} as the projector diagonal in this same basis, identity on w slots assigned receiver a and zero on all other basis vectors. The actual B-arm A factors are e'_j+e_a on slots of receiver a and e'_j on the remaining V vectors. Thus ordinary B-arm equations and row probe conditions are solved exactly by

    G_j(e_i,c) = -sum_a F_a(e_i,P_{ja}pi_{ji}(epsilon)c)
                       +sum_b x_{jib} lambda_{i,b}(epsilon)c.

The y e_j scalar x variables are genuine unsolved donor variables. Multiply each of the ell extra A-probe equations on this donor by epsilon and change variables x'=epsilon x (valid at finite nonzero epsilon). At the limit the columns of the equation matrix on the assigned receiver tests and donor variables are evaluations of

    e_i* tensor g_{i,l},     e_i* tensor lambda^0_{i,b}

at the ell *actual* owner/r extra probe pairs. These t'_j+y e_j tensors are independent and t'_j+y e_j<=ell. Their generic rank-one evaluation matrix has full column rank, by the spanning argument. The corresponding receiver test at slot (i,l,a) is F_a(e_i,w'_{i,l}) because F_a(e_i,u_{i,l})=0.

For any one receiving axis, the number of its slots in donor j is <=v_j<=B_j-t'_j. Thus its w' tuple can vary generically in C on varying the ordered basis of V: its tuple can be chosen as the first required number of those basis vectors, and the intersection conditions cut out nonempty opens. This is dominance for that receiver's tuples over all its donors independently (other receivers can reuse dimensions of V). By (5) and the row color counts the assigned receiver tests can be independent. These conditions coexist across all receivers and with the full column rank evaluation conditions; all are nonempty Zariski opens in the irreducible common parameter space of U frames, owner/free pairs, target fixed factors, donor frames, quotient perturbations and w' coefficients. Quotient duals are rational on a full-rank chart, so rank conditions there are open. For t'=0 no pole is needed and the ell evals kill its y e_j free variables. Therefore the limit has rank at least (S-R(t))+sum_j y e_j on the receiving residuals and donor variables. A nonzero minor persists to a finite nonzero epsilon; rescaling and variable changes then invertible. This is a specialization of literal tangent factors only. The residual dimension is at most R(t) and thus (2) holds. QED.

## 5. Uniform-side sufficient corollary and interpretation

For example, take p owners and g extra receiving axes each carrying one independent C-only arm, no B-only receivers. Their per-axis raw demands are

    s_O = y(B-1)-z+2-ell,
    s_C = yB-z-ell = s_O+y-2.

The cut in (3) uses first the larger C-receiver demands and then owner demands, not a single average. This correctly handles unequal residual dimensions; forcing each receiver to receive the same number of slots can waste rank. If all s>=0, beta=p+sum B_j, gamma=p+g, and B_j>=2 C_j, C_j<=yk, the exact mixed generic codimension is

    [p*s_O + g*s_C - sum_j C_j]_+.

All integers g, p, y, z, k, r can vary in their domains; g is no longer forced to zero. Even unowned B-only axes may be included via their own s_a. For arbitrary t, the theorem gives the cut deficit (1) rather than pretending that every expected dimension count automatically ensures sufficient transfer.

## 6. Original H3 family with all three grid split counts >1

Choose arbitrary integers p>=1,h>=1,t>=1,u>=t+2. Use

    k=p t, r=0, ell=p, B=p u, z=p(t+u), g=p h,
    y >= (1+h)(z+p+2),
    s_O=y(B-1)-z+2-p, s_C=s_O+y-2,
    D=(1+h)s_O+h(y-2), d=p(1+h)+D.

All D donors have e_j=0, C_j=p. Since u>=3, B>=2p and p<=yk. Here s_O>=y, D>=(1+h)y, and the exact budget p s_O+g s_C= D p holds, so the closed corollary proves fullness at exact local counts

    alpha=p(1+yt), beta=p(1+D u), gamma=p(1+h).

All are divisible by p. Use the actual three-axis uniform grid: split original dimensions into alpha/p, beta/p, gamma/p equal blocks of local dimensions d,y,z, respectively, and place p owners in each cell. At a fixed cell, conditions received from all three axis fibers are the prescribed independent exterior arms of that cell, and it has its p actual owners. A full-rank local minor is a nonempty open on the common supported-factor parameter space because all its contributing labels lie in disjoint fibers except for its own owners. All finitely many cells' opens meet. Global tangent spaces contain each supported full local tensor space, so global span is onto. The global dimensions (sorted) and count are

    a=z(1+h), b=d(1+yt), c=y(1+D u),
    n=p(1+yt)(1+D u)(1+h).                              (6)

The lower bound on y implies b>a. Also

    c-b = D[y(u-t)-1]+y-p(1+h)(1+yt)>0:

use D>=(1+h)y, u-t>=2, y>=z+p+2>=pt+2 to bound by (1+h)[2y^2-y-p(1+yt)]+y>0. The first dimension is at least 8, and exact local budget gives n=abc/(a+b+c-2), S_global=dyz/p. Since n/c=p(1+yt)(1+h)/y>1, c<(a-1)(b-1). Thus (6) is a perfect strict H3 family with all three nontrivial grid splits and arbitrary owner multiplicity. This is a direct application of true extra C arms, not a relabeling of the gamma=p restriction. We do not claim these individual original formats were not already provable by other methods.

For any such perfect format the previous projection lemma supplies all integers j>=1 with c-j>b and j ab(a+b-2)<S_global(S_global-j): projection of the full tangent onto (a,b,c-j) is onto and the new dimension-count ceiling remains n. This provides genuinely rounded original families when the interval is nonempty. The same exact bounded-coordinate lemma as in prior work applies: a nonzero abc-row minor of the actual complex tangent matrix has total degree <=2abc, hence it does not vanish on the full product grid of 0,...,2abc by successive univariate root bounds. For projected cases use the smaller dimension product. This gives coefficient vectors of the official bounded kind before arbitrary target T; the conclusion is tangent surjectivity, not a claim every tensor has ordinary CP rank n.

## 7. A real limitation of general mixed dimension counting

One cannot replace all mixed-profile gates by the ordinary total dimension inequality without proof. For example p=0,d=1,y,z>=2,q=0, beta=b in [1,z], gamma=h in [1,y]. B-only arms fill Y tensor a b-dimensional C subspace, while C-only arms fill an h-dimensional Y subspace tensor C; their intersection has dimension bh. Exact codimension is (y-h)(z-b), not [yz-yb-zh]_+. This is an elementary obstruction whenever both b,h nonzero and neither axis is fully spanned. The restriction b_a h_a=0 on a non-owner scalar receiver avoids precisely this loss in the stated specialization. It is not a counterexample to strict original H3 (its d=1). Outside our cut gates there may be other genuine deformations; failure of a sufficient gate is not a rank deficit certificate. Other known original defects (e.g. the 3x3x3 rank-four defect) also preclude an unrestricted mixed theorem with no format exclusions.

Still open: arbitrary mixed profiles not admitting this axis allocation/flow, simultaneous use of all counts in arbitrary H3 without a supported-grid alignment, and a Lean proof. This theorem proves a substantial symbolic sector with all three exterior types, but it is not the universal target. No exhaustive fresh historical or GitHub audit, no priority claim or upstream submission.

References: official H3 https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 (retrieved); S. Friedland, On the generic and typical ranks of 3-tensors, https://arxiv.org/abs/0805.3777; H. Abo, G. Ottaviani, C. Peterson, Induction for secant varieties of Segre varieties, https://arxiv.org/abs/math/0607191 (retrieved metadata); prior local `h3_pole_transfer/PROOF.md`, `h3_column_completion/PROOF.md`, `h3_row_gale/PROOF.md`. The earlier quotient-pole proof is recast with actual new receiving-axis conditions and a proved max-flow cut formula above; no assumed pure two-arm maximal-rank lemma is needed.

## 8. Closed arbitrary-beta/gamma packing theorem (no prescribed donor decomposition or flow search)

The cut theorem requires some axis assignment. The following closed corollary removes the need to specify it, and proves exact generic rank (not just a sufficient full case) for a broad sector of ordinary input counts (d,y,z;p,alpha,beta,gamma).

Let p>=0, d>=p, alpha,beta,gamma>=p, q=alpha-p. Choose any k between 1 and z-2 with r=q-yk>=0, B=z-k, ell=p+r. Suppose:

    ell<=yk, B>=2 ell,
    if p>0, y(B-1)-z+2-ell>=0.

Define the capacity of one C-receiving axis

    H=floor((yB-ell)/z).

H>=0, H<=y. If gamma=p put G=0. Otherwise require H>=1 and put G=ceil((gamma-p)/H). Require the two integer inequalities

    G <= d-p,
    beta-p <= (d-p-G) B.                                (7)

**Closed packing theorem.** Under these explicit assumptions, the exact generic codimension is

    [dyz-d alpha-y beta-z gamma+2p]_+.                   (8)

No divisibility condition on beta or gamma, and no particular choice of donor sizes, is required. This corollary handles both subabundant and superabundant dimension budgets and permits all nonnegative p within the given conditions. The first part may be tried for any k, typically k=floor(q/y) when 1<=k<=z-2; any of the six axis permutations is also allowed. It is a sufficient sector, not asserted to contain every H3 one-owner cell.

Proof. Reserve p owner axes. Distribute gamma-p C-only arms among G receiving axes with at most H per axis in any bounded integer distribution; these pure C receiving axes have s_a=yB-z h_a-ell>=0. There are L=d-p-G remaining axes. Distribute beta-p B-only arms among them as integers b in [0,B], possible by (7). For each such axis define e=B-b. If y e<=ell, classify it as a donor with B_j=b, e_j=e. If y e>ell, classify it as a B-only receiving axis with b_a=b,h_a=0. In the latter case its raw residual s_a=y e-ell>0. The owner raw residuals are nonnegative by assumption. For every donor C_j=ell-y e_j<=ell<=yk, and B_j=B-e_j>=2ell-e_j>=2(ell-y e_j)=2 C_j. Thus the closed corollary (4) applies with ALL receiving demands nonnegative. It equals the universal lower bound (2), giving (8). This uses no arithmetic residue or integrality of donor capacities except the bounded packing and automatically deals with a donor whose spare count is zero. QED.

This is an actual arbitrary-integer mixed rank theorem stated directly in terms of alpha,beta,gamma, rather than a new specially chosen family of input values. In particular when p=1 it can be used on the divisor-grid reduction for ANY perfect original H3 format from the prior `h3_grid/PROOF.md` Section 3: if a suitable choice of divisors and orientation satisfies the closed gate (or the more general cut gate), the exact local result proves the entire original format, with no full original Jacobian calculation. This does not prove all such perfect formats admit the gate. Rounded formats may use the supported-cell nonuniform occupancy theorem from that same earlier grid manuscript; (8) is a sufficient local test also for those cells.

## 9. Mixed receiving axes: recover the overlap by a second actual deformation

Section 1 avoided any simultaneous B-only and C-only arms on the same non-owner scalar axis. This section removes that restriction in an additional sector. The ordinary scalar specialization loses b_a h_a dimensions through cross-intersections; we recover these as genuine equations on the donors by tilting actual C-arm A factors.

Allow non-owner receivers to carry simultaneous 0<=b_a<=B and 0<=h_a<=y, including b_a*h_a>0. The owner axes remain as before. For each mixed receiver (b_a>0,h_a>0), choose a subset of its h_a C-only arms for tilting, and assign every chosen arm to some donor j; **no donor receives two chosen arms from the same receiver**. Thus if every mixed C arm is tilted this requires h_a<=D, but no restriction on different receivers sharing donors. Let L_j be the list of tilted arms arriving at donor j, with weight b_a attached to each arm from receiver a. Set

    w_j=sum_(arms in L_j) b_a,
    C_j^+=ell+w_j-y e_j.

Require C_j^+>=0, and choose actual edge/row allocations exactly as in Sections 3--4, except the available donor output bound is now C_j^+ in place of C_j. The receiving raw dimensions s_a are still the definitions of Section 1, i.e. they count the base scalar specialization with possible overlap. Let N be the number of allocated slots. Write t'_j for the actual slot count and h_{ji} for its row multiplicity, so t'_j<=yk and each donor-receiver pair has at most B_j-t'_j slots as before.

Two alternatives for the extra output rank on each donor:

(A) All arms arriving at that donor have weight 1 (no restriction on the weights of arms tilted to other donors). Then the ell+w_j actual evaluation pairs are jointly freely generic for this coefficient rank, because each has its own independently parameterized Y factor and its source C B-factor, all distinct sources in that donor. Full column rank holds exactly as in Section 4 if t'_j+y e_j<=ell+w_j. No row-packing condition required.

(B) For arbitrary positive weights, assign each tilted arm in L_j a single row index (these are choices only for a coefficient-rank WITNESS, not constraints on its final generic Y vector). Let W_{ji} be the total weight assigned row i. Require

    sum_i min(h_{ji}+e_j, W_{ji}) >= t'_j+y e_j-ell.     (9)

Negative right side causes no restriction. Every donor must satisfy (A) or (B), and the prior flow and coloring conditions. This is a sufficient condition, not asserted necessary. Under these conditions the generic mixed codimension is at most S-N. The universal dimension count lower bound, now accounting for overlap, is

    [sum_a s_a - sum_j(ell-y e_j) - sum_(non-owner a)b_a h_a]_+.

If EVERY mixed C-only arm is tilted, sum_j w_j=sum_a b_a h_a, so this is exactly [sum_a s_a-sum_j C_j^+]_+. In particular, when all s_a>=0 and N=min(S,sum_j C_j^+), we obtain exact expected mixed rank, with full applicability to axes with both types. More generally compare the two bounds. This is a true recovery rather than ignoring the b_a h_a overlap.

### Proof of the new equations

A fixed B-only arm on scalar receiver a with C factor c_{a,l} forces F_a(-,c_{a,l})=0. Instead of keeping a selected C-only arm's A factor e_a, use the actual A factor e_a+delta e'_j, with its original Y factor b_v and donor j specified by the assignment. The C-arm equations are then, for every c in C,

    F_a(b_v,c)+delta G_j(b_v,c)=0.

At c=c_{a,l}, since the fixed B arm annihilates F_a there exactly, for every delta!=0 this is equivalent to the extra donor equation G_j(b_v,c_{a,l})=0. On a fixed complement to the span of the b_a vectors c_{a,l}, keep the C equations unscaled; at delta->0 they give precisely the previous scalar receiver constraints. The unselected C arms keep their old constraints. All B equations, coordinate A probes, owner tangents and additional A probes are unchanged; no full owner C arm is tilted. Consequently the genuine original degenerate family, after these valid equation operations at nonzero delta, has limit exactly the setup of Sections 2--4 with w_j EXTRA donor evaluation equations at the actual pairs (b_v,c_{a,l}). It has the claimed dimensions once the coefficient matrices are full. Use first the pole argument at this delta=0 limiting system, obtaining some finite nonzero epsilon with the required rank; then hold that epsilon fixed and use the nonzero minor at delta=0 to obtain finite nonzero delta. (Thus there is no unjustified exchange of two singular limits.)

### Proof that the structured extra probes have the required rank

The Section 4 coefficient matrix before sampling evaluations is generated by independent row-supported covectors e_i* tensor g_{i,l} and e_i* tensor lambda^0_{i,b}. In each fixed row their span dimension is h_{ji}+e_j. For (A), all the extra evaluation pairs have individually free Y factors and free C factors before imposing common open conditions, because their source receivers are distinct for the donor, and these factors are not owner/free A pairs. They may enter the target residual constraints, but the coefficient rank open and residual independence open can be proved separately and intersected, as before. Thus the ell+w_j pairs have maximal possible rank.

For (B), at a coefficient-rank witness specialize each tilted arm's Y factor to its assigned coordinate row. All its b_a C vectors are free generic vectors, independently parameterized from those of the other sources in this donor. (They remain the actual source B-arm factors, not independent copies per evaluation.) Within row i the corresponding evaluations attain min(h_{ji}+e_j,W_{ji}) independent conditions on the row coefficient-space by the elementary rank-one spanning argument (here C-linear evaluation). Different rows are in direct sum, so add these dimensions. Then the ell unstructured, freely generic owner and r external A-probe pairs reduce any remaining coefficient subspace by up to ell, because rank-one evaluations span its dual. Condition (9) ensures they finish. This is a nonempty full-column-rank open; specialization of the Y factors was only to exhibit it, and the target-rank/transfer-test conditions hold on their own nonempty opens of the same irreducible space with fully generic Y factors. Other donors can share the same source B vectors or other arms from a source; since each individual nonempty open was proved on the shared parameter space, finite intersection again works. For all true factor choices at nonzero epsilon,delta we get rank at least N+sum y e_j on the limiting receiving residual and donor-mode free spaces, giving the asserted codimension. QED.

### Closed weight-one mixed-axis corollary

Let every mixed non-owner receiver have b_a=1, allow arbitrary h_a<=min(y,D), and assign its h_a C arms to distinct donors (possible without any capacity assertion on the donor). Any such assignment gives freely generic extra outputs per donor by (A). If e_j satisfy y e_j<=ell+w_j, and each C_j^+<=yk and B_j>=2 C_j^+, then choose t_j=C_j^+, all flow cuts collapse as in (4). Hence the exact expected formula follows whenever all receiving s_a>=0, without any need to distribute pure C-only versus B-only arms onto disjoint scalar axes. Even outside this closed gate the sorted-cut version remains available with the augmented capacities. In particular all overlap h_a was removed by actual deformation, not merely ignored in the dimension count.

If an extra C-arm on a FULL owner shares c_o with that owner's own A evaluation, the extra coefficient pairs need not be independent as in (A). That extension is not claimed (one would need to treat the repeated factors in the structured rank witness). More general multiple tilted arms from the same source into a donor require a separate shared-factor test. These explicit limits are essential and distinguish the new theorem from a blanket assumption of independence.

## 10. General arbitrary mixed receiving axes including extra arms at owners

The overlap recovery can be taken one step further. Here every target axis may have B-only and C-only arms, and a full-owner axis may additionally have both kinds. We give a single sufficient structured rank test that handles repeated sources/labels; in particular the earlier restriction on owner-sharing is replaced by an explicit condition rather than an independence assertion.

Each receiver a has o_a in {0,1} full owners (sum o_a=p), and TOTAL B,C counts b_a,h_a including the owner if there is one. Require o_a<=b_a<=B, o_a<=h_a<=y. The owner if present supplies its own B vector c_0 and C vector b_0, with one matching A probe; all other B-factor C vectors c_l and C-factor Y vectors b_v are freely generic. The receiving raw demand and row limit are

    m_a=B-b_a,
    s_a=y m_a - h_a(z-b_a) - (ell-o_a), sigma_a=[s_a]_+.

The Section 2 row-subset proof applies verbatim with h_a C arms and ell-o_a free other A pairs. The complete counts are now beta=sum_a b_a+sum_j B_j and gamma=sum_a h_a, alpha=p+q. Original counting lower bound is

    [sum_a s_a - sum_j(ell-y e_j) - sum_a(b_a h_a-o_a)]_+.  (10)

We recover *all* b_a h_a-o_a overlap outputs of each axis as follows. On a non-owner receiver keep all its actual B-only arms fixed and tilt every C-only arm into a chosen donor. On an owner receiver keep its own full B,C arms fixed. Tilt its EXTRA C-only arms into chosen donors with perturbation factor delta. Tilt its EXTRA B-only arms into chosen donors with perturbation factor delta^2. The A factor of every tilted arm is e_a+delta^(degree) e'_j, with degree 1 for C and 2 for B. Assignment choices can repeat the same donor.

The extra donor pair list L_j is:

* for every tilted C arm assigned j, include its Y factor paired with EACH of the b_a C factors among its receiver's B arms (owner B arm included if present);
* for every tilted EXTRA B arm of an owner assigned j, include its C factor paired with that owner's own C-arm Y factor.

Thus |L_j| includes b_a for each extra C-tilt at an owner and 1 for each extra B-tilt at that owner. The total over donors is exactly sum_a(b_a h_a-o_a): for owner axes b(h-1)+(b-1)=bh-1; for non-owner axes b h.

Set C_j^+=ell+|L_j|-y e_j, require nonnegative, and use the same flow capacities and row color constraints as before with C_j^+. The receiving/transfer independence based on row tests (5) and on the V complement is unchanged. Only the coefficient-rank test must account for shared factor labels.

**General structured coefficient gate for each donor.** From the ell original owner/free A-probe pairs move to the structured list every owner pair whose Y or C factor label occurs in L_j. These moved owner pairs (say L0_j in number) and L_j form a list of actual label pairs. The remaining ell-L0_j pairs are freely generic independent of the structured factor labels. Assign one row to every DISTINCT Y label in the structured list, so repeated Y factors always have the SAME assigned row. For each row i let W_{ji} be the number of DISTINCT C labels that occur in that row among these pairs. Repeated occurrences of the same label in a row are counted just once. Require

    sum_i min(h_{ji}+e_j,W_{ji}) + ell-L0_j >= t'_j+y e_j. (11)

Here actual slot multiplicity h_{ji} and t'_j come from the flow and row coloring. This is a sufficient integer test for the true coefficient matrix, not necessarily its exact rank. If no structured pairs, it reduces to the earlier free evaluation condition. If no receiving owner shares structured labels and all extra pairs are genuinely free with different labels, the easier condition (A) of Section 9 applies instead. Multiple tilts from one source are allowed under (11), as their repeated labels are counted accurately.

**General recovery theorem.** With the actual allocations satisfying these conditions donor-by-donor, codimension is <=S-N, lower bounded by (10), hence exact whenever they agree. In particular if all raw receiving s_a>=0 and N=min(S,sum_j C_j^+), the ordinary expected count is attained. All types and extra arm numbers at the receiving axes are now arbitrary within the rank/assignment gates. The split into receiving/donor scalar axes and the first yk coordinate probes remains; this is not a universal result for every mixed input.

Proof of the overlap recovery: on each axis the B-arm equations and C-arm equations at their crossing pair involve the same F_a(b_v,c_l). When an extra C arm is tilted, subtract the B equation from the C equation and divide by delta. If the corresponding B arm is tilted into another donor j', the resulting equation is

    G_j(b_v,c_l) - delta G_{j'}(b_v,c_l)=0,

otherwise just G_j(b_v,c_l)=0. At delta=0 this gives all the asserted C-tilt donor equations. For a tilted extra B arm of an owner, evaluate at its own (unmoved) C-arm Y factor and subtract that fixed owner C equation, then divide by delta^2. This gives exactly G_j(b_0,c_l)=0. The own crossing (b_0,c_0) is the original unavoidable intersection, not an extra constraint. In the same limit retain all raw B/C arms; the crossing equation operations are legal consequences for nonzero delta, so it suffices that the limiting augmented equations have the claimed rank. This argument does not rely on dropping or separately independently assigning the shared original factors. For a non-owner axis B arms all fixed, recovering all b h by C tilts is Section 9. For owner axes the different delta powers are what make the extra B-extra C crossings assignable to the C donor without sacrificing the extra B-owner C crossings. Generic finite delta, not a fixed delta=1, is used.

For coefficient rank, the row-supported covectors on each donor's column list still have dimensions h_{ji}+e_j. At the structured rank witness specialize each DISTINCT Y label to its assigned row. The C labels are freely generic distinct vectors (shared occurrences are the same variable). Within any one row, evaluations at its distinct C labels impose min(h_{ji}+e_j,W_{ji}) independent conditions; simultaneous across rows follows by common nonempty opens in C-factor variables, including when the same C label appears in different rows. The remaining original ell-L0_j A probe pairs genuinely have no shared labels with that structured list and impose independent generic evaluations on the residual coefficient space, hence (11) yields full column rank. The owner receivers' independent-test conditions are nonempty open with these same factors allowed to be generic, so intersect with this coefficient open; no need for the row-specialized witness to preserve target rank itself. The ε-pole construction gives a nonzero minor at some finite ε of the δ=0 limiting system, then a finite nonzero δ gives the actual original mixed tangent. This proves the theorem.

This generalization deals with repeated factors by the actual count of *distinct* labels, and is not a claim that every collection of extra equations is uncorrelated. It may fail to certify profiles where no suitable label-row assignment exists; even if our test fails the actual tensor rank may be maximal. Conversely, original true mixed defects require care with such coincidences.

## 11. Verification and research status

Replay from this directory with Python 3 and NumPy:

    python check.py
    python packing_check.py
    python tilt_check.py
    python owner_tilt_check.py

The scripts calculate actual ordinary and mixed tangent matrix ranks over finite prime fields, not just the predicted cut rank. A full minor modulo a prime witnesses a nonzero integer polynomial, hence a complex nonempty rank-open. Finite checks do not establish a universally quantified theorem; Sections 1--10 give the symbolic arguments. The arithmetic census uses the closed sufficient gate alone and is not a census of all proven or unproven formats in the entire project.

Results: 113 three-arm profiles, 85 closed packing profiles, 73 mixed tilting profiles and 43 full-owner extended tilting profiles. Of these, respectively 44, 35, 43 and 27 have upper bound zero. These may overlap and are not counts of distinct original H3 formats. The last two scripts use a common random nonzero delta (and delta^2 for B tilts); generic parameter selection is essential. An earlier fixed-delta=1 experiment did not always attain the desired rank, so no such fixed numerical choice is asserted. The final replay succeeded with zero retries for both tilted scripts. The checked finite perfect-format region contains 10,956 formats, of which the closed gate independently certifies 1,309, including 471 whose successful local gate uses extra C arms.

Remaining problem: prove that every official strict H3 format, perfect or rounded, has a suitable supported-grid placement or another rank witness. The transfer/packing/tilting gates are sufficient and not known exhaustive. The new symbolic theorems cover arbitrary sizes subject to their explicit assumptions, not arbitrary H3 without those assumptions. No Lean kernel check, upstream submission, exhaustive fresh GitHub or literature audit, or priority claim.
