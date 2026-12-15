# RECT-H3: weighted owner coverage, singleton max-flow and rounded mixed seeds

2026-12-15 JST. Partial paper proof, not unrestricted H3. Exact target:
https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3
This continues the supplied pair-routing and seed-puncture packets, both reread this turn. Unlike the preceding paired construction, the conditions below do not require even b, an exact divisible budget, or independent Z directions for all incoming owners. No claim of priority over the entire historical archive. No Lean proof or submission.

## 1. Definition and literal routing

Let A,B,Z have dimensions a,b,d over C. M(a,b,d;p,R) means that R genuine radial pairs (x_i,y_i) have their Z-arms x_i tensor y_i tensor Z, and p designated owners also have A tensor y_i tensor z_i and x_i tensor B tensor z_i, and these span A tensor B tensor Z. The necessary count is dR+p(a+b-2)>=abd. We seek the optimal R=ab-floor(p(a+b-2)/d) when R>=p.

Place n_i owners and q_i exterior probes on coordinate row i of B, with sum n_i=p, sum q_i=R-p, n_i<=d, n_i+q_i<=a. Write K_i=a-n_i-q_i and D_i=d-n_i. At the initial specialization a dual row form F_i on A x Z vanishes on its own n_i Z directions and n_i+q_i A directions; all p owner diagonals F_i(x_l,z_l) vanish by the owner B-arms. For generic own factors, the quotient has dimensions K_i,D_i.

For each source i route at most q_i distinct probes to other rows, e_ij to row j. For n_i>=2 optionally route the whole collision rectangle to one destination sigma(i)!=i. Set chi_ij=1 for that destination and zero otherwise; for n_i<=1 no collision is needed. Move an owner's B factor to e_i+eps^2 tau_l e_sigma(i), distinct tau_l among owners, or leave it at e_i when not routing collisions. Move a routed probe's B factor to e_i+eps e_j. Keep unused probes fixed. In the dual equations subtract the two owner arm equations at (x_l,z_m), divide by eps^2(tau_l-tau_m), and obtain the collision destination cross equation (up to sign). Subtract the source owner's A-arm equation evaluated at a probe x' from that probe's Z-arm equation evaluated at z_l, divide by eps, and obtain F_j(x',z_l)-eps tau_l F_sigma(i)(x',z_l)=0 (second term zero if fixed owners). All these normalized equations are regular at eps=0 and consequences of the genuine equations at all nonzero eps. Thus if the normalized local row systems kill every dual row at eps=0, the augmented full minor persists at finite nonzero eps and the original genuine mixed span is full. For singletons fixed owners suffice and the probe equation after division has no second term.

A local witness at a receiver may specialize projections of other owners/probes freely after fixing independent own vectors. The nonzero local minors define nonempty Zariski opens on the same irreducible space of actual first and third factors, since each individual witness is realized by arbitrary lifts to A,Z. The finite intersection of those opens is nonempty. This justifies simultaneous success without independently chosen artificial matrices.

## 2. Weighted owner coverage theorem

At receiver j with K=K_j>0,D=D_j>0, for every external source i with n_i>0 put

    w_ij = min(K, e_ij+1+(n_i-1)chi_ij).

If subsets S_ij of {1,...,K} exist with cardinalities w_ij such that

    sum_{i!=j, h in S_ij} n_i >= D      for every h=1,...,K,     (W)

then row j has full normalized local rank. Require this for every nontrivial row; zero-sized quotients require no tests. This provides a sufficient criterion for arbitrary a,b,d,p and arbitrary owner/probe profiles, including p>b.

Proof: project to the own A and Z quotients. For a received collision packet prescribe the projected n_i owner A factors and e_ij probe A factors to span precisely the coordinate subspace on S_ij. The diagonals, collision crosses and probe tests then span that coordinate subspace tensor the span of n_i projected owner Z factors. Without a collision, prescribe the e_ij projected probes to span min(e_ij,K) of those coordinate directions, and if another direction is needed prescribe each projected owner A factor equal to that same remaining basis vector. When e_ij>=K all K directions are already available. In either case all the required products with each of the n_i owner Z factors are available. This specialization of projections is permitted even when some are equal. For this local witness choose all external projected owner Z factors on a Vandermonde curve with distinct parameters (any D of them are independent). For a coordinate h, its associated Z factors span the entire D-dimensional quotient by (W); consequently the whole K x D quotient is filled. The same witness proves a nonzero minor, hence generic local fullness. Section 1 produces genuine mixed tangents. QED.

In particular, if all nonzero external n_i equal k and D is divisible by k, (W) follows from sum_i w_ij >= KD/k. Place the w_ij slots consecutively around a cyclic list of K coordinates; there are no repeated slots within a source, and each coordinate is used at least floor(sum_i w_ij/K)>=D/k times. If D not divisible by k the sufficient inequality is sum_i w_ij>=K ceil(D/k). The resulting criterion does not require simultaneous independence of all received Z directions; they can overlap, but each coordinate sees enough independent vectors.

Uniform multiowner flow corollary: let n_i=k>=1 on all b rows, d=k t, t>=2, p=kb. Fix a derangement sigma of b rows, use all k(k-1) collision crosses when k>1, require 1<=K_j<=a-k and K_j>=k. The probe supply at i is q_i=a-k-K_i. Set receiver demand

    h_j = max(0,(t-1)K_j-(b-1)-(k-1)),

and edge capacity K_j-1-(k-1)1_{j=sigma(i)} for i!=j, zero for i=j. An integral flow meeting all h_j proves M at R=ab-sum K_j by (W). This permits arbitrary unequal quotient widths, arbitrary distributions of probes and a rounded budget. It does not assert all such networks are feasible.

## 3. Singleton exact flow criterion

Take 2<=d<=p<=b, one owner on each row i=1,...,p, no owners on the other rows. Write m_i=1_{i<=p}; choose 1<=K_i<=a-m_i. Owner row i has q_i=a-1-K_i, and inactive row j has a-K_j stationary probes. Choose R=ab-sum K_j. Define

    h_j = max(0,(d-m_j)K_j-(p-m_j)).

Construct a bipartite network: source i<=p has supply q_i; receiver j<=b demands h_j; each i!=j has edge cap K_j-1 (no self edge). Then all receiver demands can be met iff every subset J of receiver rows satisfies

    sum_{j in J} h_j <= sum_{i<=p} min(q_i, sum_{j in J, j!=i}(K_j-1)).   (F)

This is the standard max-flow/min-cut condition, obtained by minimizing the cut over the source rows for fixed receiver subset on the sink side. Integer capacities imply integer flow (augmenting path theorem). Route that many probes from i to j. Each incoming singleton supplies effective width 1+e_ij, already including its diagonal. There are p-m_j external owners; thus sum of widths = p-m_j+h_j >= (d-m_j)K_j. The k=1 case of section 2 proves actual M. Conversely, for the prescribed normalized singleton routing, local rank is bounded by sum of min(K_j,1+e_ij); extra probes beyond K_j-1 from one source at one receiver cannot add rank. Hence (F) exactly characterizes feasibility of this normalized architecture at fixed widths. It is NOT a necessary condition for M without this architecture.

A convenient reduced arithmetic gate: let L=a+b-2, mu=L/d, A0=a-2, u=p-d>=0, w_j=K_j-1, W=sum w_j, and assume

    sum K_j <= floor(pL/d),
    raw h_j=(d-m_j)w_j-u >=0,
    2 min_j K_j >= mu,
    all singleton cuts (F) hold.                              (G)

The first inequality means R>=the optimal rounded count. Then (F) follows for ALL J. Proof: supply q_i=A0-w_i. The total demand H=dW-sum_{i<=p}w_i-u b is <= total Q=p A0-sum_{i<=p}w_i, since W<= (p A0+u b)/d. Write W_J=sum_{j in J}w_j. For W_J>=A0, the capacity of the cut on its right is Q, so the cut holds. Otherwise set X=A0-W_J>=0. The difference between the cut capacity and its demand is

    u(W_J+|J|) - sum_{i<=p,i notin J} max(0,w_i-X).

The loss sum is <=max(0,W-A0): indeed if at least one term is positive, sum of the positive w_i minus their count times X is <= sum_{j notin J}w_j-X=W-A0. Also W-A0<=u mu. Hence all cuts with W_J+|J|=sum_{j in J}K_j>=mu hold. For |J|>=2 this follows from (G); the remaining cuts were assumed or are empty. QED. No bound on p,b,d, and only single-receiver checks are needed in (G). Negative raw deficits can still be handled by the exact network (F), but not by this reduced proof.

## 4. Rounded all-active theorem (no flow existence assumption)

Let a>=2 and 2<=d<=p and set b0=p. Put L=a+p-2, mu=L/d, k0=floor(mu). Suppose

    k0(d-1)>=p-1,    ceil(mu)<=a-1.                           (B)

Then M(a,p,d;p,R0) holds unconditionally at

    R0=ap-floor(p(a+p-2)/d).

No divisibility assumption; p,d,a are arbitrary subject to (B).

Proof: choose K_i equal to k0 or k0+1 with total floor(p mu). If mu is integer all are k0. Then K_i>=1 and K_i<=a-1. Raw h_i=(d-1)K_i-(p-1)>=0. Also 2k0>=mu because k0>=1. For singleton {j} with K_j>=mu the cut follows from the loss estimate in section 3 (no need to assume it separately). If K_j=k0<mu, for all i, q_i=a-1-K_i>=a-2-k0. Subtract h_j:

    a-2-k0-h_j = (a+p-3)-d k0 = L-d k0-1 >=0.

Here h_j=(d-1)k0-(p-1). Thus every q_i>=h_j. Also h_j<=(p-1)(K_j-1), since p>=d. Consequently sum_{i!=j}min(q_i,K_j-1)>=(p-1)min(h_j,K_j-1)>=h_j. All singleton cuts hold. Gate (G) proves all cuts; integral max-flow and section 2 prove the claimed seed. QED.

When d divides a+p-2, the theorem recovers the k=1 exact uniform seed of the earlier seed-puncture manuscript. The meaningful new part is the closed general rounded theorem with unequal widths and unrestricted integral routes; it avoids the exact-divisibility gate of the old uniform seed. The general gates (F),(G) also allow inactive owner rows b>p.

## 5. Assembly into H3

Fix a,b,c in official H3 range and n=ceil(abc/(a+b+c-2)). Every certified M(a,b,d;p,R) with R<=n and p<=n applies at R=n by adding exterior arms. Partition n owner labels into blocks of certified types with total retained dimension at least c. For each block use its own Z summand and mark only its own labels. The remaining radial labels in that block are exterior probes; all share the actual radial factors. The nonempty rank opens for these finitely many blocks coexist because the shared factor space and the private third-factor spaces form an irreducible affine space. The blocks fill their direct sum; projecting to dimension c preserves fullness. Unused owner labels can have z=0.

For d=1 an independent direct criterion is R>=p+(a-p)_+(b-p)_+. For generic p owners their first and second spans have dimensions min(a,p),min(b,p); the owner arms kill those two subspaces in the dual. The remaining rectangle has dimension (a-p)_+(b-p)_+. Generic independent rank-one evaluations from the R-p probes fill it exactly when the stated inequality holds.

Example involving genuine rounding: (a,b,c)=(6,7,13), n=23. Three mixed blocks (p,d)=(7,4) have R0=42-floor(77/4)=23 by theorem (B), and one block (2,1) has R=2+4*5=22<=23. The owner counts sum to 23 and dimensions to 13. This proves this original H3 case directly with no growth dependency. It is an illustration of the unrestricted-parameter mixed theorem, not a claim that this format was previously unproved.

As in the previous manuscript, puncturing s<d owners by quotienting their Z span preserves M(a,b,d-s;p-s,R), and one may combine such types. For an exact seed, the earlier two-arm growth theorem may still be used as a retained dependency; for a rounded seed the summed old and new budgets can incur a one-label carry, so no automatic optimal growth is asserted here.

Finally, a full genuine tangent differential has an abc-row nonzero minor with degree at most 2abc (entries bilinear in actual factors). Repeated univariate root bounds give fixed integer factors in {0,...,2abc} with the minor nonzero: in each variable the degree is <=2abc and a nonzero polynomial cannot vanish on the whole product grid. This is the exact quantifier order in official H3 (integer factors first, arbitrary tensor afterwards). It proves the dimension-count generic rank on formats for which the block assembly succeeds.

## 6. Scope

The new weighted coverage theorem and rounded-seed theorem are symbolic, not finite-list statements and do not use the earlier two-arm theorem. They enlarge the available mixed blocks but do not prove that every H3 integer budget has a fitting partition. In particular, highly reduced perfect ratios may require p>b for every exact block; the uniform multiowner network offers some such blocks, not arbitrary ratios. The original H3 is not claimed proved. Supplementary checks in check.py and verification.log use integer flow and literal finite-field tangent matrices (not independent fake Jacobian entries); checks are not the proof.

Sources consulted this turn: official H3 and its listed H1 proved / H2 open reduction, https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; Friedland, https://arxiv.org/abs/0805.3777 ; Abo--Ottaviani--Peterson, https://arxiv.org/abs/math/0607191 ; the supplied friedland_h3_pair_routing_20261215.zip and friedland_h3_seed_puncture_20261215.zip. The official agent.txt endpoint was not accessible in this turn. No complete historical audit or novelty assertion. No Lean verification or GitHub/Left to Solve submission.
