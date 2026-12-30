# Physical reserve extreme edges: restricted kernel and boxwise width reduction

30 December 2026 JST. PAPER addendum to the actual f=0 and f=u graph repairs. Sharpens sufficient C-width gates, permits actual rectangular coordinate-box grouping, and records exact partial ranks even outside these gates.

Use notation and all lower local assumptions of `AOP-2-ArbitraryOrder-PhysicalFirstAxisReserve-NonintegralBase-PivotAndActualQuotientRepair.md`. Thus true lower three-factor mixed all-q, p0>k fractional, A_base≥0, c≥p0+1, p0 owner marks in each pure extra-coordinate word, u≥1 physical first-axis increase, t0=A_base mod k, f=floor((t0+ue)/k), t=t0+ue−kf. The two extremes considered have t0,t>0 and f=0 or f=u. Rank target remains true all-q at r=Pp0, exact baseline per-word Q=Q_A+u(c−h)+f.

## 1. Restrict the common C evaluation kernel to actual required output equations

### f=0

In the prior f=0 source, chosen high set S in each word has size t=t0+ue<k, pivot J⊂S size t0, and disjoint coordinate reserve e-planes partition S\J. Keep exactly the same true special-axis graph construction M1=D M0+w_1, D=0 on J and 1 outside J∪E_1, and one mixed B-full label at common (x′+e_1,z0) giving M0=−E_0(T), E_0(T)=T(x′,B,z0) in base evaluation.

We do NOT need equality of E_1(T)=T(x′,B,z1) and E_0(T) on all B coordinates. It suffices their restrictions agree on the k−t coordinates outside S, for all T in that word's base W′ (dim t0). This is because final evaluation is E_1(T)−D E_0(T)+Σ_i w_i, so outside S exactly E_1−E_0, and within S all reserve variables as before. On J its value is E_1(T)|J; the pivot iso of E_0(T)|J persists for z1 sufficiently close to z0.

Thus for a set of M words being handled together, impose on v=z1−z0 ONLY the homogeneous linear equations E_v(T)|S^c=0 (in each word's actual first-k B basis, for all T∈W′ of that word). Codim at most M t0(k−t). If

    c≥M t0(k−t)+p0+2,                             (F0sharp)

the kernel dimension ≥p0+2 lets us choose v outside the finite union of each actual p0 owner C span plus z0. Replace v by a sufficiently small nonzero scalar multiple: independence of own C vectors+z0+z1 holds, and the finitely many required J pivot minors stay nonzero (true polynomials/rational on fixed base spaces, nonzero at v=0). Choose each private reserve quotient projection of z0,z1 as in original proof. Final eval is supported exactly S and injective: J pivot first kills T, then disjoint E_i reserve variables zero. Thus same exact coordinate t-plane output, with the weaker width gate. No equality on other coordinates asserted.

### f=u

In the prior f=u source choose S size t=t0−uκ, disjoint K_i size κ, pivot J=S∪all K_i. After the u proposed mixed rows at common (x′+e_i,z0), the base residual W″⊂W′ of dim t is already determined by E_0(T)_{K_i}=0 for i≠1 and the κ equations G(D−γI)E_0(T)=0 supported on S∪K_1. These equations and rank are on the fixed actual base tuple and prescribed scalar/extra-owner labels, independent of the choice z1; the private reserve quotients will realize exactly them after z1 chosen.

We do NOT require full equality E_1(T)=E_0(T) on W′. It suffices for T∈W″ to impose equality on all outside S∪K_1 coordinates (k−t−κ of them) and on the κ actual extra B-label evaluations g_l. Then final true evaluation γ E_1(T)−D E_0(T) differs from (γI−D)E_0(T) by a covector vanishing outside S∪K_1 and on the actual g_l. Hence image remains in the EXACT t-plane E_out (supported S∪K_1 and annihilated by g_l) used in prior weighted rank witness; at z1=z0 this evaluation is already injective by true base pivot elimination. It stays injective for sufficiently small v.

Consequently choose v=z1−z0 from the common homogeneous linear kernel of these equations on W″ in each of M words. Codim at most M t(k−t). If

    c≥M t(k−t)+p0+2,                              (FUsharp)

dimension ≥p0+2, avoid all word owner C spans+z0 as above, then use small nonzero v to preserve injectivity while making the p0+2 physical vectors independent. Prescribe the private special F:C→C^h on actual owner labels,z0,z1, yielding original true M1=D M0, κ diagonal-annihilator equations; ordinary reserve axes as before. The resulting image is exactly E_out by support, annihilation and injectivity. No claim of generic independent base graph or exact equality elsewhere.

Taking M=P proves both previous extreme results with respectively (F0sharp) or (FUsharp), weakening their original c≥P k t0+p0+2 gate. All other exact counts and constructive physical proofs are unchanged.

## 2. Actual rectangular boxes of extra-coordinate words

We may use these kernel choices separately on smaller collections of words, provided the external repair labels physically occupy just those collections. Partition the full coordinate word grid of the extra D_j factors into rectangular boxes G_s=∏_j I_{s,j}, where each I_{s,j} is an actual subset of coordinate basis indices. Boxes disjoint cover the word set. Let M_s=|G_s|=∏_j |I_{s,j}|. Assume k divides M_s t for all but AT MOST ONE box.

In every box prescribe the desired sets S_v by a balanced cyclic assignment among its words (size t each, floor/ceil(M_s t/k) occurrences per B coordinate). For the f=0 proof use the corresponding pivot J⊂S; for the f=u proof use S plus its mutually disjoint κ complement sets as before. Impose the restricted kernel equations of §1 ONLY across the words of that box. Choose a separate z1_s for that box, avoiding its actual own spans+z0. Gate c≥p0+2+max_s M_s t0(k−t) for f=0 or c≥p0+2+max_s M_s t(k−t) for f=u is sufficient. Each word's private quotient(s) use its own box's z1_s, and mixed baseline rows still use common z0. No baseline counts change.

For q′ additional actual B-full external labels after baseline, allocate integer q′_s to each box. Within G_s use shared A_* as in original repair and C=z1_s, and choose the pure D_j factors in the actual coordinate span of I_{s,j}. Such labels are genuinely pure in every original factor and have support only on their box; for any subset of its words, corresponding pure coordinate words span its coordinate subspace. Hence the weighted rank proof applies WITHIN EACH box: nonempty minor open on actual B basis (and extra owners for f=u output annihilator), and actual pure label variables in that box. At aligned physical bases (and coordinate extra labels in f=u) the rank is Σ_b min(q′_s,n_{s,b})=min(kq′_s,M_s t). All box weighted opens intersect the actual base opens BEFORE choosing any z1_s/private maps; these opens are on the same actual owner-label product with independent external repair labels in their chosen physical coordinate scopes. Their witnesses do not have to satisfy the base rank.

Because the boxes are disjoint, their repair maps form a true direct sum. Since all but at most one M_s t/k are integers,

    Σ_s floor(M_s t/k)=floor(Pt/k),
    Σ_s ceil(M_s t/k)=ceil(Pt/k).

For q′≤floor(Pt/k), choose q′_s≤floor for each, total q′; all independent. For q′≥ceil(Pt/k) choose q′_s≥ceil for each, total q′; all span. These exhaust integers q′, now giving all q beyond baseline as before; smaller q by deleting baseline external labels. This is a true physical partition result, not allowing arbitrary nonrectangular word support on one pure label.

Explicit useful arithmetic: let L=k/gcd(k,t). If L|P, distribute the prime powers of L among the divisors l_j|d_j with ∏ l_j=L. Partition each actual extra coordinate basis into blocks of size l_j, all resulting rectangular product boxes have size L, and k|L t. Thus width gates reduce to c≥p0+2+L t0(k−t) for f=0, or c≥p0+2+L t(k−t) for f=u, INDEPENDENT of how huge P is. For P where this factorization/box criterion fails, use the one whole grid box (one nonintegral allowed). Other partitions permitted exactly as above.

## 3. Partial exact bands without any extreme width gate

Even without these sharpened/box width conditions, under the basic nonintegral-base theorem hypotheses c≥p0+1,A_base≥0, we can prove baseline independence and eventual upper saturation for EVERY u, including both extremes. Keep true base pivot and private C→C^h reserve quotient construction of the original interior proof. At f=0 choose J⊂S (size t0≤t) so n_b=1_S−1_J lies in [0,u]. At f=u choose S⊂J (t<t0) so n_b=u+1_S−1_J lies in [0,u]. Thus valid shared coordinate e-plane allocations. The same true first f-row pivot/nonpivot graph solve still gives exact per-word residual t. The (f+1)-st row still injects residual: zero output kills all pivot variables by full column rank, then nonpivot reserve variables, regardless of whether the image is coordinate S. Therefore q=P Q baseline independent, and adding one extra actual B-full fiber per word fills all words; the latter uses one pure extra-factor coordinate word per added external label and the common final A,C eval. Delete/append external labels to obtain

    true independent mixed rank for q≤P Q,
    true spanning mixed rank for q≥P(Q+1)

(and q≥P Q if t=0). These exact partial ranks require no target-a local theorem. They DO NOT prove intermediate q when t>0; the output arrangement, not individual injection, is the remaining issue outside the full or box gates.

No arbitrary global field or dimension claim, no H3/Lean change.