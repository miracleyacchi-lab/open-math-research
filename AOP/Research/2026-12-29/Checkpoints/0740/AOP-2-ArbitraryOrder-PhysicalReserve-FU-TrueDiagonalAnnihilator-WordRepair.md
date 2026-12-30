# f=u physical reserve edge: true diagonal annihilator and word repair

30 December 2026 JST. PAPER addendum complementary to f=0 graph-cancellation theorem. Exact solution under the same explicit finite C-width gate; no independent generic normal matrices assumed.

## 1. Gate and common actual base

Use notation/hypotheses of `AOP-2-ArbitraryOrder-PhysicalFirstAxisReserve-NonintegralBase-PivotAndActualQuotientRepair.md` (lower actual three-factor all-q at a0,k,c,p0>k fractional, A_base≥0, arbitrary physical extra factors P,H, increase A by u≥1). Consider the other omitted edge

    t0>0, f=floor((t0+ue)/k)=u, t=t0+ue−ku
       =t0−uκ>0.

Assume

    c≥P k t0+p0+2.                               (GU)

Then the SAME target actual all-q theorem holds at r=Pp0, any q true physical external simple radial across all non-B factors times B. Baseline count Q=Q_A+u(c−h)+u, exact per-word residual t.

As in the f=0 source, fix true A′ own/neighbor/external tuple in the common base rank, common evaluation, full pivot and C independence opens. Use actual common x′ and z0 evaluating each base conormal W′_word injectively to U′_word dimension t0. Each word's first k actual own B labels form its basis; every t0-coordinate subset is a genuine pivot by the owner-label permutation argument. Find common z1=z0+v with E_base(x′,z1)=E_base(x′,z0) on EVERY word residual, and with p0 own C vectors plus z0,z1 independent in every word: v chosen in common linear evaluation kernel, dimension ≥c−P k t0≥p0+2, avoiding finite union of spans of own C vectors plus z0 of dimension p0+1. This is exactly the true f=0 base-equivalence argument. The choices may be made AFTER the weighted-output rank open below has been intersected with the base opens; it depends only on actual B labels and extra-factor weights, not on z1.

## 2. Preset desired coordinate sets and actual ordinary reserve axes

For each word choose desired S⊂{1,...,k} size t, prescribed across words by a balanced cyclic assignment. Choose mutually disjoint K_i (i=1,...,u), each size κ, disjoint from S. This is possible since t+uκ=t0<k. Their union with S is a valid actual base pivot J of size t0, hence on that word U′'s coordinates in J are independent, all other coordinates are an actual linear graph.

Designate reserve axis e_1 special. For all other reserve axes e_i use the prior private actual C→C^h quotient construction with q_x=c−h external B-full kernel fibers and simple owner groups, leaving the coordinate e-plane U_i that annihilates K_i. Prescribe z0 to last coordinate (z1 can also be prescribed, say zero). These are actual quotient choices on fixed independent own C labels and z0,z1; no disjoint windows. A prospective mixed external label (x′+e_i)⊗B⊗z0 imposes w+v_i=0 on base evaluation w∈U′ and axis normal v_i∈U_i, so eliminates v_i and imposes exactly w's K_i coordinates zero.

## 3. True special diagonal graph with κ actual extra owners

On special e_1 use an onto private quotient F:C→C^h (so again exactly q_x B-full external kernel labels, same as other axes). Choose κ ACTUAL own B labels distinct from the first k labels (possible since p0=k(h−1)+κ, h≥2). We call these extra B labels g_l, not additional physical marks; they are among the same p0 owners. Remaining p0−k−κ=k(h−2) owners split into h−2 full B-spanning groups by actual full spark. Project their C vectors to first h−2 separate basis columns, killing those full columns. Prescribe F(z0)=e_(h−1), F(z1)=e_h.

Let γ=1, and choose an actual diagonal operator D in this word's B* basis with D_b−γ=1 on S∪K_1 and 0 on every other coordinate (other nonzero diagonal differences would also work; use this exact choice). For each of the first k actual B basis owners b, prescribe projected C vector e_h−D_b e_(h−1), yielding genuine conormal relation M1(b)=D_b M0(b) between the two remaining columns. For the κ extra actual owners g_l, prescribe e_h−γ e_(h−1). These impose g_l(M1−γ M0)=0. All C quotient prescriptions are possible since p0+2 actual own C labels plus z0,z1 independent and all h columns attained. F is onto, and q_x actual kernel basis labels supplied.

The true special axis conormal is now exactly

    M1=D M0,     g_l((D−γI)M0)=0 (l=1,...,κ).

Here M0,M1 are evaluations at actual z0,z1. Restrictions of the κ extra g_l to K_1 form an invertible κ×κ matrix: by fullspark the κ extra B labels together with the k−κ first-basis vectors outside K_1 are independent, which is exactly that quotient block rank. Since D−γI nonzero on K_1, the κ constraints on M0 have rank κ, leaving dimension e. No arbitrary endomorphism choice beyond actual prescribed scalar C labels.

Add special mixed external label (x′+e_1)⊗B⊗z0. It gives M0=−w, hence special remaining constraints are g_l((D−γI)w)=0. This is one full B-fiber as counted, not a change of previous external radial count.

## 4. Exact remaining word residual and final actual evaluation

The total u mixed B-full labels, one per reserve axis, solve all reserve primary variables as negatives of base w. Ordinary axes impose w_{K_i}=0 for i≠1. In pivot J, the coordinates S∪K_1 remain arbitrary after these independent (u−1)κ constraints; every coordinate outside J is the exact graph of these. The κ special constraints depend only on S∪K_1 because D−γI supported there, and are independent by the invertible extra-probe K_1 minor just proved. Hence base residual after all u labels has dimension

    t0−(u−1)κ−κ=t.

Equivalently the u mixed B-full fibers impose u k independent scalar constraints on the initial t0+ue residual. This realizes the exact intended baseline count Q_A+u q_x+u=Q.

Choose prospective common actual evaluation with A_*=γ x′+e_1 (only special reserve axis), C_*=z1. Its value is

    γ w + M1 = (γI−D) w.

This uses the SAME base evaluation at z1 as at z0 guaranteed by §1. The map is injective on the residual: zero forces S∪K_1 pivot coordinates zero since diagonal differences nonzero there, and all other K_i already zero, hence w=0 by pivot. Its exact image is the t-plane

    E_out={ y supported on S∪K_1 in the true first-k B dual basis,
             g_l(y)=0 for all κ chosen extra B labels }.     (2)

Indeed on J all S∪K_1 coordinates freely specify the precursor before the κ special equations, with diagonal rescaling invertible on that support, and those equations are exactly g_l(y)=0. Thus (2) is INDEPENDENT OF the base residual graph. We need not falsely make it coordinate. Its only dependence is on the actual B basis and the selected κ extra owner B vectors.

## 5. Actual weighted cross-word rank on these constrained output planes

Predetermine balanced S_word of size t across words, and K_i disjoint choices as above. On the actual own B variables, the t-plane (2) is rationally parametrized as a graph over its S coordinates by the invertible κ extra-probe minor on K_1. For q′ additional external fibers, the maximal rank of the linear weighted map from these actual planes with q′ independently variable pure extra-factor labels is a nonempty OPEN condition on that B tuple and genuine extra-factor label variables (on the open where the pivot minors invertible).

Witness its nonemptiness by aligning the first k B bases of all words to the standard physical basis, and choosing the κ extra B owners in each word to be the coordinate vectors at that word's K_1. These repeated basis values are allowed for this isolated rank witness; they satisfy the required K_1 minor, though need not be fullspark or satisfy base rank. Then (2) becomes precisely the coordinate S plane. As before, for each global B coordinate its collection of words is balanced floor/ceil(Pt/k), true pure extra-factor tensors projected to any such subset span, giving generic rank min(kq′,Pt) in common actual weight variables.

The nonzero-minor assertion therefore holds on a nonempty open of the SAME irreducible actual owner B and extra-label product, and intersects the base rank/pivot/full-spark and C independence opens (with all other labels variable). Choose an actual tuple there before making the actual common-kernel z1 choice and private F prescriptions. The full construction of §§1–4 works for this chosen tuple; no incompatible coordinate-special B witness is forced to have the base rank. The q′ actual extra fibers now use common (A_*,C_*) and those chosen genuine pure extra-factor labels. Their rank contribution is min(kq′,Pt), exactly matching count from per-word codim t. For q=P Q+q′ this gives true maximal generic mixed rank; true independent baseline allows deletion for every smaller q.

Thus the opposite f=u extreme is proved under (GU); together with the f=0 addendum and prior interior/pure-integral theorem it gives all u≥1 in both-residue extreme or interior whenever their explicit gates hold. Width condition (GU) is only sufficient; no inference when it fails. No arbitrary p0 or full AOP, no Lean/H3 changes.