# Arbitrary actual core, actual D-state cyclic internal transfer and mixed components

Paper-level genuine arbitrary-factor extension of even binary matrix-core mixed-component source f4842bb8c3a516401d6de5f7c0f7038a1b260703566d396ded97ff827fe3b2a4. It does NOT require the base core itself all-rank, or general marked oracle, or fusing factors; only ordinary small-count independence of the actual base core. It permits an extra ACTUAL width D of any integer size≥2 (not fixed binary), and exhibits exact perfect all-rank families with arbitrary global minimum and unbounded factor number. No Lean or numeric rank. Independent audit required.

## 1. Statement

Let X be ANY actual Segre product of finitely many nontrivial physical vector factors, ambient vector P (we write N=P), affine tangent width L+1 (L=sum of widths minus one), and put H=N−L. Adjoin the actual long factor of width C and an actual outer factor of width D≥2. Set full affine tangent width F=C+L+D−1. Choose integers H<t<N, C>t, and define

   h=N−t, k=t−H=L−h≥1, s=k+1,
   S=k+D−1=s+D−2,   M=L+D−2,   g=C−t.

Assume

   s≤h,   M S≤t,   (D−1) ceil(t/g)≤h,
   actual generic core X ordinary tangent independence at M points
       (hence all lower via deletion).

Then the entire LITERAL format X×P(C−1)×P(D−1) has expected affine secant dimension min(rF,DNC) at ordinary rank r=D t. This includes generic mixed-room integer allocations without divisibility assumptions. In particular if t=NC/F is integral and satisfies these gates, the format has expected affine secant dimensions at EVERY ordinary rank by deletion/append from the true perfect rank D t. Nonmultiple adjacent ranks are NOT inferred by this theorem.

No assumption of core X generic rank, upper, or auxiliary mixed-state rank. The core ordinary independence at M is crucial and easily explicit in large genuine Hamming products (§7).

## 2. Base pure labels and actual generic quotient realization

Let W be actual core ambient N-dimensional space. For t generic core pure labels q_i, radial span S_X dim t. Their true affine tangent T_i has dim L+1 and projects onto W/S_X dim h since t>H: the other t−1 generic pure labels span the quotient by own T_i of dimension N−L−1, as pure products span W. Hence T_i∩S_X dimension s=k+1, includes actual q_i.

For any selected set I of n≤M owners, their **whole actual affine tangent spaces are DIRECT** by genuine core ordinary independence at M and deletion. In particular the subspaces T_i∩S_X are DIRECT, dimension n s. This is simpler than the matrix internal supplier (which had to prove directness when ordinary matrix tangent independence already fails at group size). All these ordinary tangent independence and projection opens concern the same actual label tuple.

A general h-codim linear subspace S'⊂W can be realized as span of t=N−h actual pure labels. Here h≤L−1 because k≥1. To check this rather than assume arbitrary generic S': X smooth irreducible projective of dim L, cut by h general hyperplanes of its very ample Segre line bundle O(1,...,1). By classical Bertini, successive general cuts smooth of codim h (all linear systems base-free), hence exact regular-sequence Koszul resolution. On literal product of projective factors of positive dimensions, any O_X(−j,...,−j), j≥1, has zero cohomology in all degrees below L, by per-factor line bundle cohomology and Kunneth (negative twists have only possible top per-factor, else all vanish). Thus for h≤L−1 the negative terms in Koszul resolution of O_Y have possible total cohomology degrees L−r≥L−h≥1; H^0(O_Y)=C so Y connected, smooth hence irreducible. Twist resolution by O_X(1,...,1): only first two terms contribute in total degree zero, namely H^0(O_X(1,...,1))=W* and h constants from O_X^h. Its restriction kernel is exactly the h independent defining forms. Since smooth Y reduced, actual pure Y points span the literal linear subspace S'. Choose actual pure points successively to form a t-vector basis. This verifies the needed genuine generic quotient realization. Standard cohomology and Bertini references as in fcc1... §1b (here simpler base-free); e.g. Stacks §§33.47 https://stacks.math.columbia.edu/tag/0FD4 and 30.8 https://stacks.math.columbia.edu/tag/01XS. No pure-span approximation.

Consequently for a FIXED actual source tuple and fixed direct actual subspaces of W of total dimension≤N, a generic quotient W/S' may realize generic projections of their frames (a generic full-rank linear map W→C^h restricts generically; then choose actual pure spanning labels for its general kernel). This statement is only used when the target tuple is free to vary in a nonempty rank-open witness; all later real shared-label/rate intersections are on actual pure parameter products.

## 3. Exact component packing

Partition t owner indices into g groups (actual last missing directions) of sizes floor(t/g) or ceil(t/g) with exact sum. Each group size m_j≤h/(D−1) by gate. Its signed room for cyclic transfer will be h−S m_j. If all group rooms have the common sign of total gh−S t, take single groups as components, each with n≤m_max≤h≤M owners.

Otherwise let m=floor(t/g). Low rooms β=h−S m∈{1,...,S−1}, high surplus α=S(m+1)−h=S−β. As in binary mixed component source, pack exact balanced packets with β/d0 high and α/d0 low groups, d0=gcd(α,β). If total room nonnegative, pack full packets exhausting high groups as far as possible; any <β/d0 remaining highs matched with ceil(rem·α/β) lows, available by total sign. That remainder component has nonnegative room and at most S−1 groups; extra lows singleton. If total room nonpositive, do symmetric exhausting low groups. Thus every component consists of at most S actual missing directions with one sign common to whole. Mixed component's n owners satisfy n≤S(m+1)≤h+S−1=(L−k)+(k+D−1)−1=L+D−2=M. Empty components allowed only when room nonnegative. Denote actual missing dimension of component c by g_c and #matched owner indices by n_c. They satisfy

   n_c≤M,    (D−1)n_c≤h g_c,
   h g_c−S n_c has same sign as h g−S t.

Also n_c S≤M S≤t<N. Thus all source selected tangent groups and extra ordinary pure labels fit exact dimension capacities used below.

## 4. Literal D-state central configuration and internal kernels

Let physical last vector space Z=C^C have basis e_1,...,e_t,f_1,...,f_g. At each actual outer coordinate state l∈{0,...,D−1}, place t independent-label core owners q_{l,i}⊗v_{l,i}, i=1,...,t, with true q pure in W and

   v_{l,i}=e_i+ζ_{l,i},

where each ζ_{l,i} lies in the actual f-coordinate subspace of its assigned component (same component index for each matched i across states). These are FREE genuine physical vector entries, one set per actual owner, never separate copies for different receiving states. Each state's v_{l,i} are independent (distinct leading e_i). Give the owner actual outer coordinate vector e_l of C^D.

Let S_l=span actual q_{l,i}, dim t. By §2 each owner matrix/core tangent T_{l,i} projects onto W/S_l (dim h). Its full core-including-last own tangent frame has radial q_{l,i}⊗Z plus a complement J_{l,i} of q_{l,i} inside T_{l,i} tensored with v_{l,i}. At the original outer coordinate split, state's own tangent span equals

   S_l⊗Z + W⊗span(v_{l,i}),

since each projected owner tangent surjects across its independent occupied slice. Its own raw kernel has exact dimension tk, with direct basis of genuine internal relations: at each owner i, a in A_{l,i}=J_{l,i}∩S_l (dim k), relation a⊗v_{l,i} minus its actual S_l radial representation Σ_r coeff_r(a)q_{l,r}⊗v_{l,i}. Independence by distinct own J-direction columns, exact span count ensures full kernel.

Each original incoming scalar arm from state m≠l is q_{m,i}⊗v_{m,i}, the physical outer-coordinate replacement. Quotienting by own occupied span of state l identifies its actual missing complement with span f_j, so this scalar projects EXACTLY to

   [q_{m,i}]_{W/S_l} ⊗ (ζ_{m,i}−ζ_{l,i}).

The differences are true relative physical last factors. We require actual independence of all these incoming probes, which is a nonempty open simultaneously by the following witness, separately for each fixed receiving state l and component c. Set its ζ_{l,i}=0 for the witness and other states' ζ free in component f-subspace. The (D−1)n_c pure incoming labels, across different non-receiving states, may be independent in W (generic, counts ≤n_c S≤N). A generic quotient W/S_l can assign their projected vectors generically by §2 actual pure realization. Since (D−1)n_c≤h g_c, choose quotient image basis colors 1,...,h round-robin, each color used ≤g_c times; choose generic actual ζ vectors in that component so any ≤g_c are independent. This yields independent incoming tensors. Thus the required nonempty rank-open is in the SAME full actual label × ζ parameter product. The specialization ζ_l=0 just witnesses it, not imposed simultaneously for multiple l. Finite intersection legitimate. All later opens below are on this same full actual parameter space.

With incoming arms independent, true original local raw kernels are ONLY the tk internal relation families per state, no fictitious incoming kernel. Original cokernel in state l is direct sum across components of its h-dimensional core quotient tensor missing f-subspace (dim h g_c), modulo (D−1)n_c independent actual incoming probes. Dimension per component h g_c−(D−1)n_c. The original local raw total tF has kernel tk and cokernel (C−t)h−(D−1)t; difference coker−kernel =gh−tS. These true ranks follow from the displayed actual tangent frame.

## 5. Actual cyclic outer motion; exact component rank witness

Perform physical outer-axis motions in one cyclic direction across all D states: each owner in state l moves only toward actual state l+1 modulo D, with genuine rates λ_{l,i}. Its own core-including-last tangent columns differentiate to same columns in successor with that rate. All its outer replacement scalar-arm columns (directions e_j,j≠l) are constant under such affine-chart motion. Thus a source INTERNAL kernel relation a∈A_{l,i} differentiates into successor to

   (λ_{l,i} a−D_λ(a))⊗v_{l,i},

up to harmless sign, where D_λ:S_l→S_l weights actual q_{l,r} basis by the rates of this source state. Original kernels only these internal relations, so derivative projected to a given receiving state j comes ONLY from its cyclic predecessor l. Quotienting by occupied last span in j gives

   [λ_{l,i} a−D_λ(a)]_{W/S_j} ⊗(ζ_{l,i}−ζ_{j,i})

modulo actual incoming scalar spans. This remains in the owner's assigned component for every choice of true rates/ζ. Different components and cyclic edges therefore separate by original true kernel/coker spaces.

Fix ONE receiving state j and ONE component c, n=n_c>0. We will show a nonempty rank-open giving projected transfer rank min(n k,h g_c−(D−1)n). At its predecessor l, write I for the n assigned owners. Specialize λ_{l,i}=1 on I, 0 outside. Define actual source subspaces before quotient

   V_i=span(q_{l,i}, a−D_λ(a) : a∈A_{l,i}).

The actual T_{l,i} for i∈I are direct (n≤M). Hence their internal intersections T_i∩S_l direct dim s, including n independent q_i. Projecting modulo Q_I=span(q_i:i∈I), the internal complement A_i families remain direct; D_λ(a)∈Q_I. Thus the V_i are DIRECT dimension s even after the radial-coordinate adjustment. This is a real independent collection of n s actual prequotient frame vectors, with first vector q_i and the k actual derivative vectors.

For each of the other D−2 non-receiving/non-predecessor states, also include the n genuine incoming PURE labels of this component. They may be selected all independent modulo sum V_i since their parameters independent from predecessor's, pure products span W, and total n(s+D−2)=nS≤t<N. Hence the full actual prequotient collection consists of n genuine direct s-dimensional frames from predecessor, and (D−2)n further independent pure single-vector frames, all together direct.

A generic quotient W/S_j of dimension h can now prescribe generic images of these n S independent frame vectors, by §2. To show the COMBINED component rank explicitly, include both all original incoming scalar probes and the k derivative vectors per predecessor owner:

   Σ_{i∈I} π_j(V_i)⊗(ζ_{l,i}−ζ_{j,i})
     + Σ_{m≠l,j} Σ_{i∈I} π_j(q_{m,i})⊗(ζ_{m,i}−ζ_{j,i}).

This has expected rank min(n S,h g_c) on a nonempty actual open. Indeed for this fixed receiving-state witness, set ζ_{j,i}=0, let other ζ_{m,i} vary freely within component. Assign the n S ACTUAL direct prequotient basis vectors round-robin to h coordinate colors, consecutively within each owner frame. Each owner frame has s distinct colors (s≤h) or one color. Prescribe the linear quotient to map these distinct basis vectors to their assigned color coordinates. Surjective quotient can be extended: if total n S≥h all colors already present, otherwise assign further complementary vectors to unused colors. Color counts floor/ceil(n S/h), no owner repeated within a color. Choose generic actual ζ vectors per incoming owner, with any ≤g_c subset independent. Each color contributes independently min(count,g_c), sum min(n S,h g_c) because counts differ by at most one. This is an explicit determinant witness over quotient+ζ variables; hence holds on a generic nonempty open among full-rank quotient maps and actual ζ. Intersect with the open of kernels whose actual pure section spans (§2), and select true target t core pure labels as basis. Thus the witness is physically realizable, not substituting an unrestricted Hom for the true state quotient.

The combined image before incoming projection is exactly the above span (source true relation derivative plus all original incoming arms). Original incoming arms independent by §4. Hence projected derivative rank after modding them is

   min(n S,h g_c)−(D−1)n
     = min(n k, h g_c−(D−1)n).

This is the maximal possible map from n k source internal relations into the actual target component coker. The nonempty rank-open is on the SAME true label × ζ × λ product; using source component rate specialization, target quotient witness and receiver ζ_j=0 separately just proves nonemptiness. In particular no requirement to realize different generic quotients for different directed edges at once: instead intersect the finitely many proven rank opens on SAME actual independent pure tuples per state. Generic tangent, incoming, and all component rank conditions are rational-polynomial rank opens on their constant-rank charts of the irreducible original product, so the intersection is nonempty. This gives all cyclic receiving states' component ranks simultaneously on one actual physical set of owner motions.

## 6. Full expected rank at the specified multiple

By §3 component room h g_c−n_c S is nonnegative for all c when total gh−t S≥0, nonpositive for all when total≤0. In first case each actual cyclic projected derivative consumes all its predecessor internal n_c k kernel, since target capacity h g_c−(D−1)n_c≥n_c k. In second case fills its entire true target coker h g_c−(D−1)n_c. Thus the global projected derivative from the genuine original raw kernel to genuine coker is injective/onto as needed, because every state has one predecessor/successor and all components separate. Apply the elementary actual Schur pivot lemma to the original full ordinary tangent matrix under these genuine physical outer-coordinate owner motions (other core and last vectors remain fixed along this parameter). A nonzero projected first derivative minor gives a nonzero leading minor after eliminating original independent pivot columns. Hence at finite nonzero suitable motion parameter, ordinary tangent rank min(DtF,DNC), and generic by openness. This proves theorem §1.

No assumption that all adjacent ranks are multiples of D: if only one of them is, this theorem settles only that one (unless perfect where deletion/append gives all ranks).

## 7. Explicit unconditional perfect family with arbitrary global minimum and unbounded factor count

Fix ANY integer minimum q≥2 and ANY integer K0≥32. Take base K0 physical factors all of width q. Put L_base=K0(q−1). Choose h to be the smallest power of q with

   h≥L_base+q−2,

and take one more actual core factor A=h−L_base+2≥q. Thus actual core has K0+1 factors, product N=q^{K0} A and L=L_base+A−1=h+1. Set

   t=N−h,     k=1, s=2,
   D=q,       S=q, M=L+q−2,
   g=t q/h,   C=t+g.

All are integers: h power q lies below q²(K0+1)≤q^{K0} for q≥2,K0≥32, so divides q^{K0}, hence N and t. Also h≥q so divisible by q. All actual widths at least q (C huge). Total factor count K0+3, global minimum exactly q. We check actual core lower and numerical gates.

In the genuine coordinate word product of the K0+1 core factors, the radius-two Hamming ball has size

   B2=1+L+Σ_{i<j}(a_i−1)(a_j−1) ≤(L+1)^2,

where a_i are actual core widths. Greedily choosing a center and deleting its radius-two ball supplies at least ceil(N/B2) centers of pairwise distance≥3. Their actual coordinate affine tangent supports (radius-one words) are disjoint, hence ordinary independence at M if N≥M B2, exactly the required actual provider. This elementary code is actual physical support, not a fused-axis or generic mixed theorem.

Quantitatively h<q(L_base+q−2)≤q²(K0+1). Hence L≤2q²(K0+1), M≤3q²(K0+1), B2≤9q^4(K0+1)^2, and M B2≤27q^6(K0+1)^3. For q≥2 and K0≥32,
   q^{K0−5}≥100·27(K0+1)^3,
true at q=2,K0=32 (2^27>2700·33³), and preserved as K0 grows since factor≥2 exceeds the successive cubic growth. Thus N≥q^{K0+1}≥100 M B2. In particular actual lower M proven. Also h≤M and t=N−h≥N/2>M q=M S, since B2≥q. The bounds s≤h and
   (D−1)ceil(t/g)=(q−1)(h/q)<h
hold exactly (h/q integral). We have H=N−L=t−1, so indeed H<t<N and k=1.

Finally true critical equality:
   NC−tF=(C−t)h−t(k+D−1)=g h−tq=0.
So r=D t is the perfect adjacent ordinary rank; the theorem supplies full AND independent ordinary tangent span, and every other rank by deletion/append.

This is an exact infinite family with ANY prescribed minimum q and arbitrarily many actual factors, not merely three/four/five fixed factor chains. For these formats the usual high cubic-product guard does not give the result in general: their total Q=DNC, F≥C, C≥t≥N/2, so Q/F³≤4q/N→0 with K0. We make no blanket novelty statement relative to prior special cases or any claim for nonmultiples of D in nonperfect shapes. The general contribution is the actual D-state internal-kernel cyclic transfer consuming only small-count ordinary base independence, covering mixed component arithmetic rather than a perfect density assumption.
