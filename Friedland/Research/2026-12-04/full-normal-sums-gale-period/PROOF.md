# Full normal sums and flexible Gale-period gluing

2026-12-04 JST. Target `Arxiv.0805.3777.isGenericRank_of_le_critical`.
Start ledger blob `4b1d2a7de85e72c4603172153fefa3e1467689be`, ledger source `de4c0efe6f5b15b0994c9d4acdd21c450c700c8e` (source file blob `10df24fcdb1eb7ac3d97c3a6226adbfb7c696128`). Read VERIFICATION.md and RESEARCH_WORKFLOW.md, the previous global-path-reduction and balanced-boundary-kronecker ledger entries, and the actual earlier proofs universal-rectangular-batches, normal-line-boundary and pencil-seed-rank. The last two are used only to extend the normal-sum formula outside the main range. No official checker was run, and no Lean certification or literature priority is claimed. The original conjecture remains open.

## 1. Statements

Work over C, let 4<=a<=b, S=a+b-2, and let 3<=r<=ab-S, d=ab-r, h=d-S. Choose r generic pairs (x_i,y_i) in A times B. Define

    V = {H in A* tensor B*: H(x_i,y_i)=0 for every i},
    N_i = {H in V: H(x_i,-)=0, H(-,y_i)=0}.

The generic dimensions are d and h respectively: coordinate product evaluations witness independence both in the entire matrix space and in the quotient by any one marked pair's row and column. The main new normal-sum theorem is

    dim sum_(i in I) N_i = min(|I| h,d),          (1)

for every subset I, under 2<=h<=b-2. It concerns the entire matrices N_i, not merely their evaluations at a common direction.

In the same range put gamma=gcd(d,h), v=h/gamma, n=d/gamma. In addition to n<=b, impose the following sufficient condition:

    a-4 >= E_max,
    E_max = 0                 if d mod h = 0,
            s                 if s=d mod h = h-gamma >0,
            h+s               otherwise.          (2)

In particular a-4>=2(h-gamma) suffices. Then for n selected labels there exists a v-by-n coefficient matrix Y such that

    direct_sum_i N_i -> V^v,  (M_i) -> (sum_i Y_ji M_i)_j

is an isomorphism. The matrix Y may be chosen to be the explicit zero-one interval support pattern of Section 5. The rank property is a nonempty generic open in the actual rank-one pair factors. There is no fixed upper bound on v, h, or any of a,b,d.

For the original tensor, let 1<=c<=r. If (2), n<=b and 2<=h<=b-2 hold and

    r h <= (r-c)d,                                      (3)

then the r-point tangent span fills A tensor B tensor C. In particular if r=ceil(abc/(a+b+c-2)), the generic rank is r. This sufficient theorem does not cover all original formats; in particular it does not prove unrestricted sparse-path transversality.

## 2. A full-matrix graph representation with independent flexible coordinates

We use the independent-hyperplane idea of universal-rectangular-batches, but keep the entire matrix V rather than just a one-direction evaluation. Put f=h+2, t=b, s_A=a-4. Start with a=4. Let y_i be the t coordinate basis vectors for t distinguished labels. Let beta be the all-ones functional on B and H0=ker beta. Pick a vector g0 with beta(g0)=1. Let F be any f-dimensional subspace of B* containing beta. Choose distinct nodes v_i, and nodes w_i, with distinguished first factors

    x_i=w_i e0+v_i e2+e3.

Use an arbitrary linear map L1:B->H0 whose restriction to H0 has distinct eigenvalues theta_l, none equal to 1. The set of such maps is a nonempty Zariski open in Hom(B,H0); over C the restriction has an eigenbasis z_l. The remaining base marked pairs are:

* t-1 pairs (e1+theta_l e0,z_l);
* t-f pairs (e0,z), with z ranging over a basis of the annihilator of F;
* the one pair (e0+e1,(I-L1)^(-1)g0).

Their total, including distinguished pairs, is 3t-f=(4-1)(t-1)+1-h. For every additional first-factor row e_l, l=4,...,a-1, choose an independent linear map L_l:B->H0 with simple spectrum on H0, and add its t-1 eigenbasis pairs (e_l+theta e0,z). The total pair count is (a-1)(b-1)+1-h=ab-S-h=r, exactly the required number.

Write H_j=H(e_j,-). The scalar pair equations are equivalent to

    R=H0row in F, Q=H2 arbitrary in B*,
    H1=-R L1-R(g0) beta,
    H3(y_j)=-w_j R(y_j)-v_j Q(y_j),
    H_l=-R L_l+c_l beta (l>=4), with c_l arbitrary.

Indeed the eigenbasis equations determine the indicated rows on H0; the mixed pair gives c1=-R(g0), since beta L1=0. The annihilator pairs give R in F, and the distinguished evaluations solve the row3 entries. Conversely these equations imply every pair evaluation. Hence V is linearly identified with V0 direct_sum E where

    V0=F direct_sum B*, dim V0=d0=b+h+2,
    E=C^(s_A), dim V=d0+s_A=d.

At distinguished normal i the equations H(-,y_i)=0 and H(x_i,-)=0 give exactly

    R(y_i)=0, R(g0+L1 y_i)=0,
    Q(y_i)=0,
    Q(y_j)=K_ij R(y_j) (j!=i), K_ij=(w_j-w_i)/(v_i-v_j),
    c_l=R(L_l y_i) (l>=4).                                (4)

The first condition leaves an (h+1)-dimensional space of R. The second is an independently choosable hyperplane at each distinguished label: a linear functional on R's space can be represented by evaluation at a vector of B; adding a multiple of y_i preserves that functional and can set beta=1. The vectors g0+L1 y_i range independently over beta=1 as L1 ranges over Hom(B,H0).

Define T_i inside V0 as the (h+1)-dimensional graph of Q given by (4), before the second hyperplane condition. Thus the base N_i^0 can be any independently selected h-plane in T_i. After these hyperplanes are chosen, each L_l column L_l y_i can realize an arbitrary linear functional R(L_l y_i) on N_i^0, independently for all distinguished labels and all l>=4. This time adjust by a multiple of y_i to obtain beta=0. Consequently N_i in V=V0 direct_sum E can be the graph of any linear map N_i^0->E, independently for all distinguished labels.

These choices are statements about nonempty rank-open conditions, not the assertion that arbitrary linear maps L_l must already have simple spectrum. First exhibit the desired rank in the unrestricted affine space of L_l. Then intersect its nonempty rank-open set with the nonempty simple-spectrum open sets. The same argument applies to L1. This yields actual eigenbasis pairs over C. The coordinate formula proves dim V=d and exact dim N_i=h at selected labels (choose nonzero hyperplane cuts), which are the minimal possible dimensions. Normal bases in a nonzero-pivot chart depend rationally on the original pair factors. Thus nonzero minors of the selected normal matrices persist on nonempty opens in the unrestricted space of r actual pairs. Background normals need not have minimal dimension at the special witness; impose their generic dimensions afterward by intersection of opens. Permuting labels realizes the construction on any prescribed subset of at most b labels.

## 3. Maximum sums of the enlarged graphs, then actual normal sums

For 2<=h<=b-2, f=h+2>=4. For any n<=b selected distinguished labels, specialize F to the span of the indicator functions of a partition of b coordinates into f nonempty groups. Let group l have size m_l and contain n_l selected labels. Choose w_i constant within each group with distinct values across groups, and take generic distinct v_i. A basis vector of T_i consists of the indicator of one target group other than i's own, together with its Q row supported on that same group. The sum map of the n T_i separates into f blocks. In group l it has n-n_l columns and m_l+1 rows: a constant row 1 followed by scaled Cauchy columns (w_l-w_source)/(v_source-v_target).

Every such block has generic rank min(n-n_l,m_l+1). For up to m_l columns the standard Cauchy minors are nonzero. For m_l+1 chosen columns, send one source node to infinity, keeping its w fixed. Its first coordinate remains 1 and its Cauchy entries tend to zero; the other m_l columns have an invertible Cauchy minor. Thus the augmented determinant is not identically zero. Different target groups' minors can hold simultaneously by multiplication in the same nodes. Distinct w on all individual labels are not needed for this witness; the full parameter space permits them to be generic afterward.

For n>=3, take n_l balanced (floor or ceil(n/f)), with m_l initially max(1,n_l). Since f>=4, 2 ceil(n/f)+1<=n for n>=3 (check n=3,4 and use the ceiling bound for n>=5). Hence m_l+1<=n-n_l for every group. The initial sum of m_l is max(n,f)<=b. Distribute the remaining b-max(n,f) target coordinates among unsaturated groups, increasing rank by one per coordinate until all source columns are saturated; any further coordinates can go anywhere. The resulting sum of ranks is min((f-1)n,b+f)=min((h+1)n,d0). For n=1 the graph has rank h+1. For n=2 use different groups for the two labels; the two occupied groups have rank 1, the others rank 2, giving 2(h+1), which is <=d0 because b>=f. Thus for every n<=b we have proved a nonempty open witness for

    dim sum_(i in I) T_i = min((h+1)|I|,d0).              (5)

Each choice of subset may use a different partition; (5) is a rank-minor statement in the same unrestricted affine parameters F (use a basis with first column beta), v,w. Their finite product is nonzero, so all required subset conditions hold simultaneously.

To cut T_i to actual base normals use linear Hall--Rado selection. Recall its elementary proof: for a finite list of subspaces, independent representatives exist iff every sublist's sum has dimension at least its size. Induct on list length. A proper nonempty tight sublist can be solved first, then quotient by its sum and apply the condition to the rest. If no proper nonempty sublist is tight, choose any nonzero representative in the last space and quotient by its line; all remaining sublist inequalities survive. Empty/singleton cases start the induction.

For a fixed n-subset, set M=min(nh,d0), z=nh-M. Use h copies of each T_i, adjoining a common auxiliary z-dimensional direct summand. For any sublist with support I' its size is at most h|I'|; (5) plus z is at least that number. Select nh independent representatives, project away the auxiliary space, and extend their h projections per label if necessary to h-dimensional subspaces of T_i. Their joint rank is at least nh-z=M, and cannot exceed M. These are the independently realizable hyperplanes of Section 2. As rank-open conditions on L1 they coexist with simple spectrum. This proves the base normal sum rank min(nh,d0) for any n<=b. All needed subset witnesses can again coexist (in the full base parameter space F,v,w,L1) by a finite intersection of nonempty opens.

Adding s_A graph coordinates of Section 2 gives an arbitrary linear map from the direct sum of the selected base normals to E. Choose it to be injective on as much as possible of the kernel of the base sum. Therefore the full sum has rank min(nh,d0+s_A)=min(nh,d) for n<=b. For n>b use a b-subset: bh>=d since h>=2 and a<=b. This proves (1) for every subset in the stated small-normal range, without imposing an upper bound on its size relative to a.

### Corollary with the earlier paper theorems: exact sum formula for every h>=0
For two labels the generic intersection is the annihilator of the remaining r-2 scalar pairs in the (a-2) by (b-2) matrix quotient. Generic independence of these projected evaluations (coordinate-pair witness) gives dim(N_i intersect N_j)=[h-S+2]_+. Thus its exact sum dimension is 2h-[h-S+2]_+.
For h=0 all N_i vanish. For h=1 use the previously established normal-line full-span theorem (normal-line-boundary/PROOF.md, section 4, a,b>=4, blob 57eecc2f730534fca99e657b4099f98f3d07a422): full span plus generic label symmetry gives every subset up to d independent and every larger subset spanning. This is a dependency, not an independent reproof. For h>=b-1, use the exact width-two pencil formula for p=3 marks and r-3 dummies (pencil-seed-rank/PROOF.md, section 3, blob 91b1c10c12aea3769eaf8227f7448ac3e47615b2). Set their third factors to (1,0),(0,1),(1,1); any three distinct projective directions are equivalent. The dual space consists of H0,H1 in V with H0 in N_1, H1 in N_2, H0+H1 in N_3. This is isomorphic to the kernel of the sum map of three normals, after a sign change on one component. The pencil corank is [2d-3S]_+=[3h-d]_+, hence the three-normal sum rank is min(3h,d)=d because 2h>=S. Every larger subset spans. Combining with (1) establishes the exact formula min(nh,d) for all n>=3 and h>=0, and for n=1 as well; n=2 has the correction above. This concerns one Gale relation, not arbitrary multiple relations. The h=1 and h>=b-1 extensions use earlier mathematical theorems whose complete geometry remains unformalized.

## 4. Independent control of row quotients

Return to 2<=h<=b-2. Fix a base flexible realization in V0 with the sum property of Section 3 for every needed subset. Fix a group J of f_J exclusive labels (a different notation from f=h+2). Suppose f_J h>=d0 and f_J h<=d. The base sum A_J: direct_sum_(i in J) N_i^0 -> V0 is onto. Let e=d-f_J h, so 0<=e<=s_A. Write Q_J:E->C^e for any surjection and choose any D_J:V0->C^e. We can make the full sum on this group injective with image exactly

    S_J={(x,y) in V0 direct_sum E: Q_J y=D_J x}.          (6)

Indeed dim ker A_J=f_J h-d0=s_A-e. Use the arbitrary graph maps of Section 2 to choose B_J on the whole direct sum, with B_J restricted to ker A_J an isomorphism onto ker Q_J; on a complement choose a lift of D_J A_J under Q_J. Then (A_J,B_J) is injective and its image equals (6), by dimension and the defining equation. No change to the base spaces N_i^0 is necessary. Disjoint exclusive groups can be prescribed independently because their graph-map variables are disjoint distinguished-label columns.

For any other distinguished label, keep its extra graph map zero initially. Its quotient map into (V0 direct_sum E)/S_J is just -D_J on its base N_i^0. Any two base normals are independent because 2h<=d0 and Section 3 gives their sum rank 2h. Thus if at most two such boundary labels are incident to J, we can prescribe the quotient maps on BOTH independently by specifying D_J on their direct sum and extending linearly to V0. This is the crucial actual geometric gluing freedom, not a hypothesis that general independent subspace sums imply arbitrary Gale ranks. After the rank witness is built, choose all added L_l from the simple-spectrum open sets as in Section 2.

## 5. The full period theorem: arbitrary length, shared normals

Let gamma=gcd(d,h), v=h/gamma, n=d/gamma; nh=vd. Assume n<=b. Allocate the interval [0,vd) in two ways: v consecutive row intervals I_j of length d, and n consecutive label slots J_i of length h. Put the coefficient Y_ji=1 if the two intervals overlap with positive length, otherwise 0. A slot wholly inside one row is an exclusive label of that row. Every other slot is shared by exactly two consecutive rows, since d>h. Each row contains at most two partially intersecting slots. Let f_j be its exclusive count and e_j=d-f_j h; e_j is the sum of the partial overlap lengths. Each such length is a positive multiple of gamma less than h, so e_j<=2(h-gamma).

The precise maximum E_max in (2) follows by writing d=Lh+s, 0<=s<h, and looking at initial offsets alpha=jd mod h. They run through the multiples of gamma once in a full period. If s=0, every row is aligned, e_j=0. Otherwise for alpha=0 or alpha+s>=h the remaining capacity is s; for 0<alpha<h-s it is h+s. A positive multiple alpha<h-s exists iff s<h-gamma. This proves (2), including the sharper case s=h-gamma where the maximum is just s.

If a-4>=E_max then every exclusive group has f_j h=d-e_j>=d0, and also <=d. We may apply Section 4 to every row. For each shared label, split its h-dimensional base normal space into pieces of sizes equal to its two partial overlap lengths. Split each quotient C^e_j into corresponding pieces. Prescribe D_j on the incident shared normals so that the assigned piece maps isomorphically to its quotient piece and every other piece of these normals maps to zero. This is possible because the at most two incident base spaces are independent. Use (6) to realize that row quotient by arbitrary graph choices of its exclusive labels. Keep the shared graphs zero during this witness construction. Row j's quotient equation is then exactly the vanishing of the allocated pieces of its shared normals. The pieces partition every shared normal, so all shared variables vanish. The exclusive variables now vanish by the row-group injectivity of Section 4. The entire square Gale map has trivial kernel. This proves the full period theorem, including the explicit Y support.

All conditions used in the construction are finitely many nonzero rank minors in the base parameters and the extra-map parameters; the witnesses need not satisfy spectral conditions until the final nonempty-open intersection. At that point Section 2 gives actual rank-one pairs in the stated dimensions. There is no assumption that arbitrary normal spaces in a fixed V may be chosen independently. The only arbitrary components used are the explicitly realizable graph coordinates. Permutation and nonzero-minor products permit each prescribed period subset among the same r actual pairs to attain this rank simultaneously with every other disjoint period.

## 6. From one period to all r labels and original generic rank

In the small-normal range, r=(a-1)(b-1)+1-h>=b (because a>=4 and h<=b-2). Thus there are enough actual labels to realize any full period subset of size n<=b, including auxiliary labels for a truncated period. Divide all r labels into full n-label groups and one remainder m<n. For each full group use its v rows and the proven support matrix. For the remainder use the first m label slots of a full period and only the first k_m=ceil(m h/d) rows. Those slots meet no later rows. The corresponding column restriction of the full-period injective map is still injective; its zero entries in later rows show that the first k_m rows alone suffice. To realize its nonzero minor among actual pairs, extend the m labels to n actual labels and use the full-period witness, then ignore all auxiliary columns. The generic rank conditions for different groups use the same actual pair parameter space; multiplication of nonzero minors makes them simultaneous. Required row count is exactly floor(r/n)*v+ceil((r mod n)h/d)=ceil(rh/d).

Write k=r-c. If rh<=kd, this count is <=k. Add zero rows if necessary, and take a full-row-rank G in C^(k by r) by a small generic change: both injectivity and full row rank are nonempty polynomial-open conditions, so can coexist. This is the actual multiple-relation Gale map.

For completeness, choose the third-factor matrix Z of size c by r with kernel equal to the row space of G, using ordinary coordinate pairing to identify row and column vectors. It has rank c; any zero columns can also be avoided by generic choices of G. A dual tensor H is a linear map C^c->V, because all third-arm equations are exactly its values lying in V. The first/second-arm equations say M_i=H(z_i) belongs to N_i, where z_i is the i-th column of Z. The tuple (M_i) factors through Z if and only if sum_i G_ji M_i=0 for every j. Thus the dual tangent kernel is isomorphic to the kernel of the constructed Gale map. The latter is zero, so the original tangent span is full.

Full differential of the polynomial r-term sum map implies dominance over C; its image is constructible and therefore contains a nonempty Zariski open set. The parameter-count lower bound is ceil(abc/(S+c)), since a simple tensor contributes dimension S+c. Consequently when r equals that ceiling, the generic rank equals r. This proves the sufficient theorem, not just rank of an abstract model.

## 7. Explicit unbounded applications and the remaining obstacle

For every integer k>=2 define

    a=4k+4, b=8k, h=2k, S=12k+2, d=14k+2,
    r=32k^2+18k-2, c=floor(r S/d).

Then gamma=2, v=k, n=7k+1<=b, a-4=4k>=2(h-gamma). Also b>=a, 2<=h<=b-2 and b<=c<r<=(a-1)(b-1). Indeed r S/d>=r/2>=b+1 and r=ab-S-h. The two inequalities showing r is the ceiling rank are dc<=rS and (d+1)c>(r-1)S: the latter follows from c>rS/d-1 and rS/d>=h+1. Thus every member is covered. All three original dimensions, the normal dimension h and the shared-Gale period v are unbounded.

Moreover this family necessarily fails simple one-row grouping of whole normals: floor(d/h)=7, while r-c=ceil(r k/(7k+1)), and 7(r-c)<r follows from r>7(7k+1) for k>=2. So the shared-label step solves a genuine rounding obstacle of that method, not merely a divisibility case. For instance (a,b,c;r)=(12,16,140;162),(16,24,293;340),(20,32,501;582). No literature priority or disjointness from all previously solved families is asserted.

The normal-sum formula alone is insufficient for general multi-row Gale rank; abstract skew examples in the earlier ledger explicitly warn against that inference. The construction here proves the full rank in its stated range by the extra graph coordinates. It leaves open n>b, insufficient extra coordinates a-4<E_max, arbitrary h beyond the flexible small-normal range, and general original dimensions. In particular it does not claim that every actual width-two/three sparse path has the needed boundary transversality. A promising remaining objective is to obtain comparable graph flexibility for more selected labels or to transfer the quotient freedom to the large-h regime; finite-field checks alone cannot establish either.

## 8. Reproducibility and source status

See AUDIT.md and the accompanying scripts, exact logs and SHA256SUMS. Full test suite executed with NumPy 2.3.5, Numba 0.65.1, and the two primes 1009 and 1013. Finite checks are supporting regression evidence, not the general proof. The stronger exact E_max criterion, not just the easier bound 2(h-gamma), is used in the arithmetic scan. No claim of an overall solution percentage. Some normal-sum finite-field samplings required retries; the final declared checks passed. The compiled C++ exact RREF helper was copied from the previous path audit and crosschecked against Numba. No local Lean/lake/elan available; no new Lean proof or official submission is claimed.

Sources: Friedland, On the generic and typical ranks of 3-tensors, https://arxiv.org/abs/0805.3777 ; the exact open target https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ . Earlier research dependencies: universal-rectangular-batches/PROOF.md (independent hyperplanes, blob 4f8f5383b993425586bdf341aced597f4a9f4950), normal-line-boundary/PROOF.md (h=1 extension), pencil-seed-rank/PROOF.md (large-h extension), F042-Gale relation and the global-path/balanced-boundary ledger entries. Section 2 restates the actual construction and extends it to freely chosen extra graphs; Sections 3--7 supply the new proof rather than invoking an unproved general-position assumption.
