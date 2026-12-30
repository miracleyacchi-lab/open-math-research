# Three growing actual axes with arbitrary fixed physical extras: a wide changing-aspect theorem by low-conormal irreducibility

30 December 2026 JST. New candidate for independent mathematical audit. This is an exact asymptotic theorem along any sequence satisfying the stated limits, not a fixed-axis search. No Lean claim. The earlier independently accepted three-factor mathematical classification is used, including its explicitly retained prior paper upper dependency; that upper is not newly reproved here.

## 1. Statement

Fix any finite list of actual vector dimensions e_1,...,e_h >= 2 (including the empty list), and let actual remaining vector dimensions a<=b<=c vary with
  ab/c -> infinity.
Then for all sufficiently large members of this family, all ordinary affine tangent sums of the actual Segre
  P(C^a) × P(C^b) × P(C^c) × product_j P(C^{e_j})
have the expected rank min(ambient dimension, r times affine tangent dimension) at every positive integer r.

In particular a -> infinity because ab/c <= a. The aspect c/b need not be bounded; also a/b need not be bounded below. The statement handles each actual fixed list and every such sequence; no claim about growing extras, c comparable to ab, or finite residual dimensions.

## 2. A physical irreducibility criterion using the low full tangent owners, rather than all radial labels

Let Y=product of actual projective vector factors, ambient V, and let z_1,...,z_k be independently generic actual pure marks. Suppose a nonzero multilinear form F on V annihilates ALL genuine affine tangent spaces at these k points. If F is reducible, its multidegree (1,...,1) forces a nontrivial partition into physical factors I,J with F=G_I H_J, both nonzero, because a polynomial factor of a multihomogeneous polynomial can be taken multihomogeneous, and each factor degree is at most one. Each factor form is an honest multilinear covector on the tensor product of its own subset. Write N_I,N_J for these tensor dimensions.

On the common generic full-spark open for the proper projected pure lists (all subsets of up to the literal projected ambient dimension), G_I vanishes at at most N_I−1 of the k marked projections. This is true uniformly over all nonzero G_I, even though F and G_I are allowed to depend on the actual tuple. At every remaining label, G_I(z_i|I) is nonzero. For any literal tangent vector v in the actual affine tangent of the J-product at z_i|J, the tensor (z_i|I)⊗v is a genuine affine tangent vector of the full product at z_i. Hence 0=F((z_i|I)⊗v)=G_I(z_i|I) H_J(v). Thus H_J annihilates all actual affine J-tangents at at least k−N_I+1 specified labels.

Consequently reducibility is impossible whenever, for every proper partition, one orientation I,J has a genuine full-rank ordinary J-tangent theorem at some integer s_J<=k−N_I+1. Indeed the generic common open asserts true J-full span for EVERY specified subset of s_J among these labels: the projection of that subtuple to actual J factors is dominant, hence each rank-open is nonempty; there are only finitely many subsets and partitions for each finite format. This is not a claim of arbitrary independent projected spaces. It is ordinary actual pure-mark genericity.

A useful elementary full-span sufficient value is s_J=N_J/m_J, where m_J is any chosen actual vector factor dimension in J. At every actual tangent the whole chosen factor direction is free, with all other factors fixed to that label's product. At s_J generic labels these products in the remaining factors span their actual ambient tensor product by coordinate witness, hence the whole chosen factor tensored with it is spanned. This also covers a one-factor J with s_J=1.

## 3. Apply irreducibility to a fixed-extra core of three growing axes

For induction the genuine core Y consists of a,b,c and a proper sublist of the fixed extra axes. Write its fixed extra product F0 (empty product 1), their fixed projective-degree sum E0, ambient
  N=F0 abc,  S=a+b+c−3+E0
where S is its projective dimension. Suppose k is within O(1) of N/(S+d) for some fixed appended actual vector dimension d>=3. Then
  k ~ N/(S+d),
  k/S -> infinity,
  k/c -> infinity,
because a+b+c<=3c and S+d=c+O(b+1), so N/(S+d)^2 >= const * ab/c -> infinity. In particular k>=const * ab, and k/b -> infinity.

For any proper partition of the physical factors of the core, choose I to contain at most one of a,b,c. (At least one side has this property.) If I contains exactly one, N_I<=F0 c=o(k), and J contains exactly two of a,b,c. Use the elementary full-span value above with largest actual axis of J; N_J/m_J<=F0 b=o(k). Thus N_I−1+s_J<=k eventually.

If I contains none, N_I is a fixed integer >=2 and J contains all three growing axes, together with fewer fixed extra factors than the current core. By induction for this actual J-list, its expected ordinary floor and ceiling hold for the same sequence. Write S_J for its projective dimension. It has full genuine affine tangent span at
  s_J=ceil(N_J/(S_J+1)).
Here N_I N_J=N and S−S_J is bounded. We have k/s_J -> N_I>=2, since k/(N/(S+d))->1, s_J/(N_J/(S_J+1))->1, and (S_J+1)/(S+d)->1. Thus k−N_I+1>=s_J eventually. Since the fixed physical core has finitely many partitions the required inequalities are simultaneous. This step consumes actual full J-rank at its critical ceiling, not hypothetical lower rank, and it is supplied on genuinely fewer fixed physical axes.

Hence on a nonempty generic open of the actual k-low-owner tuple every nonzero conormal form is irreducible. In the case of a core with exactly three axes the second split case cannot occur; the first case is elementary. This conclusion needs no general p>B=a_min+N/a_min−2 bound on the total active marks. In fact that earlier radial-only bound often fails here.

## 4. General single nonbinary attachment: reuse the exact double-occupancy theorem with the new irreducibility gate

Pinned prior source: AOP-Unequal-NoWidth-DoubleOccupancy-AllRemainders-AllFixedAspectRays.md, live Git blob 0f229d26bf79214e043c791b83a1e066b2281269 (archived checkpoint0297, commit 51e91cc56ea38a5e0f9db7f4db08914663f1bcf9; independent audit checkpoint0298).
Prior §§1–4 prove actual mixed rank min(Nd,pd+AS), with p generic radial marks, A active actual reduced tangent owners, q=N−p=kS+sigma, A=kd+H, 1<=sigma<S, 0<=H<d. Its quantitative gates are k>=2S−sigma−1; actual k+2 ordinary core affine tangent spaces independent; (k+2)S<=N−(2k+2); and p>B. We replace **only** p>B by the genuine k-low-owner conormal irreducibility gate of §2 above. Every other physical gate and every actual motion is retained.

Why this replacement is exact: in source §2 for any high group of size k+v (v=1 or2) and low group of size k, the prospective low dual cokernel forms F' annihilate the full low reduced tangent sum and all p true pure radials, hence annihilate all k actual full affine low tangents. The initial T_v=2k+v labels can be taken generic satisfying the full-spark/true J-subtuple rank opens of §2; equivalently intersect these finite opens for every prospective low group in the full actual parameter product. All nonzero final F' forms therefore irreducible, uniformly in the remaining n=p−T_v radial choices. The old p>B hypothesis is used ONLY at the irreducibility paragraph of source §2; it is not used by the projection ranks, pair penultimate room, or subsequent motion. The argument that each irreducible pure hypersurface Y_f spans ker f by Nullstellensatz is unchanged.

For clarity the critical incidence remains exactly the source argument: let kappa=vS−sigma, F_low the annihilator of low sum in the quotient of the initial T_v pure radials. After n−kappa further actual radial projections the high reduced sum is a direct basis of W_pen, and C0+A_i projects onto the final q-dimensional quotient, so for each nonzero eligible f the true component scalars psi_f:ker f→C^(k+v−1) are onto. The final kappa actual radial points are chosen on the irreducible section Y_f in the incidence; a point causing scalar rank nonincrease lies in a proper subset of dimension at most S−2. Defect at least j therefore costs at least j dimensions over the fixed-f incidence, exactly as §2 of source: its dimension at most nS+sigma−1−j over nS unrestricted radial parameters. The generic projective low-dual defect locus thus has dimension <=sigma−1−j. All projective fiber and rank opens use actual labels, no synthetic extra vectors. Source §3 retains its real occupancy: ceil(H/2) high slices (double occupancy, one single if H odd) and at least as many low slices. Its independent actual high-last-to-low motions give maximum-rank coker bundle derivative contradiction u<=j(H_high−L_low)<=0. Thus both signs of the mixed rank follow exactly as in the old source. When q<=kS or q>=(k+1)S the ordinary balanced grouping already has a common sign, by the actual k+1 base independence and remaining true simple lines. In particular endpoints sigma=0,S are included without any hypersurface argument.

Now apply to pure format by taking p=A=r, where r is either adjacent critical integer to dN/(S+d), so |r−dN/(S+d)|<1 or equals 0. Put k=floor(r/d) and H=r−kd. Then k=N/(S+d)+O(1) and k/S→infinity as in §3. In particular k>=2S and 0<p<N eventually. True core tangent independence at k+2 is supplied by induction: for T=N/(S+d),
  N/(S+1)−T=(d−1)T/(S+1) -> infinity,
so k+2<=floor(N/(S+1)) eventually. The literal pair room follows
  N−(k+2)S−(2k+2)
  =N−k(S+2)−2(S+1)
  =(d−2)k+O(S+1) >0
because N=k(S+d)+O(S+d), d fixed >=3, and k/S→infinity. (Exact inequalities can use |k−T|<=2.) All remaining numerical gates therefore hold at BOTH adjacent critical ranks and for every remainder, without assuming a favorable sign. Actual tangent independence at the lower critical rank and filling at the upper yield all integer ranks by deleting or adding genuine owner blocks. This attachment works for any fixed actual d>=3.

## 5. Binary axes: genuine two-axis transfer, and genuine three-core base for one binary

Pinned prior actual theorem AOP-AllFactors-BinaryPlusArbitraryAxis-TransitiveAllRemainders.md live blob d1cbd8abd7922b59a630c4acd32c3cd63f05296e, independent audit live blob 07366482a40a63b88bdd64aa866e4846b3e4a9ab (checkpoint0348). For actual core dimension N, projective S>=3, append physical dimensions 2 and d' >=2, and at either adjacent critical r to 2d'N/(S+d'+1) put k=floor(r/(2d')). The source proves expected rank provided k>=100(S+1) and actual k+86 ordinary core affine tangents independent. It does not require p>B. We can use it with d'=2 for any physical pair of binaries. Indeed T=N/(S+3), k=T+O(1), k/S→infinity; and actual base critical gap N/(S+1)−T=2T/(S+1)→infinity. Thus k+86<=floor(N/(S+1)) eventually by induction, and all gates hold. This uses genuine two binary factors, never a fused 4-dimensional replacement. Alternatively if removing a binary paired with any fixed nonbinary d', the identical argument uses T=N/(S+d'+1) and gap d'T/(S+1)→infinity.

For a list consisting of a single actual binary factor, consume the separately accepted theorem AOP-AllFactors-Binary-ThreeCore-ReducedOsculatingProjection-SkewHalf-AllRanks.md live blob 56e4351530672ff35243bd9bbb424d9addf86547, §3: all ranks of physical (2,a,b,c) under 162<=a<=b<=c<=ab/2. Its hypothesis holds eventually because a→infinity and ab/c→infinity. It explicitly uses original and reduced genuine three-factor ranks (not fusion); the later whole-aspect min162 source AOP-AllFactors-LoneBinary-Min162-AllThirdAspect-CompleteCandidate.md live blob 11432aa55a8ffbcce2d85d9bcba64d68c22b575b also cites this earlier half-domain theorem as independently accepted. We require only that half-domain.

## 6. Induction and exact scope

For no extra axes, use the accepted min-axis161 actual three-factor mathematical classification source AOP-ThreeFactor-MinAxis161-Integrated-Classification-Paper-DAG-20261230.md, live blob 7cb479d397e71926bbedb9f444a8d480a0cf58e1, independent audit AOP-Threshold161-Complete-ThreeFactor-Classification-Independent-Audit-20261230.md live blob 4777025b4f7daa75579fd262dfcf7b7a9f03d4fc (checkpoint0284, commit 7239926c0fc68b49a6cee424e31526f08dbd4a53). Eventually a>=161 and c<=ab−(a+b−2)−1 since c=o(ab) and b=o(ab). Thus balanced expected lower and upper are in its exact domain. Strict upper is the inherited FORTYEIGHT **paper mathematical dependency** (blob c237770fa5bd282dd6b3e88cdac1b82599a438a2 at 58927f725f961e631b70391e5c009c50cb93fe14), not a new proof audit or Lean completion. Square/other previously classified cases use the exact prior scopes.

Strong induction over number of fixed actual extra axes: if at least one dimension >=3, remove that actual axis, use the smaller-list theorem for the core, and §4; the additional core sublist ranks used in §3 are all strictly fewer extras so there is no circular appeal. If all extras binary and at least two, remove two and use §5 with the smaller core. A single binary is §5's independent half-domain base. All finite shape sequences satisfy the relevant eventual inequalities simultaneously because only finitely many fixed sublists and partitions are involved. This proves §1.

Earlier concentrated-macro fixed-retained W0=4 or6, lambda=1,gcd1 gap is automatically included, as is any fixed finite actual extra list in that regime: a/b tends to a positive constant, x=q/S_base→infinity with x=o(b), and a true critical appended width c has c~(W0 ab)/x=o(ab). More directly the new all-rank theorem for fixed extras uses only ab/c→infinity and so does not require that specialized q notation or a positive lambda. It also applies when c/b stays bounded, and even a/b tends to zero if ab/c→infinity. It should not be extrapolated to c comparable to or larger than ab, bounded a, changing extra list or product, or arbitrary factor count without a uniform gate. No global AOP completion.

The old p>B irreducibility gate has been replaced by genuine low-owner conormals only; no claim that ordinary arbitrary multilinear forms on p radials are irreducible. All tangent-rank assertions are mathematical and the inherited prior upper status is retained.
