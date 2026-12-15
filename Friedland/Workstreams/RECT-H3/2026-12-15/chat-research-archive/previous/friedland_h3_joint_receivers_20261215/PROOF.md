# RECT-H3 — simultaneous full receiver quotients by rank-stratified incidence

15 December 2026. **Partial mathematical result, not a proof of unrestricted H3.** This note proves a simultaneous joint-transfer theorem for one sender and arbitrarily many disjoint full receiver quotients, under explicit inequalities. The receivers need not have equal numbers of labels. No finite certificate is a premise of the proof. This is not a claim that any particular H3 format was previously unsolved. The preceding `uneven_pair_hybrid` archive, including its `references/full_receiver.md`, and the available `receiver_carry` and `wide_gale` notes were inspected. The following argument is given independently, except for standard algebraic-geometric incidence dimension facts. No exhaustive audit of the full archive, Lean run, or official submission is claimed.

## 1. Statement and precise interpretation

All vector spaces are over C. Let a,b>=4, L=a+b-2, R genuine generic radial pairs (x_i,y_i) in A x B. Put E=ab-R>=L. Let W be their common bilinear annihilator, K_i the subspace annihilating x_i x B and A x y_i. For any marked subset S write D_S=intersection_(i in S) K_i. For u<=min(a,b) its generic dimension is D(u)=[E-uL+u(u-1)]_+. Indeed quotienting the u independent vectors on each side leaves (a-u)(b-u) coordinates and R-u generic scalar rank-one tests. These tests have maximal possible rank because decomposable evaluations span the dual of any fixed bilinear space. Likewise dim W=E and dim W/K_i=L.

Choose a sender S of size s>=1 and J>=2 receivers T_j of positive sizes t_j, all disjoint. Put d=J+1, M=s+sum t_j, T=max t_j. Assume

    M <= min(a,b,R), T>=2,
    R >= (d-1)(a+b-d).

For receiver j use any fixed pairwise distinct complex weights lambda_(ji). Define

    Q_j=(direct sum_(i in T_j) W/K_i)/{(H mod K_i)_i:H in W},
    C_j=dim Q_j=t_j L-E+D(t_j).

The actual joint map is

    Tcal:D_S -> direct sum_j Q_j,
    F -> ( [(lambda_(ji) F mod K_i)_(i in T_j)] )_j.

Let E0=(ML-s(s-1))/d. A sufficient condition for its exact generic rank is

    E0 >= L+(T-1)(2s-1+(d-1)(T-1))+1,
    E0 >= T*d+1.                                               (G)

**Theorem.** Under these conditions, for the SAME genuine radial data in all receivers,

    rank Tcal = min(D(s), sum_j C_j).                          (1)

Equivalently the actual mixed system with d third axes, M full owners and R-M external third-only arms, at the supported third factors e_0 for S and e_j-lambda_(ji)e_0 for T_j, has generic conormal dimension

    max(sum_j D(t_j), d E-M L+s(s-1)).                         (2)

“Generic” here refers to the radial pairs, with the indicated third factors fixed. Since full receiver quotient maps involve the actual W and K_i, this statement is stronger than merely attaining an expected rank using arbitrary third factors. There is no fixed upper limit on J. The cases of a single receiver were treated in the predecessor; all t_j=1 are trivial for (1), since all C_j=0.

## 2. Rank-stratified common radial evaluation lemma

For a generic collection of R radial pairs the projective rank-r stratum in W has dimension at most r(a+b-r)-R-1 (negative means empty). Indeed the projective rank-r variety has dimension r(a+b-r)-1; each freely varying radial pair satisfies a nontrivial hypersurface equation for a fixed nonzero form. The incidence fiber dimension bound proves the assertion. The gate on R implies R>=r(a+b-r-1) for 1<=r<=d-1, since the latter expression is nondecreasing there. Consequently for every q-dimensional V<=W, q<=d, the rank-r projective stratum in V has dimension <=r-1 if r<q, <=q-1 otherwise. These intrinsic inequalities suffice for the common radial zero locus of V in A x B to have codimension at least q: the incidence of [F] in P(V) and x in its left radical has dimension at most a-1, stratum by stratum. On the x stratum where evaluation V->B* has rank e<q the projective fiber of this incidence has dimension q-e-1. Hence this x stratum has dimension <=a-q+e; imposing the q forms on y costs e. For e=q the cost is immediate. Thus the claimed codimension holds. In a subsequent incidence calculation one restricts the form spans to those satisfying these intrinsic rank-stratum inequalities before counting the free radial pairs. This is legitimate because every surviving tuple on the generic final radial open satisfies them. It is not an assumption of independently generic arbitrary linear cuts.

## 3. Lift the joint receiver map to a tuple of bilinear forms

The conormal of the supported system is the linear space P of tuples (F,H_1,...,H_J) in W^d with F in D_S and H_j-lambda_(ji) F in K_i for i in T_j. Projection onto F has image ker Tcal and kernel direct sum_j D_(T_j). Thus

    dim P = D(s)-rank Tcal + sum_j D(t_j).                     (3)

All M marked pairs are independent on each axis on a generic open. By independent changes of bases in A,B normalize their x and y coordinates to matched distinct unit vectors. This normalization is legitimate even for dimension estimates: genericity and the matrix rank of forms are invariant under these changes of bases. The R-M remaining radial pairs are free. Fix a nonzero tuple with span of its values U<=C^d of dimension q. Equivalently its component bilinear forms span q dimensions. Write u_j for the coordinate covector j restricted to U. The F!=0 condition is u_0!=0. On each sender mark i the scalar covector constraint is l_i=u_0; on a mark i in receiver j it is l_i=u_j-lambda_(ji)u_0. The marked diagonal cells have all q coordinates zero. In each other marked row or column, its corresponding nonzero l_i must vanish. A cross cell between different active labels i,k costs two scalar conditions except when their covectors are proportional, in which case it costs one. If Z of the M covectors are zero and B_loss is the number of ordered distinct active label pairs whose covectors are proportional, the dimension for this fixed U before the unmarked radial pairs is exactly

    q(ab-M) - (M-Z)L + B_loss.

Each active label contributes L after omitting its own marked diagonal. Varying U costs at most q(d-q) dimensions (the Grassmannian). By Section 2 each unmarked radial pair costs q on the relevant incidence strata. Projectivizing the nonzero tuple therefore gives generic projective fiber dimension at most

    q E - ML + Z L + B_loss + q(d-q) - 1.                    (4)

All strata can be taken constructible by rank conditions, and there are finitely many label partitions for any dimensions. This counts the same shared radial data throughout.

For q=d all covectors except the s sender covectors belong to distinct lines. Consequently Z=0 and B_loss=s(s-1). The unprojectivized dimension upper bound in (4) is A=dE-ML+s(s-1). The universal dimension lower bound for P is at least A, by the exact base dimension count at q=d before the remaining radial cuts (each costs at most d). It is also at least sum_j D(t_j), from the F=0 space.

## 4. Lower-rank strata, including nonconstant dependencies

Assume F!=0 and q<d. Call a receiver collapsed when u_j is proportional to u_0 (allow zero). Pick q-1 of the other receivers such that their u_j modulo u_0 form a basis of U*/<u_0>. This is possible because all coordinate restrictions span U*. Denote by u the number of collapsed receivers and v the number of other nonbasis receivers. Then u+v=d-q. Within each collapsed receiver, at most one l_i vanishes since its weights are distinct. All other covectors in that receiver are parallel to the s sender covectors. Thus Z<=u. Noncollapsed receiver covectors are nonzero, pairwise nonparallel within each receiver and never parallel to the sender covector. Across two such receiver groups, parallel matches are possible only if their images modulo u_0 are proportional. The basis groups have independent images. Each of the v nonbasis noncollapsed groups can match at most one basis group, and any pair of noncollapsed groups can have at most T matches of their distinct lines. Hence their ordered parallel pairs number at most T v(v+1).

Write V_C for the total size of the u collapsed groups. The parallel class containing the sender has size s+V_C-Z, so its contribution is (s+V_C-Z)(s+V_C-Z-1). Since L>=2M-2, increasing Z by one cannot decrease Z L plus this contribution: the increment equals L-2(s+V_C-Z-1)>=0. Therefore

    Z L + B_loss <= uL+(s+u(T-1))(s+u(T-1)-1)+T v(v+1).

Substitute into (4). Relative to A-1 the excess is at most

    u[-E+L+(T-1)(2s-1+u(T-1))+q]
       +v[-E+T(v+1)+q].                                     (5)

For u>=1 use q<=d-u. Since T>=2 the first positive expression (without -E) increases with u under this upper estimate, so it is at most L+(T-1)(2s-1+(d-1)(T-1))+1. Likewise the second positive expression is at most T*d+1. These are both <=E0 under (G).

If E>=E0, (5)<=0 and the generic projective fiber dimension is <=A-1. If E<E0, the expression in (4), using the displayed combinatorial bound, is at most its value at E0 minus q(E0-E), hence strictly negative. Thus every F!=0 stratum has generic projective dimension <=max(0,A)-1 (empty when that bound is -1). In the linear space P, if F!=0 occurs, the F!=0 locus is dense open in its projectivization. Otherwise P is just the F=0 subspace of dimension sum_j D(t_j). Combining with the universal lower bounds in Section 3 yields (2). Finally (3) gives (1); when D(s)>0, A=D(s)+sum_j(E-t_j L), and when D(s)=0 the joint rank is automatically zero. This completes the exact simultaneous-transfer theorem.

## 5. A more adaptive finite arithmetic certificate

The simple gate (G) is not necessary. To retain the same symbolic proof with unequal sizes without the maximum-size simplification, use all q=1,...,d-1 and partitions of receivers into C (collapsed), B (basis, size q-1), and D (other noncollapsed). Put u=|C|, U_C=sum_(j in C)(t_j-1), and T_B=max_(j in B) t_j (0 for empty B; when B is empty there can be no noncollapsed groups). The bound for ZL+B_loss-s(s-1) can be replaced by

    u L+(s+U_C)(s+U_C-1)-s(s-1)
    +2 sum_(j in D) min(t_j,T_B)
    +2 sum_({j,k} subset D) min(t_j,t_k).

Call this expression B(C,D). If for each of these partitions

    B(C,D) + q(d-q) <= (d-q)E0,

then the same conclusion follows, using the same rank-stratum proof. This is a finite collection of integer comparisons for each arbitrary input, not a finite list of allowed tensor formats. In particular it is possible to verify transfers with uneven group sizes without assuming that the full receiver maps are independent merely because their individual ranks are known.

## 6. Exact assembly in original H3 and an unbounded family

Let n=ceil(abc/(a+b+c-2)), R=n. If we have a collection of supported packets of widths d_l and disjoint owner sets of sizes M_l, each satisfying the theorem with zero right-hand side in (2), and sum d_l=c, sum M_l<=n, then all their rank conditions coexist on the SAME actual n radial pairs. Indeed the local full minors are polynomials nonzero on the common radial parameter space; the independent third support parameters can also be included. Their product is nonzero. Every radial third arm supplies every third block, and the other arms of each owner are confined to its packet. Any unused labels can be given arbitrary third factors without decreasing the span. This proves full actual original Jacobian rank. A maximal minor polynomial has total degree <=2abc, so iterated univariate root bounds produce fixed integer factors in {0,...,2abc} before the universally quantified target tensor, precisely the official H3 grid assertion. The dimension-count lower bound gives the complex generic rank n.

For a symbolic family with genuinely multiple full receivers, let d>=3, t>=2 be arbitrary, a=1+(d-1)t, and choose any b>=a+3 with L=a+b-2 divisible by d. Put

    E=a L/d, n=ab-E, c=d b-L=(d-1)b-a+2.

Then 4<=a<=b<c<(a-1)(b-1), n(L+c)=abc and n=a c/d. Use c/d=b-L/d packets, each width d with a owners, sender size 1 and d-1 receiver groups all size t. The local E0=a L/d=E. Since L>=2(d-1)t, the first inequality of (G) follows from

    (E0-L)/(t-1) = (d-1)L/d
      >= (d-1)(t-1)+1 + 1/(t-1),

because subtracting the first two terms from 2(d-1)^2 t/d gives (d-2)(1+(d-1)t/d) >= 1/(t-1). The second inequality E0>=td+1 follows directly from a=1+(d-1)t, d>=3, t>=2 and L>=2(d-1)t. The radial gate follows from

    d[n-(d-1)(a+b-d)] = (d-1)(a-d)(b-d)-a(a-2)>=0:

here (d-1)(a-d)=(d-1)^2(t-1), b-d>=t+2, and a(a-2)=(d-1)^2 t^2-1. Also D(t)=0 since tL-E=(t-1)L/d>=t(t-1). Therefore (2) vanishes exactly. This supplies the whole family with no fixed finite base cases, but it is not claimed new relative to every previous H3 result. In particular the small-width independent-owner results may already solve these formats. Its point is a specific simultaneous-receiver witness: each of the d-1 full receiver capacities (t-1)L/d can be strictly larger than t(t-1), and the exact sender demand is their sum. At (a,b,c,n)=(5,9,15,25), two receiver capacities are each 4, while each has only 2 crossing conditions; the joint transfer has rank 8, not just the rank 6 obtainable by one full receiver plus the other's two crosses.

## 7. Scope and actual verification

`check.py` constructs the literal dual matrix of the actual radial third arms and the full owners at the specified third factors; the marked radial pairs are normalized to matched unit vectors. Integer elimination modulo 1009 checks the exact corank (2). The log records 30 completed rank controls, 14,299 arithmetic instances satisfying the theorem's gate, and 1,482 arithmetic checks of the symbolic family. These are regressions only, not proof premises. The general theorem has no finite-dimension restriction on J, but it still needs M<=min(a,b), the radial rank gate, and (G) or the adaptive inequalities. It does not show that arbitrary H3 admits packets satisfying these conditions or handle arbitrary joint senders with overlapping outputs. In particular the statement of full H3 is NOT established. No formal proof or upstream write was made; the direct H3 page did not load during this turn. The public Formal Conjectures root still marks the conjecture research-open. There is no full historical audit or priority claim.

References: Friedland, *On the generic and typical ranks of 3-tensors*, https://arxiv.org/abs/0805.3777 ; Abo–Ottaviani–Peterson, *Induction for secant varieties of Segre varieties*, https://arxiv.org/abs/math/0607191 ; official H3 https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; predecessor `friedland_h3_uneven_pair_hybrid_20261215.zip`, `references/full_receiver.md`; prior `friedland_h3_wide_gale/PROOF.md` and `friedland_rect_h3_receiver_carry_20261215/PROOF.md` (rank-stratified radial probe argument).
