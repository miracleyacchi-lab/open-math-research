# Weighted-support transportation: exact type compression and an all-layout obstruction
2026-12-07 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical. This is an obstruction to the previously proposed arithmetic construction, NOT a counterexample to the original conjecture.

## 1. Definitions and exact relaxed compression

Use the consumed-capacity transportation model of expanded-reserve-determinant/PROOF.md (blob 14d41493128b3312642d08b8f0122968057a14fa). In orientation (A,B,C), B groups of nonnegative sizes m_j sum to r, q_j=A-m_j>=1, s_j=C-m_j>=0. Integer entries X_gj>=0, X_gg=0, X_gj<=m_g(q_j-1), row sum B_g=m_g(m_g-1), column sum at least D_j=q_j*s_j-r+m_j, weighted support sum_{g:X_gj>0}m_g<=s_j. In a perfect format r(A+B+C-2)=ABC, the column sums equal D_j, so D_j>=0 is necessary. All subsequent impossibility statements concern this exact model.

First omit only the weighted support constraint. Partition the groups by equal sizes (or, more generally, any types with equal row supplies, column demands, and capacities depending on ordered type pair). Let type alpha have n_alpha members, per-row supply b_alpha, per-column demand d_alpha, off-diagonal pair capacity u_alpha,beta. The full integer transportation is feasible iff the type-level integer transportation with supplies n_alpha*b_alpha, demands n_beta*d_beta, and capacities U_alpha,beta=n_alpha*(n_beta-1_{alpha=beta})*u_alpha,beta is feasible. Forward: aggregate entries. Reverse: uniformly distribute each aggregate entry across all permitted edges of its type pair (zero if no edges). This gives a fractional flow with exactly the desired individual margins. Integral capacities and margins give an integer flow by the integral max-flow theorem. This also holds for integer lower/upper column bounds using the integral feasible-circulation theorem. Does NOT preserve weighted support. For two types with aggregate supplies R0,R1, demands D0,D1, nonnegative equal totals, let x=X01. Exact criterion:
max(0,R0-U00,R0-D0,D1-U11) <= min(U01,R0,R0-D0+U10,D1).
Indeed the other entries are R0-x,D0-R0+x,D1-x. Thus the entire relaxed balanced arithmetic model has a constant-size test, for arbitrary dimensions.

## 2. Two universal necessary inequalities for the actual weighted model

Let N_j={g:X_gj>0}, d_j=|N_j|, and Q=sum_j q_j=AB-r. Since j notin N_j, the weighted support cap gives sum_{g in N_j union {j}}m_g<=C. Consequently
(d_j+1)A-C <= sum_{g in N_j union {j}}q_g <= Q,
i.e. (d_j+1)A<=C+Q. This is independent of all individual group sizes, even empty groups. Thus if C+Q<(k+2)A, all indegrees are <=k.

For nonempty source g, dividing its row budget by m_g gives m_g-1<=sum_{j:g in N_j}(q_j-1). Empty sources also satisfy this inequality (left=-1). Sum and exchange order:
r-B <= sum_j d_j(q_j-1).
If all d_j<=k, since q_j>=1 this implies
r-B <= k[B(A-1)-r],
or (k+1)r<=kB(A-1)+B.
In particular, C+AB-r<(k+2)A and (k+1)r>kB(A-1)+B imply no weighted transportation exists, without any assumption on balance or support graph.

A second necessary inequality at every column of a perfect format is
D_j<=sum_{g in N_j}m_g(m_g-1)<=p_j(p_j-1)<=s_j(s_j-1),
where p_j=sum_{g in N_j}m_g. The middle inequality follows by expanding the square (nonnegative cross terms); the last by monotonicity of x(x-1) on nonnegative integers. Thus a single column with
D_j-s_j(s_j-1)=(C-m_j)(A-C+1)-r+m_j>0
rules out the layout.

## 3. Infinite obstruction to every orientation and every group partition

For integers k>=2, max(5,k+2)<=p<=2k+1, and (2k+2-p)t>k(p-2), define
(a,b,c;r)=(p,(k+1)t,k((k+1)t+p-2);pkt).
All are critical perfect formats. Indeed t>p-2 (because 0<2k+2-p<=k), hence t>=p-1, b>=p, c>=b. Further c<=(p-1)(b-1) because p-1-k>=1 and b>= (k+1)(p-1)>k(p-2)+(p-1). The equality r(a+b+c-2)=abc follows from c=k(b+p-2) and a+b+c-2=(k+1)(b+p-2). Also r>c since (p-k-1)t>p-2.

For ANY of the six axis permutations, group count B is one of p,b,c. Write D(m)=(A-m)(C-m)-r+m, symmetric in A,C. On the allowed integer range 0<=m<=min(A-1,C), D decreases, since D(m+1)-D(m)=2m+2-A-C<=-1 whenever m+1 is still allowed.

* If B=b, average r/b=pk/(k+1)=p-p/(k+1) lies strictly between p-2 and p-1. Some group has m>=p-1. Either violates q,s bounds, or D(m)<=D(p-1)=c-r<0. Impossible for either order of remaining axes.
* If B=c, r/c>1, so some group has m>=2. Either invalid or D(m)<=D(2)=(p-2)(b-2)-r+2<0 because r/b>p-2. Impossible for either order.
* If B=p, A=b,C=c, total Q=pb-r=pt. Hypothesis says C+Q<(k+2)A. Thus d_j<=k. The global row budget then forces (k+1)r<=kp(b-1)+p. But (k+1)r=kpb, and kp(b-1)+p=kpb-(k-1)p<kpb. Contradiction.
* If B=p, A=c,C=b, choose a minimum-sized group m<=r/p=kt. Its s=b-m>=t. Then A-C+1=c-b+1=(k^2-1)t+k(p-2)+1>pk (equivalent to (k^2-1)t>2k-1, true under t>p-2>=3). Therefore D(m)-s(s-1)=s(c-b+1)-r+m>=t(c-b+1)-pkt>0. Contradiction to the column quadratic bound.

This is a fully quantified mathematical obstruction to the current weighted-support transportation model, with arbitrary nonuniform group sizes, empty groups, supports, and all axis choices. In particular, the previously stated objective of proving universal feasibility of THIS transportation problem is false. It is not a rank defect theorem and says nothing against other specialization schemes, higher-order perturbations, or the original conjecture. The test subfamily k=2,p=5, t>=7 is already covered by ledger F037 (rank 10t by a different construction); it is a useful positive control proving the distinction. We make no claim of a new original tensor rank or literature novelty.

## 4. Executed checks and remaining obligations

Local exact Python integer calculations: 1200 random type-compression comparisons against expanded integral NetworkX max-flow; 13,581 perfect ordered formats (5<=a<=25,a<=b<=74,b<=c<=(a-1)(b-1), strict d=ab-r>=a+b-1); all had a relaxed balanced witness in the smallest-group-count orientation, not a universal theorem. In 926 of these, all axis permutations fail the balanced per-column weighted knapsack necessary condition (including row-supply caps), despite relaxed feasibility. 18,840 exact arithmetic regressions of the all-layout family, including random k up to 999999. 1000 direct relaxed cyclic witnesses for (5,3t,6t+6) with 5 uniform groups m=2t, two full edges each of capacity 2t(t-1), plus one edge 2t; these violate weighted support. Separate exact finite support enumeration for t=4..15 in both orientations with five groups finds no weighted transport for any sorted partition, including t=4..6 below the theorem threshold; all other group choices ruled out by D<0. First t=4 normal: 77 partitions, 17 column-feasible, 32 complete capacity-feasible graphs tested by exact max-flow. No MILP negative result used as proof. Local raw scripts/logs delivered separately; remote family_replay.py reproduces the family arithmetic checks. Finite checks supplement, not establish, the quantified theorem. Initial exploratory test accidentally included p=4 despite its asserted p>=5; corrected parameter domain and reran successfully. No new geometric certificate, no dense tensor Jacobian this time.

Next: do NOT spend more research proving universal weighted transportation in this model. Need a genuine alternative: e.g. split individual groups into independently active subgroups without paying whole-group weights, or use a degeneration with additional mixed directions and higher-order recovery. These changes require a new actual-factor rank theorem, not a relaxation of the old arithmetic criterion. Lean candidate contains five supporting arithmetic lemmas only; full combinatorial/geometric statement and official target not formalized. Local lean/lake unavailable. Original conjecture remains open. References: Friedland arXiv:0805.3777; Abo-Ottaviani-Peterson math/0607191; Formal Conjectures exact statement; current ledger F037 and preceding expanded-reserve proof.
