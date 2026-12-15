# Mixed transfer with one dependent owned point

Exact target: `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3`. Partial symbolic proof. This is a continuation of [the independent-owned-mark mixed transfer theorem](../exact-mixed-transfer-rank/PROOF.md), whose notation and numbered equations are used here. It is a new direct proof beyond its hypothesis M≤a, not required for the distinct width-three interpolation proof.

## 5. One more mark than the short input dimension

Formula (1) still holds when **M=a+1, d≥3, b≥a+5**, retaining (d−1)(a+b−d+1)≤r. In particular this supplies a mixed theorem beyond independent marks.

Normalize only the second factors of the M owned marks to distinct coordinate vectors. Their first factors x_u are full spark in dimension a. The M frozen diagonal equations on each of p forms are still independent. The pure-cross equations for j∈U are valid as before, since each individual group's size is at most a, and its own first factors are independent. All multiplicity estimates in §3 apply unchanged.

To justify the scalar count in §4, view the p forms one column at a time. Use w_u=0 as a convention for inactive groups. In an unowned column the row constraints are w_u⊗x_u, omitting zero rows. Any at most a such nonzero vectors are independent; a dependence among all a+1 requires all the nonzero coefficient directions to be proportional. Indeed the unique scalar relation among the first factors has all coefficients nonzero; applying linear functionals in the other factor to a putative dependence forces all its vector coefficients to be multiples of a common vector. If all a+1 rows had one common nonzero direction, p=1 since the w_u span the coefficient quotient (active symbols occur, and each H_j is their combination plus one w). Then f=1 prevents any overfull group as in §4, and one active form would kill all a+1 marks separately, impossible. Thus unowned columns lose no further equations.

At an owned column y, the frozen diagonal first replaces A by A/C x_y in the equation space. Then the column term costs a−1 if w_y is nonzero and replaces the coefficient quotient Y by Y/C w_y (with the same conventions if zero). For each other mark u take its projected row direction w_u therein, except in y's own group in U where the row direction already vanishes and is replaced by the cross vector from λ_u−λ_y. Other inactive groups supply no rows. Exactly the zero directions counted in §§3–4 are omitted. The remaining equations are these directions tensored with x_u modulo x_y. The latter are full spark in dimension a−1. Hence the only possible further loss is one equation, and that only if *all* a other directions are nonzero and proportional. Before tensoring, those directions together span at least the image of Y modulo w_y: repeating copies of w_y were the only removed nonzero row vectors. Thus this loss requires p≤2.

In fact each such loss requires Z=z−h>0. If h>0, any column except possibly the unique zero overfull mark misses a row; at that unique column the directions still span Y of dimension p≥2 (an overfull group and f=1 would force p≥2, and f≥2 already suffices). If h=0 and z=0, p=k+|V|≤2 forces at least one inactive group since d≥3. Active or overfull columns miss an inactive row. At an inactive column with p=2 the directions span Y, and with p=1 at least two inactive groups exist so a row is missing. This exhausts those cases.

There are at most M extra losses, only for p≤2 and Z≥1. If Z≥1 then p≤a. As before E≥g(S)+1, 1≤S≤a−2. Since b≥a+5, concavity in S or endpoint evaluation gives

    E−p−S M ≥ S(b−S−2)+1−p ≥ a+3−p.

Thus the bound E−p≥S M suffices as before for p>2, and for p≤2 we even have E−p≥(S+1)M, absorbing all the extra losses. Formula (1) follows without change.

## 6. The all-axis uneven benchmark

This proves the entire strict H3 family from [the earlier benchmark](../all-axis-budget-and-uneven-benchmark/PROOF.md) for **all** integers t=3k+1≥4:

    (a,b,c)=(t,(t+1)²,2t²+1),   r=(t+1)c/3.

The count is perfect and c is divisible by three. Use c/3 blocks of width three with M=t+1=a+1 marks each, split into groups of sizes k,k,k+2. Then

    L=9k²+15k+3,      E=(k+2/3)L,
    D_1=D_2=2L/3+k(k−1),      q_1=q_2=k(k−1),
    D_3=0,                       q_3=4L/3.

The non-cross excess of the third group is 4L/3−(k+2)(k+1)>0, so counting just crosses would not justify this construction. We have b≥a+5 and r≥2L, the latter because 3(r−2L)=2t³−4t²−17t+7>0 for t≥4. The total budget is equal and each individual D_i is at most the sum of the other two q's. The transfer is therefore injective by §5. All c/3 conditions are nonempty opens in the common factors and independent local coefficients, and the blocks use exactly r points. Consequently the full tangent map spans; maximal-minor interpolation yields the required fixed integer-grid witnesses. The benchmark is no longer an obstruction in this coupled approach, even though its independent-mark block obstruction remains valid. No general H3 conclusion outside this proof range is drawn.
