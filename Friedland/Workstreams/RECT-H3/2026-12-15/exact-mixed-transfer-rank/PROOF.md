# Exact mixed-transfer rank for independent marks

**Scope.** Target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3; partial paper proof for the genuine first-order map of P6–P7. No claim that arbitrary H3 admits the requisite allocation. Research snapshot 963f760c933b100ebaf400fa05ec6a0b26e84ac1. This calculation includes non-cross cokernels, not just cross evaluations.

Work in strict H3 and keep its L=a+b−2, r=ceil(abc/(L+c)), E=ab−r. For d disjoint nonempty groups of sizes s_i, put M=Σs_i. Use the attached mixed transfer from the local residual kernels to the local cokernels. Write g(s)=s(L−s+1), D_i=max(0,E−g(s_i)), q_i=s_i L−E+D_i. For general pairs and coefficients, if

    M≤a,   (d−1)(a+b−d+1)≤r,

the nullity of this transfer is exactly

    max(0, ΣD_i−Σq_i, max_i [D_i−Σ_{j≠i}q_j]).                  (1)

In particular these are the only obstructions to injectivity in this range. All lower bounds in (1) follow from dimension and the zero diagonal blocks.

## 1. Kernel equations

For each mark u use generic paired vectors x_u,y_u. Let W be the annihilator of all r diagonal pairs. The M owned pairs may be normalized to corresponding coordinate vectors; the N=r−M other pairs remain free and generic. Use D_I for the forms in W vanishing separately along the rows and columns of group I. For |I|≤a, the dimension formula dim D_I=max(0,E−g(|I|)) follows from the generic diagonal cuts outside I on the remaining rectangle. In strict H3, r≥b and E≥L: the former follows from (a−1)c≥L, and the latter from c≤ab−L−2.

Partition the groups into U where D_i>0 and V where D_i=0. The unknowns of a transfer-kernel element are F_i∈D_i for i∈U, using D_i also for the space where unambiguous. For u in group j write λ_u F=Σ_{i∈U,i≠j} λ_ui F_i. Vanishing in the j-th cokernel means existence of H_j∈W with H_j−λ_u F zero separately on row and column u for each u in group j.

For j∈V retain H_j; it is unique if it exists. For j∈U the cokernel is pure cross of dimension s_j(s_j−1). The differences on all ordered off-diagonal cells in its square give independent coordinates there: each individual tangent restriction from W can be prescribed arbitrarily since dim(W/K_u)=L, and different marked rows/columns here are coordinate rows/columns. Hence we need just the equations

    ((λ_u−λ_v)F)(u,v)=0,     u≠v in group j∈U.

Thus these equations together with the retained H_j give a bijective linear lifting of the whole kernel. Below, restrict to nonzero F, and denote the active (nonzero) indices in U by I, their number by k. If k=0 there is no nonzero kernel.

## 2. Incidence with the free diagonal cuts

Use a formal vector space of dimension k+|V| with basis symbols for the active F_i and for all H_j, j∈V. A tuple of forms of rank p is a map with a kernel of dimension z=k+|V|−p, and a choice of p independent forms on the quotient. Initially each such form has ab−M free values, since all M frozen diagonals vanish. Write R for the number of further independent scalar equations from §1 and the F_i row/column conditions on fixed quotient data. We use the dimension of the family of kernels, not a second basis change.

For generic full tuples of r pairs no nonzero form of rank ≤d−1 survives: the determinantal locus has affine dimension (d−1)(a+b−d+1), and each pair costs one on a fixed nonzero form. Therefore in counting surviving tuples we may restrict to spans in which all nonzero forms have rank ≥d≥p. Each additional pair then costs at least p on the fixed p forms. Indeed, at a left vector where the p resulting right covectors have deficiency j>0, consider the incidence with a projective annihilating combination. The incidence has dimension ≤a−p+(p−1)=a−1 and its fiber there has dimension j−1; thus such left vectors cost ≥j, and the right vector costs p−j. The full-rank stratum costs p directly. These counts apply also after normalizing the frozen marks by the group action. Thus the N remaining diagonal cuts subtract at least Np dimensions in the joint incidence; on generic pairs the projective dimension of solutions is bounded by

    pE − R + (kernel-parameter dimension) − 1.                   (2)

All choices of supports and all zero/proportional patterns used below are finite.

## 3. Projected coefficient lines

Let Y be the formal quotient of dimension p, and U' the span there of the active F_i symbols, of dimension f. Put z_F=k−f and z_H=|V|−(p−f), so z=z_F+z_H. Each active mark in group i uses the same nonzero vector w_u=F_i in Y. Each overfull mark u of group j∈V uses w_u=H_j−λ_u F. Every such vector imposes its row and column, apart from the already fixed diagonal.

Take the λ entries generic throughout. For overfull marks any forest of within-group differences of their λ rows gives independent generic vectors up to ambient rank in the k active coefficients, since the incidence matrix of a forest has full row rank. This also holds when combining forests from disjoint groups. For an active group i itself these differences have zero i coordinate and are otherwise generic in the coordinate hyperplane; modulo a coordinate subspace containing e_i they are again freely generic. Inactive groups use all k coordinates. We may impose all such finite general-position tests simultaneously. These observations concern the original coefficients before passing to the possibly varying quotient.

Let h be the number of overfull marks with w_u=0; let b_0 be the number of overfull groups containing such marks. Then b_0≤z_H by projection modulo U', while h−b_0≤z_F by the independent differences at these marks in the kernel of the active symbol map. Thus h≤z and the h zero vectors before projection are independent (their group representatives have distinct H components and their differences are independent). Consequently the family of possible kernels has dimension at most p(z−h), by the Grassmannian of z-planes containing those h specified vectors. Put Z=z−h.

Here are the remaining multiplicity estimates.
- In any projective line of nonzero overfull w's the number of such marks is at most Z+1. Indeed, combine these marks with all h zero marks. For a line inside U' with f≥2, at most z_H groups are represented and within-group differences lie in the inverse image of that line in the active coefficient space, of dimension z_F+1. For a line outside U', at most z_H+1 groups are represented and within-group differences lie in the z_F-dimensional kernel. In both cases the sum is at most z+1 before dropping zero marks.
- In an inactive group, the losing ordered cross cells are those whose differences map to zero. They form all ordered pairs in equivalence classes. If a spanning forest in those classes has γ edges, then γ+(h−b_0)≤z_F by adjoining the zero-mark differences. Therefore γ≤Z, giving at most s_i Z losses.
- Suppose f≥2. Fix an active line with k' active groups, total size S', and l overfull marks on it. In an active group i of that line, a losing cross is one whose λ difference maps into the line (the other cells contribute a new constraint modulo their row equation). Again take a spanning forest of size γ for this equivalence. Then

      (k'−1)+l+γ ≤ Z.                                           (3)

  Indeed, the overfull marks on the line and the h zeros represent at most z_H groups. Their independent within-group differences, together with the γ forest differences, lie in the inverse image of the line of dimension z_F+1. This space also contains the k' independent active coordinate axes of the line. Modulo these axes the differences are generic by the preceding forest observation. Since f≥2 the inverse image is proper, so the count of axes plus differences is at most z_F+1. This proves (3).

## 4. Count the scalar losses

For f≥2 start with

    M L − Σ_{inactive i} g(s_i).

This allots L per active or overfull mark and s_i(s_i−1) per inactive group. Each zero overfull vector loses L. At a cell with both row and column imposed, one loses a constraint exactly for a proportional pair of nonzero vectors. Inside an active group the additional cross equation restores that loss except at the losing pairs of §3. All these counts are cellwise on the independent coordinate marks, not a global general-position postulate.

Let S be the largest total size of active groups on the same projective line. When S=1 the active groups are singletons, so all nonzero proportional classes together with overfull marks have size ≤Z+1 by (3). Across ordered cells this costs at most Z per mark. The inactive loss estimate is the same. When S≥2 use the overfull-overfull and inactive losses of ≤Z per mark, and charge active-overfull losses in both orders to the active mark. For an active mark in group i and the line of (3), the total losses per mark are at most

    2l + (S'−s_i) + γ ≤ S·Z,

since S'−s_i≤S(k'−1). In either case

    R ≥ ML − Σ_{inactive i} g(s_i) − hL − S·M·Z.

If Z>0 then p≤d−1≤a−1. A nonzero form survives all the active groups on a line, so E≥g(S)+1. Since E≤ab−b=g(a−1), S≤a−2. For S=1, E−p≥a. For 2≤S≤a−2, E−p≥S a by S(a−S−1)≥a−2. Hence E−p≥S M. Using (2), p+z=k+|V| and E≥L, the projective dimension is at most

    Σ_i D_i − Σ_i q_i − Σ_{inactive i} D_i − 1.

For f=1, no overfull H_j can be a multiple of the sole active form: on such a group the coefficients λ_u applied to the k nonzero proportionality scalars could equal one prescribed scalar on at most k marks, since k independent forest differences would annihilate a nonzero k-vector otherwise. Thus at least s_j−k marks of that group, along with S≥k disjoint active marks, would kill the form separately on rows and columns, contradicting D_j=0. Thus h=0, no overfull line meets the active one, and its ordered-pair loss is bounded by Z per mark as before. Inactive crosses impose their full count because k=1 gives nonzero differences directly, and if k>1 the inactive forest estimate suffices. If k>1 there is just one active class of total size S≥2; all active intergroup and internal losses together are at most S(S−1)≤S·S·Z, as Z≥k−1≥1. The same dimension estimate holds. If k=1, say its group is i, allow the extra loss s_i(s_i−1)=q_i on its internal cells. Formula (2) then gives at most D_i−Σ_{j≠i}q_j−1, as E−p≥M when Z>0. This proves (1) for all nonzero supports, including stars with one active group. ∎

A zero right-hand side of (1) means that the common first-order perturbation is injective on the residual kernel. Block elimination in the original map yields local full rank; fixed-grid interpolation is applied only after assembling global rank. Neither feasibility of all global allocations nor the cases outside the stated hypotheses are asserted.
