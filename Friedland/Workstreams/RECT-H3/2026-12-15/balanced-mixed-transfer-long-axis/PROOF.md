# Balanced genuine mixed transfer up to the entire long input axis

**Theorem.** Work in strict rectangular H3, with notation and first-order transfer of [exact-mixed-transfer-rank](../exact-mixed-transfer-rank/PROOF.md), especially §§1–3. Let 1≤s<a, 1≤d≤a and

    g(s)<E≤g(s+1),   M=ds+v≤b,   (d−1)(a+b−d+1)≤r,

where v of d nonempty groups have size s+1 and all others size s. Here L=a+b−2, r=ceil(abc/(L+c)), E=ab−r, g(t)=t(L−t+1), D_i=max(0,E−g(s_i)) and q_i=s_i L−E+D_i for group size s_i. Then the generic nullity is exactly

    max(0, dE−ML, max_i [D_i−Σ_{j≠i} q_j]).                       (1)

This is a statement about the actual simultaneous mixed transfer, including its noncross components, not a claim about arbitrary global allocations. No restriction M≤a or small excess M−a is imposed.

**Preliminaries.** The three lower bounds are automatic. If v=d the domain is zero, so take v<d. Here a≥2s+1: the increasing function g on [1,a−1] has

    g(a/2)−abL/(L+b+1)=(a/2)[b+(a/2−1)(a−1)]/(L+b+1)>0,

and E≤abL/(L+b+1). The determinantal dimension count and the stated hypothesis ensure that generic W contains no nonzero form of rank <d. Thus sb<E≤(a−d+1)(b−d+1), so d≤a−s.

Use the cited kernel parametrization with only the M second vectors normalized as independent coordinate columns. The first vectors x_u are full spark in dimension a. Since each size is at most a, all single-group equations and dimensions are unchanged. The v larger groups are overfull V; of the smaller ones, k≥1 are active F, the others inactive. Write Y for the quotient of the formal k+v symbols, dimension p, U for the span of active symbols there, dim U=f. Set

    z_F=k−f,   z_H=v−p+f,   z=z_F+z_H=k+v−p.

At each active mark use w_u=F_i, at each overfull mark use w_u=H_j−λ_u F. Denote the number of zero overfull vectors by h. As in the cited §§2–3, h≤z, and if R counts independent equations beyond the M frozen diagonals per form, the projective dimension for each stratum on generic pairs is at most

    pE−R+p(z−h)−1.                                                (2)

Here the p forms in the span have the same determinantal exclusion and each free pair costs p, exactly as there. If f=1 then k=1: otherwise the common form would vanish separately on at least 2s≥s+1 marks, impossible by E≤g(s+1). Also when f=1 no H_j is in U: otherwise at most one mark in that group could have w=0, forcing separate vanishing of F on at least s+s≥s+1 marks. Thus h=0 in this case.

## 1. Column count

Let A₀=ks+v(s+1), n₀=d−k−v. The ideal count is

    R₀=A₀ L+n₀ s(s−1).

An owned column y first quotients the x space by x_y for its frozen diagonal. If w_y is nonzero, the column equation costs a−1 and quotients Y by w_y; a zero overfull mark loses this a−1. Inactive columns do not quotient Y. Let a′ be a−1 or a for owned or unowned columns. Each remaining row equation is a projected coefficient direction tensored with its x_u. The row list is:

- unowned column: all A₀ active and overfull rows;
- active or overfull column: all A₀ rows except y, replacing rows of y's own active group by their cross differences λ_u−λ_y if y is active;
- inactive column: all A₀ plus s−1 cross differences of its own group.

This is precisely elimination in the true equations of the cited §1. Including even zero rows in this ideal count, the totals are R₀.

Write U′ for the image of U in the column quotient, f′=dim U′ and j′ for the dimension modulo U′. Split rows as internal (in U′) and external (nonzero modulo U′). Each external group is an entire overfull group of size s+1, since an overfull y's own group is internal. Let j′+t be the number of external groups. Their coefficient directions modulo U′ repeat by group and span dimension j′. Put ε=1 if y is overfull with H_y outside U (using H_y for the group symbol), and 0 otherwise. Then

    j′=v−z_H−ε,     0≤t≤z_H.

Indeed if ε=1 at most v−1 groups are external. Also t≤a−s−2: when k≥2 this follows from v≤d−2; for k=1, all H are outside U, so for v>0 either ε=1 and at most v−1 groups are external, or j′≥1 and again t≤v−1.

For external rows after projection modulo U′, take j′ independent groups as pivots, each contributing s+1 rows. For internal rows take f′ independent projected active groups, each contributing s rows (the active group of y, if any, has vanished and is never a pivot). In either layer, if the pivot size is m, one can keep additionally up to a′−m arbitrary other nonzero rows from that layer. Indeed quotient the x space by these additional x vectors; in each pivot group the m remaining x vectors stay independent by full spark, and the different groups have independent coefficient directions in the relevant layer. Then the additional rows are independent by their own x vectors. The two rank lower bounds add by projection modulo U′.

Thus the external loss is at most

    max(0,t(s+1)−(a′−s−1)) ≤ st.


## 2. Internal losses

The internal zero rows are bounded by s(z−t), except that when k=f=1 the s−1 own crosses in each active column are charged separately. Here are the details. There are z_H+ε−t internal overfull groups. Among these, at most z_H−t have H in U, since when ε=1 the extra internal group H_y is outside U. For any overfull group with H in U, all w are in U. Use the independent forest differences of the cited §3; these hold in the original coefficient coordinates, simultaneously for every choice of forests. In particular:

- With no nonzero w_y removed, the zero overfull marks contribute at most z_H−t group representatives and their within-group forest has at most z_F edges. Inactive cross differences vanishing in this column can be adjoined to that forest (a star), still with at most z_F edges.
- If w_y lies outside U, an overfull row lost on projection either was zero or lies on its line. These rows are in at most z_H+1−t internal groups, and their within-group forest differences belong to the z_F-dimensional active kernel, since the line meets U trivially. Excluding y gives at most z−t losses.
- For a nonzero w_y in U one has f≥2, except for the already separated single active case. Let k′ active groups lie on this line. Among overfull marks on it or zero, let n count the marks and m count represented groups; m≤z_H−t. Let γ be the number of own cross rows projected to zero if y is active, zero otherwise. In the k-dimensional active coefficient space the k′ coordinate axes, n−m overfull forest differences and γ cross differences all lie in the inverse image of the line, of dimension z_F+1<k. Modulo these axes the differences are generic, since any active group's missing coordinate is among the axes. Hence k′+(n−m)+γ≤z_F+1. If y is active, losses are s(k′−1)+n+γ≤s(z−t). If y is overfull with k′=0, losses are n−1≤z−t. If y is overfull with k′>0, then n≥1 and losses are sk′+n−1≤s(z−t).

When k=f=1 an active column has only its s−1 own cross losses, because every overfull H lies outside U.

The ideal number N of internal rows is the column's list size minus (j′+t)(s+1). By §1 the internal loss is at most the larger of the zero count and

    N−sf′−(a′−s).

For unowned columns this expression is s(z−t)+z_H−t−(a−s)≤s(z−t). For active or inactive columns it is

    s(z−t)+z_H−t+2s−a.

For overfull columns it is at most this last quantity plus ε: f′=f when ε=1, and f′≥f−1 otherwise. In all cases z_H−t+ε≤v, because ε=1 requires a nonzero image modulo U. When k=f=1, for every non-overfull column t=z_H, so any loss beyond sz apart from the separate own crosses can occur only at overfull columns.

Combining both layers, the row loss is at most sz per unowned column, and at most sz+z per owned column, since a≥2s+1. The extra is needed only for v≥a−2s+1, since z_H−t+ε≤v. In the single active case add s(s−1) overall for its own columns.

## 3. Absorption

First take f≥2. By §§1–2,

    R≥R₀−sbz−h(a−1)−Bz,

where B=0 if v≤a−2s and B=M otherwise. Compare with the virtual value E₀=ML/d. We claim E₀−sb≥B+a−1. For B=0 this follows from s(a−2)≥a−1 if s≥2; for s=1 and v>0 use vL/d≥1. For s=1,v=0 there are no overfull groups, h=0 and p≤d−1≤a−2 whenever z>0, which suffices in place of a−1. If B=M, then a−2s+1≤v≤d−2≤a−s−2 forces s≥3. Since b≥ds+v and a−2+v≥d,

    E₀−sb−M−(a−1)
      ≥ s(s−2)−a+1+sv
      ≥ (s−1)a−s²−s+1 ≥ 0,

using a≥2s+1 and s≥3. As p≤a−1 this absorbs h(a−1)+p(z−h)+Bz. Also

    (p+z)E₀−R₀ = −n₀(E₀−g(s)) ≤ 0.

Consequently (2) is at most −1 at the virtual value. Its slope in E is p≤d, so at the real E it is at most max(0,dE−ML)−1. This compares numerical bounds, not strata of different geometries.

If k=f=1 use B=v(s+1), h=0, and replace R₀ by R₁=R₀−s(s−1) to account for the exceptional crosses. The relevant star bound is

    D_i−Σ_{j≠i}q_j = (v+1)E−R₁.

At E*=R₁/(v+1), it suffices when z>0 that E*−sb≥v(s+1)+p. Indeed p≤v, v≥1, and since b≥(v+1)s+v,

    E*−sb−v(s+1)−p
       ≥ s(a−2)−2v+[v(a−2+v)−s(s−1)]/(v+1)
       ≥ s(a−2)+[v(s−3)−s(s−1)]/(v+1) ≥ 0.

Here a−2+v≥2v+s−1 by v≤a−s−1. The final inequality follows immediately for s≥3 using a≥2s+1, and for s=1,2 using a≥4. If z=0 no absorption is needed. The same slope comparison (p≤v+1) now gives the star bound or zero, minus one. This proves (1). ∎


## 4. Arbitrary underfull sizes and all balanced splits

Under the same hypotheses on a,b,c,d,r and M≤b, formula (1) also holds when **all** D_i>0 with **arbitrary** group sizes. Indeed write m=max_i s_i; then a≥2m+1 as above. There are no overfull symbols. Use the same active/inactive conventions, with k active, p=f, z=k−p and h=0. The ideal count is now

    R₀=Σ_{active i} s_i L + Σ_{inactive i} s_i(s_i−1).

In an unowned or inactive column retain p independent active groups as pivots, each of size at most m. This omits at most mz rows, plus the inactive column's own at most m−1 cross rows. In an active column retain p−1 independent projected active groups among the other groups. This omits at most mz rows of other groups plus at most m−1 own crosses. In either case one can restore any m−1 nonzero omitted rows (or all if fewer) by first quotienting x by those rows, as in §1. Hence losses per column are at most the larger of mz and the number of zero directions.

When p≥2 the forest argument in §2 with no overfull rows gives at most mz zero directions: in an active column, if k′ groups share its line, k′−1+γ≤z, so the other groups on the line and the vanishing own crosses together cost at most m(k′−1)+γ≤mz. In an inactive column at most z star differences vanish. When p=1 and k≥2 the same inactive estimate holds; in an active column all S−1 directions vanish, where S is the total size of the active groups. As S≤km=m(z+1), this costs at most m−1 extra in each of S columns.

For z≥1 we have E−mb≥m(a−m−1)+1≥a−1≥p, absorbing the mbz lost rows and pz parameters in (2). If p=1 and k≥2 the extra S(m−1) is absorbed as well: the common form forces E≥g(S)+1, hence a≥2S+1. If S≥m, then

    E−mb−1 ≥ S(a−S−1) ≥ S(m−1).

If S<m, use instead E−mb−1≥m(a−m−1)≥S(m−1). Thus (2) is bounded by kE−R₀−1≤dE−ML−1. For z=0 and p≥2 the same bound is immediate. For p=k=1 only the sole active group's internal crosses are lost; (2) gives its star bound minus one.

In particular, for balanced group sizes differing by at most one, **all** positions of E are covered. Either every D_i vanishes, all are positive as in this section, or the two sizes straddle the cutoff and §§1–3 apply.
