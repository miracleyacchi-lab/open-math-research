# Friedland continuation: masked evaluations recover the non-gauge surplus

2026-12-03. Mathematical proofs below, finite-field regressions separately. No GitHub access. The original universal conjecture remains open in this research. This work uses the grouped normal-space setup and the earlier binary-split upper/lower bound in `FRIEDLAND_MULTI_TRANSFER_20261202.zip` / `FRIEDLAND_GROUP_TRANSFER_20261202.zip` and the previous multi-source Hall manuscript. It does not assume the prior Hall theorem or unproved generic independence of subspaces.

## 1. Setup

All vector spaces and bilinear forms below are over an infinite field of characteristic zero (for the generic rank conclusion, C). Take r pairs (x_i,y_i) in A x B, dim A=a, dim B=b. Put s=a+b-2, D=ab-r, and let V be the space of forms H satisfying H(x_i,y_i)=0 for every i. For a generic configuration dim V=D. Define N_i={H in V: H(x_i,B)=H(A,y_i)=0}, W_I=intersection_{i in I}N_i. For |I|=m<=min(a,b), put Q(m)=(a-m)(b-m)-(r-m), delta_m=max(0,Q(m)), ell_m=max(0,-Q(m)). Generically dim W_I=delta_m: quotient by the marked rows and columns, and use independence of up to the full ambient dimension of generic rank-one evaluations. This independence follows by choosing coordinate cells for a nonzero minor, and using a nonempty Zariski-open condition.

In the grouped third-factor degeneration, with groups indexed by g, z_i=e_g for i in group g. After all r pair evaluations have been imposed, a dual form is a tuple (H_g) in V^c. Its initial kernel is the direct sum of W_g. For each i let U_i be the contraction map on V, with kernel N_i; choose its image as codomain. When Q(1)>0, dim image U_i=s. For a group g of size m_g, P_g=stack U_i, i in g. The kernel dimension is delta_{m_g}, and its cokernel dimension is

kappa_g=m_g*s-D+delta_{m_g}=m_g(m_g-1)+ell_{m_g}.

The first term counts off-diagonal gauge equations; the second term is the non-gauge surplus. No assumption that either term suffices on its own.

## 2. Exact three-normal-space binary split gain

Let I,J,T be disjoint nonempty sets of labels, of sizes x,y,z, with M=x+y+z<=min(a,b) and r>=M. Let t=r-M and P(u)=(a-u)(b-u)-(M-u). Define

    n0=P(M),
    n12=P(x+y)-n0,
    n13=P(x+z)-n0,
    n23=P(y+z)-n0,
    v=max(0,t-n0), eij=min(v,nij),
    tau=max(0,e12+e13+e23-2v),
    k0=2max(0,n0-t)+sum_ij max(0,nij-v)-max(0,n0+n12-t).

Then the generic gain of binary transfer from I union J to T is exactly

    rank[W_T -> V/(W_I+W_J)] = max(0,P(z)-t)-k0-tau.     (1)

Proof. Use independent coordinate pairs for the first M labels. This is a change of bases at a generic point. Kill all M marked diagonal cells. Before imposing the remaining t evaluations L, denote by P_1,P_2,P_3 the coordinate spaces avoiding the rows and columns of I,J,T respectively (not the scalar function P(u)). A form in all three is supported on n0 cells. A form in exactly two of these coordinate support sets is supported on nij cells. These four disjoint cell sets are all cells that can contribute to a relation among P_1,P_2,P_3. The relation space of triples summing to zero has dimension 2n0+sum nij: two free components per common cell and one per pair-only cell. Applying L to each component imposes image rank 2min(t,n0) from the common cells. Modulo the common image, the images Eij of the pair-only supports lie in a v-dimensional quotient. The pair differences are e1-e2,e1-e3,e2-e3 in the two-dimensional sum-zero subspace. The sum of their three tensor-product images has rank sum dim Eij - dim intersection Eij: a relation is precisely one vector in all three Eij, up to signs.

The rank of the common image is min(t,n0) generically, and dim Eij=min(v,nij) generically, by independence of coordinate rank-one evaluations on the union of those supports. The lower bound on the common intersection is tau by codimension subadditivity. It is attained, as follows (this is the point left open by the earlier triple-space estimate). If t<=n0, take t distinct common coordinate evaluations; v=0. Otherwise first choose n0 coordinate evaluation rows for all common cells. Pair-only images have zero in these initial rows. Modulo the common image, such vectors identify with their last v coordinates, even if the common cells have nonzero evaluations in the final rows. Choose three coordinate support subsets Sij of {1,...,v} of sizes eij and with triple intersection of size tau: take complements of sizes v-eij whose union has size min(v,sum(v-eij)). In each remaining sample row, for every inactive pair-only set (row index not in Sij), set both factors' coordinates on the corresponding third group to zero. This kills that entire pair-only block, because its cells lie in that third group x third group, third group x outside, or outside x third group, with marked diagonals deleted. The outside coordinates and all active group coordinates are unrestricted. For one fixed pair-only block its selected rows can attain rank eij: use coordinate evaluations at distinct allowed cells; restrictions on other groups do not affect this block. Each such rank condition is open and nonempty on the same irreducible product of coordinate subspaces, so all three hold together. The three image spaces are then exactly the coordinate spaces Sij. Thus the lower bound tau is attained, and the rank of the relation constraints is generically maximal (a rank condition for a fixed coordinate relation space). This argument does not require the dimensions of each W_i at the special evaluation witness to be generic. The relation-rank condition and the individual generic dimension conditions can be imposed simultaneously on the whole irreducible pair parameter space.

Consequently the relation space for W_I,W_J,W_T has dimension 2max(0,n0-t)+sum max(0,nij-v)+tau. Projection to W_T has kernel W_I intersect W_J, of generic dimension max(0,n0+n12-t). Its image is exactly W_T intersect (W_I+W_J). Subtraction proves (1). In a grouped tangent degeneration with source I union J, choose coefficients 0 on I and 1 on J. The projected derivative kernel on W_T is precisely this intersection: the unknown source component G must lie in W_I and G+H in W_J. This identifies (1) with the actual binary transfer rank, not a heuristic dimension count.

## 3. General masked multi-source theorem (all non-gauge surplus for one receiver)

Let a,b>=3, r<=ab. Let T be a nonempty receiver group of n labels with delta=Q(n)>0, and G_1,...,G_k disjoint nonempty source groups of sizes m_g>=2, disjoint from T. Require

    M=n+sum_g m_g <= min(a,b), t=r-M >=0;
    ell_g=max(0,-Q(m_g)), sum_g ell_g <=t;
    ell_g <= floor(m_g/2)*(b-m_g-n) for all g;
    ell_h <= m_h*(b-m_h-m_g) for every h!=g.              (2)

These are sufficient, not necessary. Then for generic pairs and any fixed distinct scalars theta_i within each source, the simultaneous transfer on W_T has EXACT rank

    min(delta, sum_g [m_g(m_g-1)+ell_g]).                 (3)

In particular all surplus is available, not just off-diagonal evaluations. No restriction that the source kernels vanish. Symmetric conditions with a,b interchanged also suffice. No assumptions about abstract random subspaces are used.

Define transfer concretely: for H in W_T, compatibility with source g means there is G in V with G+theta_i H in N_i for every i in g. Equivalently the stacked tuple (theta_i U_i H)_i is zero modulo image P_g. The upper bound in (3) follows from delta and the generic cokernel dimensions in section 1.

### 3.1 Special witness and image ranks

Use coordinate pairs for all M marked labels. Work in the space P0 of ab-M matrix coordinates excluding the M marked diagonals. Impose t further rank-one evaluations L. For each source g reserve ell_g of those rows (mutually disjoint), and let each reserved evaluation x tensor y have x supported on the m_g source rows and y supported outside its source columns. Other evaluations are unrestricted. All factors range in an irreducible affine parameter space. Let A_g be the coordinate space avoiding all rows and columns of g (within P0). It has dimension d_g=(a-m_g)(b-m_g)-(M-m_g), so ell_g=max(0,t-d_g). The image L(A_g) is zero on the ell_g own reserved rows. It equals the ENTIRE coordinate subspace zero on these rows, for general factors in the restricted parameter space. Indeed, for any h!=g the ell_h rows can choose distinct cells with row in h and column outside both g and h, of which there are m_h(b-m_h-m_g). Different h have disjoint row sets. The remaining unrestricted rows can select distinct other cells of A_g: d_g>=t-ell_g. These selections certify a nonzero minor of rank t-ell_g. Such choices are used only to prove open nonemptiness; they need not be the same as other witnesses.

Let P_T be the space in P0 avoiding the n receiver rows and columns, of dimension delta+t. The restriction L|P_T has full row rank t. For each g choose its ell_g reserved rows as coordinate evaluations in its group rows and outside both g and T columns; enough distinct cells exist by (2). Other rows fill remaining cells. Again this is an open nonempty condition. Thus W_T=P_T intersect ker L has dimension exactly delta and V has dimension D in the special construction.

### 3.2 Compatibility equals explicit constraints on H

At the coordinate labels, for i in source g the unknown G must be equal to -theta_i H on row and column i. Distinct theta_i force H(i,j)=0 for all ordered distinct i,j in that source. These m_g(m_g-1) cross-cell conditions are necessary. Conversely, assuming them, assign G=-theta_i H on each source row and column i, and G=0 on the rest. The assignments agree at all intersections because the cross cells and marked diagonals are zero. Call this G^0. All extensions preserving the specified rows/columns and marked diagonals are exactly G^0+A_g. At a reserved evaluation for g, L_row(G^0)=-sum_{i in g}theta_i x_i H(i,y), where L_row(H)=sum_{i in g}x_i H(i,y)=0 already. The exact image statement L(A_g)=the vectors zero on the own reserved rows shows that one can adjust G^0 to lie in ker L if and only if these ell_g weighted equations vanish. The remaining ambiguity of G is dim ker(L|A_g)=max(0,d_g-t)=delta_{m_g}. Thus all non-gauge surplus has an explicit evaluation representation for this restricted configuration.

### 3.3 Exact independence on receiver

On P_T, the cross-cell equations of all sources use mutually distinct coordinates. For each g and each of its ell_g reserved rows choose x=e_i+e_j for two distinct source indices and y=f_v outside source and receiver columns. For each v use disjoint pairs of source indices; there are floor(m_g/2)(b-m_g-n) choices. By (2) all ell_g rows can use two distinct cells per row with no overlaps, and none overlaps any cross cell. The ordinary evaluation and the weighted evaluation for this row are independent on its two coordinates, because theta_i != theta_j. Together with all cross equations these account for sum_g m_g(m_g-1)+2sum_g ell_g distinct coordinates. The unrestricted t-sum ell_g evaluations fill the remaining coordinates up to saturation, proving that the combined equations have rank min(delta+t, t+sum_g(m_g(m_g-1)+ell_g)). Nonvanishing of the witnessing minors is open. The image-rank conditions of 3.1 and this rank condition therefore hold simultaneously on the irreducible restricted parameter space. On W_T the additional rank equals (3).

### 3.4 Passage to generic pairs

Use the literal compatibility linear system in variables H,G_1,...,G_k in the full ab-dimensional form space: all diagonal and contraction equations just specified have polynomial coefficients in the pair factors. At the special witness its kernel dimension is delta-min(delta,sum kappa_g)+sum delta_{m_g}. Generic kernel dimension is at most this by the minor criterion. At general pairs all individual W dimensions are as in section 1; the same compatibility system has dimension delta-(transfer rank)+sum delta_{m_g}. The generic upper bound on transfer rank from the cokernel dimensions now gives equality (3). This step does not rely on preservation of the separate individual N_i dimensions at the special witness. End proof.

## 4. Consequences for actual tangent matrices

Partition r labels into c third-axis groups. Initially give each z_i its group's coordinate vector. Set Delta=sum_g delta_{m_g}. Assign each source group to at most one distinct receiving group, using distinct within-source theta. For each receiver with positive deficit, if its cluster satisfies (2), use (3). The projected first variation has disjoint rows (source cokernels) and disjoint receiver columns between clusters; thus

    generic Jacobian corank <= Delta - sum_h min(delta_{m_h}, sum_{g->h} kappa_g).   (4)

Even if a group is both a source and a receiver, this first-order assertion holds: at z_i=e_g+epsilon theta_i e_h, choose pivot rows and columns of the initial linear system. In the Schur complement the first-order term is precisely the map from the initial kernel to the initial cokernel, so any nonzero minor raises rank by that many. This is a one-variable polynomial nonvanishing argument. Each cluster's generic property holds on the whole irreducible parameter space, even with overlapping labels between different local witness constructions; finitely many open conditions can be intersected. If the right side is zero, the Jacobian of the r-term sum map has full row rank at some point. Over C the polynomial map is dominant, so the generic rank is at most r; with r=ceil(abc/(a+b+c-2)) the dimension lower bound gives equality. In an acyclic arrangement with zero-deficit sources, (3) directly gives the exact kernel of the finite perturbation at epsilon=1, no higher-order argument needed.

### 4.1 Pairs-to-singleton theorem (stated in chat)

Let q=D-s, 1<=q<=s-2, k>=1, 2k+1<=min(a,b), ell=s-q-2<=b-3, k*ell<=r-2k-1. For one singleton T and k double sources, delta=q, each ell_g=ell and kappa_g=s-q. The remaining cross-source condition in (2) is ell<=2(b-4) if k>=2: then b>=5, and b-3<=2(b-4). Therefore (3) yields min(q,k(s-q)). This can use nongauge surplus from every double source, including when ell>0. It is not a proof that the same construction works for arbitrary donor/receiver ratios.

### 4.2 Infinite exact perfect-format family

Fix k>=1, a,b>=3 with a<=b and 2k+1<=a. Suppose s=a+b-2=(k+1)u, u>=2, and ab=(2k+1)(L+u) with positive integer L. Put r=(2k+1)L and c=(k+1)L. Assume b<=c<=(a-1)(b-1). Then

    r(s+c)=abc,
    D=(2k+1)u, q=ku, ell=u-2, kappa_2=u.

Since u<=b-1, ell<=b-3. Also r-2k-1>=k*ell: equivalently ab>=(3k+1)u+1. If k=1, ab-2s=(a-2)(b-2)>=1. If k>=2, a,b>=5 so ab-3s=(a-3)(b-3)-3>=1, and (3k+1)u<=3s. All hypotheses hold. Partition the r labels into L clusters, each one singleton receiver and k disjoint double sources. Give each cluster k+1 independent third basis directions, with receiver z=e_h, double source z=e_g and e_g+e_h. Each source has zero kernel, and the receiver is killed by k*u=q equations by 4.1. Open intersection across clusters gives full Jacobian rank. Therefore generic complex rank is exactly r. When u>2, the total number of cross-only equations is 2kL < kuL=Delta, so the nongauge surplus is essential for this grouping. This establishes an unbounded family of proofs by this method, not a claim of a previously unknown classification result.

Examples (a,b,c;r;k): (4,6,8;12;1), (5,6,9;15;2), (7,7,16;28;3), (9,13,45;81;4), (11,15,66;121;5). Infinitely many for each fixed k: for example choose a=2k+1 if k>=2 (a=6 for k=1), and b congruent to 2-a modulo k+1, sufficiently large, with ab divisible by 2k+1. For k=1 choose b even; for k>=2 a=2k+1 ensures the divisibility. Then c=(k+1)*(ab/(2k+1)-u)=(k+1)*ab/(2k+1)-s; for fixed a>=5 the coefficient in b is at least k (for a=2k+1, c=k*b-a+2), hence b<=c for sufficiently large b; c<=(a-1)(b-1) also follows for large b. The result extends to lower c with the same expected r by projection, but no arbitrary-width assertion is made.

## 5. Verification and limitations

`verify.py`: uses actual generic and masked pair factors; computes exact nullspaces over GF(1009) and GF(1013). Completed 24 triple-space formula tests, 52 format/prime star comparisons (each tested at both a masked and a generic configuration), 150 image/mask donor checks, 62 actual global cluster checks across 10 format/prime combinations, and 6 literal full Jacobian checks. The two largest formats are verified by exact compatibility elimination of their actual factors, not literal dense abc-row Jacobians. `general.py`: 54 additional arbitrary-size source format/prime cases, each checked at both masked and ordinary generic configurations; 26 have positive nongauge surplus and 42 have at least one positive-kernel source (categories overlap). No errors in these completed runs. See logs. `base.py` is the previous local GROUP_TRANSFER verifier, included as a dependency. All finite tests are regressions, not the proof of the general theorems.

The local constructions require total distinct marked labels M<=min(a,b), and each source is assigned to only one receiver in (4); some configurations still fail these restrictions. In a perfect format with all initial group deficits positive and unequal sizes, the previously identified one-receiver-per-source capacity obstruction can persist. The theorem does not supply a general simultaneous transfer to multiple receivers nor a proof for arbitrary cyclic dense mixing. It therefore cannot close the original Friedland conjecture. Next step is to split the nongauge equations into independently routable blocks (not just the gauge part), or find a different generic global construction. The exact three-space formula and all-surplus star formula provide constraints and tools for that step.

`NonGaugeTransfer.lean` contains algebraic compatibility lemmas and the exact family budget identity; this is a Lean candidate for PART of the proof only, not the official problem statement or full geometric proof. Lean/lake not installed in this execution environment; no compilation or official checker acceptance claimed. No GitHub communication. No new external literature searches performed in this continuation; the prior manuscripts identify Friedland, arXiv:0805.3777, and Abo-Ottaviani-Peterson, arXiv:math/0607191, for problem/background. Novelty relative to literature has not been established.
