# Multi-source normal transfer, two-level surplus, and a sharp limitation of single-target first-order repair

2026-12-02 JST research continuation, descriptive ID MULTI-TRANSFER-20261202. M (mathematical proofs) + C (exact finite regressions); Lean P, original Friedland conjecture O. These results concern actual Segre normals, not a replacement by unrelated generic subspaces. No claim of literature priority. Prior local record: GROUP-TRANSFER-20261202. Start ledger and index read both HTTP429; no latest concurrent results were available. A full solution is not claimed.

## 1. Setting

Over C let a,b,c>=3, r<=ab-a-b+2, r>=c, and partition the r labels into c nonempty groups G_h, sizes m_h<=min(a,b). These hypotheses cover balanced grouping of all ordered critical expected-r formats. For general pairs (x_i,y_i), put V=(span_i x_i tensor y_i)^perp, D=ab-r,s=a+b-2,N_i={M in V: M(x_i,-)=M(-,y_i)=0}, U_i=V->V/N_i. Then dim V=D, dim(V/N_i)=s. For any subset I let W_I=intersection_{i in I} N_i. For |I|=m<=min(a,b), dim W_I=max(0,Q(m)), Q(m)=(a-m)(b-m)-(r-m). This follows from quotienting by the factors in I and the generic independence of the other r-m rank-one evaluations. The last property follows by coordinate specialization, or successive choice of a rank-one point outside a proper linear span. All required finitely many open rank conditions can hold simultaneously.

The original annihilator is ker Q(Z), where Q(Z):V^c -> direct_sum_i V/N_i sends H to (U_i sum_h z_ih H_h)_i. Thus rank J=rc+rank Q(Z). At Z0 with z_i=e_h for i in G_h, Q0 is block diagonal with P_h=stack_{i in G_h} U_i, W_h=ker P_h, delta_h=max(0,Q(m_h)), delta0=sum delta_h. Its cokernel block dimension is kappa_h=m_h(m_h-1)+max(0,-Q(m_h)). With sigma=r(a+b+c-2)-abc, sum kappa=delta0+sigma. Denote by L_h the quotient onto coker P_h. If Q(Z0+eps Z1) is perturbed, the projected first variation is (L_g stack_{i in G_g} z1_ih U_i | W_h)_{g,h}. A nonzero k-minor of this map increases generic rank by at least k: use a pivot of Q0 and the Schur complement, whose first-order coefficient is this projected map. All previous identities are rederived here from the GROUP-TRANSFER setting; no Fourier or unproved local marked-seed premise.

## 2. Binary split: exact kernel including surplus and explicit triple-space bounds

For disjoint I,J,T with G_g=I union J and G_h=T, perturb the source toward h by 0 on I and 1 on J. The block of the projected derivative on W_T has kernel exactly W_T intersect (W_I+W_J). Indeed, L_g stack_{i in G_g} theta_i U_i H=0 iff there is M in V with U_i M=0 for i in I and U_i M=U_i H for i in J. This says M in W_I and H-M in W_J. Conversely such an M solves all equations. Its gain is dim(W_I+W_J+W_T)-dim(W_I+W_J). No assumption that the donor has zero kernel is needed. For a donor of zero kernel with no other recipient, this is also the exact non-infinitesimal transfer.

Here is a general two-sided integer bound for this gain when x=|I|,y=|J|,z=|T|, m=x+y+z<=min(a,b), m<=r. Specialize the m marked pairs to distinct simultaneous coordinate pairs by independent basis changes in A and B, which is possible at generic marks. The remaining t=r-m evaluations are generic rank-one evaluations L on the matrix coordinates. Before imposing L, let P_i be the coordinate space of matrices annihilating the corresponding group (I,J,T) in both directions and having zero at ALL m marked diagonal cells. For any nonempty collection of groups of total size u, their intersection has dimension p(u)=(a-u)(b-u)-(m-u). Let n0=p(m), and n12=p(x+y)-n0, n13=p(x+z)-n0, n23=p(y+z)-n0. These are the sizes of the coordinate supports common to exactly two of the three P_i. The actual W_i are P_i intersect ker L.

Set v=max(0,t-n0), e_ij=min(v,n_ij). The relation space R of triples in P_i summing to zero has 2n0+sum n_ij coordinates: each common-to-three cell has two independent values; each pair-only cell has one, with opposite values. Applying L to each component gives a relation in (C^t)^3 with sum zero. The common cells contribute rank 2min(t,n0). Modulo their image, the three pair-only sets give subspaces E_12,E_13,E_23 of a v-dimensional space, multiplied by the three edge difference vectors e1-e2,e1-e3,e2-e3. The rank of this sum is sum e_ij - tau, where tau=dim(E_12 intersect E_13 intersect E_23): an element of the kernel of the sum of the three edge contributions must have the same vector in all three spaces, with signs fixed. Any set of coordinate columns of L has rank min(t,number of columns) generically, since the corresponding minor can be made nonzero by taking coordinate rank-one evaluations. Therefore each E_ij has dimension e_ij, and any two sum to dimension min(v,e_ij+e_kl). The bounds on the common intersection are

    tau_lo=max(0,e12+e13+e23-2v)
    tau_hi=min_{pairs of distinct edges} max(0,e_ij+e_kl-v).

The dimension of the relation space on W_I,W_J,W_T is consequently

    2 max(0,n0-t)+sum_ij max(0,n_ij-v)+tau.

The projection of relations to W_T has image W_T intersect(W_I+W_J), and its kernel is W_I intersect W_J of dimension max(0,n0+n12-t). Put

    k0=2 max(0,n0-t)+sum max(0,n_ij-v)-max(0,n0+n12-t)
    dT=max(0,p(z)-t).

The exact split gain is dT-k0-tau; hence max(0,dT-k0-tau_hi)<=gain<=min(dT,dT-k0-tau_lo). If tau_hi=tau_lo it is fully determined. This proof explicitly does NOT treat the three rank-one-generated images as independent generic subspaces. The test below found no stronger lower bound than the previous all-off-diagonal single-source bound in the balanced range checked. This is a partial structural result, not a new full-rank theorem by itself.

## 3. Multiple donors to one target: exact grid formula and global bound

Choose a directed assignment f on any subset of source groups, with f(g)!=g. Every source is assigned to at most one target; many sources may share the same target. For i in an assigned G_g use z_i=e_g+eps theta_i e_f(g) with distinct theta_i within that group. For a given target h of size n with delta_h>0, quotient A,B by the factors in G_h, obtaining dimensions p=a-n,q=b-n. Let the k source groups assigned to h have sizes m_j; M=sum m_j. Their projected x and y spans are X_j and Y_j. Let T_grid=sum_j X_j tensor Y_j, of generic dimension d_grid.

The off-diagonal evaluations at (x_i,y_l), i!=l within each source group, produce actual projected derivative equations: (theta_i-theta_l)H_h(x_i,y_l), by subtracting the shared row functional from U_i and U_l. Since delta_h>0, the r-n diagonal pair evaluations are independent generically in the p*q-dimensional quotient. The M source diagonals belong to T_grid. The other r-n-M generic pair evaluations are independent modulo T_grid until the quotient is filled, by the spanning property of rank-one pairs. Thus the span of all diagonals plus all source off-diagonals has dimension min(p*q,d_grid+r-n-M). Subtract r-n. The rank of the off-diagonal equations on W_h is EXACTLY

    rho_h=min(delta_h,d_grid-M).                         (A)

This is an exact generic rank for the selected equations, not necessarily the entire projected derivative. If delta_h=0 take rho_h=0. All receiver blocks act on disjoint W_h and use disjoint rows (sources assigned to one target only), so the projected derivative has rank >=sum rho_h, and generic corank J<=delta0-sum rho_h. The same finite set of open conditions can be met simultaneously across all receivers, even if their own local coordinate specializations differ. No divisibility assumption.

Several explicit lower bounds on d_grid, and hence constructive upper bounds on corank:

* If M<=max(p,q), the source spans on that larger axis are jointly independent, so d_grid=sum min(m_j,p)min(m_j,q). The same applies to any chosen subset of the donors (ignore other donor equations). Optimize subsets with a bounded knapsack.
* For two donors, write u_i=min(m_i,p),v_i=min(m_i,q). Their tensor-product spaces intersect in (X1 intersect X2) tensor (Y1 intersect Y2), as follows from bases adapted to the two intersections. Hence d_grid=u1*v1+u2*v2-max(0,u1+u2-p)max(0,v1+v2-q), exactly for generic pairs. No restriction on their combined sizes.
* For any subset of donors, choose coordinate rectangles of dimensions min(m_j,p) by min(m_j,q) in a p-by-q grid. Their union area is a lower bound on generic d_grid by this actual coordinate specialization and nonvanishing of a rank minor. If the rectangles are disjoint and m_j<=min(p,q), rho_h>=min(delta_h,sum m_j(m_j-1)). In particular for k uniform donors of size m, disjoint placement is possible when k<=floor(p/m)floor(q/m). For two sizes m and n, allocate k rows of bands of height m and the remaining floor((p-k*m)/n) bands of height n, using floor(q/m) or floor(q/n) disjoint rectangles in each respective band. The alternative transpose is allowed. The coefficient witnesses for generic diagonal independence need not be the same specialization as the rectangle rank witness, since their nonempty open sets intersect in the irreducible factor parameter space. This distinction is essential.

Choose the maximum of these certified gains per receiver (using subsets as appropriate) and any assignment; global bound still holds. In scan.py start from the previous maximum-weight derangement and repeatedly reassign one source whenever the certified total gain strictly increases. Finite termination is automatic, since gains are nonnegative integers bounded by delta0; the implementation additionally caps passes. This is not claimed to optimize all assignments. If total gain=delta0 it proves the target rank by an exact construction, not by counting independent unstructured equations.

## 4. Explicit general width band, arbitrary a and b, no r divisibility

For EVERY integer a>=5,b>=4a^2, choose an integer v with ceil(a/2)<=v<=a and v=ab mod 2. Write s=a+b-2, C=(ab+v)/2-s, D0=s+C, L=floor(v C/D0), r=2C-L. Then

    grank_C(a,b,C)=r=ceil(abC/(a+b+C-2)).                (B)

Proof: D0>2s follows from (a-4)b>4a-8-v; D0<ab; hence C>s>=b and C<=B=(a-1)(b-1). Since ab=2D0-v, expected r=ceil(2C-v C/D0)=2C-L. Also C/D0>1/2, v>=3 so L>=1. The identity L=v-ceil(vs/D0) and vs/D0>2v/a>=1 (since a(a-2)>v) imply L<=v-2, and when v=a imply L<=a-3. Thus in every case 1<=L<=a-3. Balanced group sizes are L singles and t=C-L doubles. A singleton has defect Q(1)=s-v+L=q0, while a double has Q(2)=q0-s+2<=0. Also q0>=b-1>0. Put k=ceil(q0/2), so k<=(a+b-3)/2. The number of doubles is sufficient to assign k distinct doubles to every singleton: indeed

    2t >= (a-2)b+v-4a+10
    2t-(a-3)(a+b-3)>= b+v-a^2+2a+1>=0.

For any singleton, the quotient grid is (a-1) by (b-1), and it contains floor((a-1)/2)floor((b-1)/2)>=b-2>=k disjoint 2-by-2 rectangles. Apply section 3. The k doubles contribute rank min(q0,2k)=q0 and kill every singleton; all doubles have zero initial defect. Remaining doubles need not be perturbed. Thus generic corank zero at expected r. Parameter-count lower bound proves equality. END.

This is a band for every sufficiently large second dimension, with multiple third-axis widths (all allowed parity v), not a finite-case extrapolation. It has r=2C-L with 1<=L<C and thus is outside the old divisibility r multiple of C. Earlier results might cover these forms by other methods. It does not imply the conjecture for arbitrary widths C. For a=5,b=100,v=4, C=149,r=296, a nonmultiple of all axes. The special choice v=a-(a(b+1) mod 2) gives L=a-3 at this threshold, but (B) does not require that specialization.

## 5. A general impossibility theorem for ANY one-target-per-source first variation at perfect nonintegral balanced forms

Let the ordered critical format be perfect: sigma=0. Let r=cm+t with 0<t<c and take balanced groups of sizes m and m+1. Assume all Q(m_h)>0. Then NO third-factor first-order perturbation in which each source group acts on at most one other target group can remove the entire initial defect. This concerns the FULL projected first variation, including all its surplus rows, not just the chosen off-diagonal equations. It does not assert a defect for the original variety or higher-order perturbations.

Proof: Since all q_g>0, kappa_g=m_g(m_g-1) and sum kappa=delta0 (perfect). Every nonzero W_h needs at least one source, so with c sources and c targets any full repair must be a bijection. Each target's allocated rows must have dimension at least delta_h. Equality of total row/column budget forces equality at every target. Put A=m(m-1),B=m(m+1),u=t/c. From perfection D=s r/c, so q_m=A+su>A and q_(m+1)=B-s(1-u)<B. To match the multiset {A,B} we must have q_m=B,q_(m+1)=A, giving su=2m,s(1-u)=2m. Hence s=4m,u=1/2. But r/c=ab/(s+c)<a/2 because b<=c and a>=3. Thus a>2m+1 and s>=2a-2>=4m+2, contradiction. Diagonal perturbations within a source give zero projected action on its own W_g and do not change this argument. END.

For instance (7,10,10;r28) has perfect budget, sizes 2 and 3, target defects 14 and 3, capacities 2 and 6. Many-to-one cannot fix this by itself. A genuine further step must couple one source simultaneously to several targets, allow different perturbations of the other factors, or prove success of higher Schur terms. This is an exact global obstruction for the specified one-target method.

## 6. Executed verification and limits

Python/NumPy/SciPy exact modular elimination; no floating point rank computations. `verify.py`: 15 formats x GF1009/GF1013 = 30 cases. 2482 binary split projected ranks equaled the exact intersection formula and obeyed bounds; 1794 had equal integer endpoints, zero improved the previous one-source offdiagonal bound in these cases. 1122 multi-source grid evaluations, 708 exact one-axis-disjoint formulas. 20 full literal Jacobian comparisons for strengthened permutation method. No false general position assumed for triple intersections.

`scan_first.py`: 4029 critical formats (3<=a<=12,a<=b<=22,b<=c<=min((a-1)(b-1),45)); exact integers, prior one-to-one 367 zero bound; reassignment with one-side/two-source bounds 144 additional zero bounds, 2837 improvements. `scan.py`: added rectangle packing, 265 additional zeros (632 total), 2837 improved vs old; maximum gain improvement 187. Binary split lower bound had 0 improvements vs old on all 4029. The counts compare ONLY these specified constructions, not all preceding methods/literature or a fraction of the infinite conjecture. `scan.log` includes the 265 shapes. `verify_global.py`: 10 of these shapes x both primes, all 20 projected derivatives have full rank delta0, all 20 reduced operators full rank, 18 original literal Jacobian comparisons (the largest 10x10x12 case reduced-only). Some eps=1 specializations do not attain the bound; eps=2 succeeds for 10x10x12. These 20 examples are independent regressions, not the proof of 265 shapes or theorem (B).

`arithmetic.py`: 9144 large-width band parameter checks (5<=a<=100, seven choices of b including >10^9); 9092 nonmultiples of all three axes. 4618 perfect nonintegral all-positive balanced forms tested the arithmetic obstruction (4<=a<=50,a<=b<80,b<=c<=min(B,3b)). These are arithmetic checks of the general proofs, not newly solved open formats. Actual proof covers all a,b,v in section 4, and all perfect cases in section 5.

References: S. Friedland, On the generic and typical ranks of 3-tensors, LAA 436 (2012) 478-497, https://arxiv.org/abs/0805.3777 ; Abo-Ottaviani-Peterson, Induction for secant varieties of Segre varieties, https://arxiv.org/abs/math/0607191 ; Ranks of tensors: geometry and applications, https://doi.org/10.1007/s40574-025-00472-9 (background/classification, not a source for the new transfer formulas). Literature novelty not exhaustively verified. Lean/lake not available; no official acceptance, no PR change. Latest ledger could not be read at the start; final retry reported separately. Original conjecture unresolved. Next priority: genuinely multi-target simultaneous maps, especially perfect nonintegral all-positive case; merely increasing multi-source examples cannot solve all formats.
