# GCD-reduced real residue packets and two-axis graph enlargement

2027-01-01 JST. Immutable geometric/arithmetic guard enlargement to UNIFORM-Q-PACKET-CONSUMER.md SHA38f0be5f5dc6e8fbe97a009ec01436cc0f1c858b905a620437357bceec37b10e and SYMBOLIC-Q-SKEW-ADDENDUM.md SHA080bd9c26bdf7f2726f1691001270ae11bc8177f995b675b02893f60f8787cf6. Requires those independently accepted and independent audit of new split. No duplicate matrix computation. Exact finite conditional guard, no claim all shapes pass or true rank defect on failure.

## 1. Minimal perfect packet via gcd

For fixed q>=3 and H=qs+r, 0<r<q, let d0=gcd(q,r), k*=q/d0,l*=r/d0. Since r k*=q l*, a group of k* true quotient blocks (each dimension r) and l* true extra normal sources (each width q) is perfect. All local graph data in UNIFORM-Q-PACKET-CONSUMER §2–3 work literally on any k,l; balanced mode masks and common coefficients yield rank min(q l,r k), not requiring k=q,l=r. 
For global middle t=Ks+b with b<K, need residual min(q b,r K). If q b<=r K, write b=p l*+b0,0<=b0<l*. Use p full minimal packets, then b0 extras on k0=ceil(q b0/r)≤k* groups (if b0>0). Total groups p k*+k0=ceil(q b/r)≤K, residual full q b columns. If q b>=r K, write K=p k*+k0,0<=k0<k*. Use p full minimal packets, then k0 groups with l0=ceil(r k0/q)≤l* extras; total extras ceil(r K/q)≤b. Residual full r K rows. All actual packet properties independently nonempty on generic common labelled core as before, disjoint packets use disjoint source and quotient groups. Hence suffice to establish all actual packet ranks only up to k*,l*. 
One-sided finite guard therefore relaxes A>=k*+l*+2 and predecessor old n0>=k* s+l* (instead of q+r+2 and q s+r). Predecessor width decrement q+r and H0=q(s−1) unchanged; require actual old strong frame (e.g. A,B0>=3, q<=G0−2 via skew theorem). This is a genuine broad exact arbitrary-q matrix rank condition with no extra assumption about arbitrary scalar normal-space transfers.

## 2. Literal two-axis enlargement chart (both dimensions can grow)

Instead of placing all new m=q+r coordinate words along one physical factor, choose nonnegative m_A,m_B with m_A+m_B=q+r. Old true dimensions A0=A−m_A,B0=B−m_B both>=3. Then H0=G0+q=q(s−1) where G0=A0+B0−2. Require actual predecessor StrongQFrame and n0=A0B0−H0>=k*s+l*.
Write actual factors V=V0⊕V_new (m_A), Z=Z0⊕Z_new (m_B). Old n0 actual central labels in V0⊗Z0, Q0 their actual annihilator. For each new actual Z-coordinate e_v use previous column-word construction:
- genuine q_(v,j) basis of ker F_v∩kerψ_v in V0 (A0−2 marks) at e_v;
- one moved actual p_v⊗(e_v+ε z_v^c), F_v(p_v)=0, ψ_v(p_v)=1.
For each new actual V-coordinate f_u use SAME construction with factors swapped:
- B0−2 actual q_(u,j) in Z0 at f_u;
- one moved actual (f_u+ε x_u^c)⊗p_u, F_u(p_u)=0, ψ_u(p_u)=1 (these covectors on Z0).
Finally include EVERY actual cross coordinate pure label f_u⊗e_v (m_A m_B). They supply full cross-block radial span only, not extra artificial core tangent. 
All radials independent: project separately to each old×new column strip and new×old row strip, where each added A0−1 or B0−1 set independent by basis plus p; cross-coordinate radials independent in their own cross block; old central radials independent in old×old after others coefficients zero. Count
    n0 + m_B(A0−1) + m_A(B0−1) + m_A m_B = AB−(H0+m)=n.
Thus dual quotient chart has U∈Q0 and m extra coordinates α for strips; dual on new×new block identically zero. Each new column/row's exact dual function is corresponding α F−ε E(U) ψ, where E(U) is true actual evaluation at old pure p_v⊗z_v^c or x_u^c⊗p_u. At old central owner i, true tangent condition only U∈N_i in old core plus one equation in each new row and column, exactly
   a_v=U(p_v⊗z_v^c) ψ_v(x_i)/F_v(x_i) for new column v (a_v=α_v/ε),
   a_u=U(x_u^c⊗p_u) ψ_u(y_i)/F_u(y_i) for new row u.
Hence SAME actual central graph model, each row's evaluation freedom uses its own true opposite old factor dimension A0 or B0. Cross zeros add no further central equations. Old central selected graph normals each actual q-dimensional. Generic other owner normal dims q by separate full marked open exactly as earlier. All row eval choices independent actual pure old-format factors (even if some rows come from different orientations) so common nonzero L_i determinants/V_j minors as before.

## 3. Exact split finite guard for genuine packet proof

Choose p_A,p_B nonnegative counts of pivot rows among new A- and B-coordinates, p_A+p_B=q, p_A≤m_A,p_B≤m_B. Residual rows count (m_A−p_A)+(m_B−p_B)=r.
For each used row type require:
- if p_A>0, B0>=k*+l*+2; if m_A−p_A>0, B0>=k*+2;
- if p_B>0, A0>=k*+l*+2; if m_B−p_B>0, A0>=k*+2.
All simply ensure actual F^0 can annihilate p_row plus all chosen targets (k<=k* donors plus l<=l* extras for pivot; donors only for residual), no forbidden old label in their span, and F^1 evaluations freely assigned on actual independent target factor labels. Old generic x_i and y_i each fullspark up to their dimension; p_row chosen generic ensuring those eval freedoms and actual pure E_v maps concurrently nonempty. 
Now q pivot rows come from indicated physical types, r residual rows from others. Every step of previous genuine packet proof is unchanged: shared L_i true isos on selected normal q-planes from q independent actual old pure evals, actual denominator target coefficients independent per row within appropriate factor, limiting pivot inverse bounded, residual R_j=V_j diag(w_j) on same physical X_e for all groups, all r-column minors true via independent actual pure evals. Balanced mode masks give exact local rank min(q l,r k) and gcd-reduced packets global min(qt,KH). No need simultaneous arbitrary graph row position assumptions or mixed target count per factor across different rows. Thus under existence of m_A,m_B,p_A,p_B satisfying all above exact integer checks, actual marked t+w=n rank min(ABC,Cn+tG) at any C (other aux zero), with same previous ordinary critical consumer. H divisible q remains previous StrongFrame direct route. No old or new huge rank computations.

Guard is a conservative sufficient expansion, one-sided is the special case m_A=0 or m_B=0. We do not assert it covers every nondivisible remainder or gives an improvement for every fixed shape. In particular allocating residual rows to the other factor cannot automatically overcome a pivot target bound if that old factor itself too small; exact inequalities must be checked. The stronger gcd packet is real even when no split is needed. These statements are general actual physical predicates, not an arithmetic-only assertion of row space rank. Independent review requested.

