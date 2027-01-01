# Actual PERFECT no-axis-divides-r family with arbitrary many odd source rows into each reserved binary recipient

2027-01-02 JST. Second explicit nonuniform actual row family. Uses true CP0883 local binary marked ranks, physical CP0806 Schur, actual colored scalar transfer CP1637 source SHA82c3da2fc269f333bf6c361940f17b5589bfe83f87e397e7ecc12f9ced03e05f, reserved binary parity transport SHA1c4cfc75c2bf9c19c6f74d2fe2506ec95da16d36d879c2ef609f7c5df2a3cccc (+ literal guard c08ba881246d28ca0818be0041f1cdb18aedab17b68c9c834248dc0eae1f6c59). Unlike previous paired low/high source SHA3179398be94c0b1ed4e1352315948af472c2adf3a7032f45475ffaf67c02238f, this family uses arbitrarily many odd donor rows per single receptor, so the actual independent-representative (primitive pencil/Rado) result genuinely consumed. Independent peer audit required for latest sources. No numeric tensor rank samples, old H3/PAPER upper, or global all-AOP claim.

## 1. Explicit dimensions, perfect, NO physical axis divides critical rank

Choose any EVEN integer g>=4, integer m odd with d=g m>=20g². Let K=4g−1, k=K−1=4g−2. Choose arbitrarily large integer a>=d subject to the final explicit B inequality below. Define
    A=2g a+2, B=K A+d+2−3K,
    D0=A+B−3=8g² a+d−4g+2,
    C=k D0+2,
    p=m(g a+1), h=C/2−1=(2g−1)D0,
    r=(h+1)p.
Actual sorted d<=A<=B<=C (immediate from d>=20g², a>=d). D0 even and D0≡2 (mod g). Then h+1 ODD (D0 even), p ODD (g even,m odd). S=d+A+B+C−3=G+C=K D0+d+2=(K+1)B=4g B, using B=K A+d+2−3K. Since 2dAB=d(2A)B = g m⋅4(g a+1)B=4g p B=p S, exact perfect r=dABC/S=C p/2 integer.

Moreover C does not divide r because p odd. A=2(g a+1), r/A=(h+1)m/2 noninteger. Since h+1=(2g−1)D0+1 ≡−1 mod g, r mod d=m(g−1) distinct from0 (p=m(ga+1)). It remains B. Write w=g a+1, b0=d+2−3K>0, B=2K w+b0, r=m w[(2g−1)D0+1]. Modulo B, D0=2w+B−3≡2w−3; if B|r then after multiply by (2K)^2 and use 2K w≡−b0, B divides the positive constant
    m(-b0)[(2g−1)(−2b0−6K)+2K]
      =2m b0 [(2g−1)d−1].
Choose a sufficiently large so B>this exact constant (always possible). Therefore B does not divide r. This is an infinite exact family with all g,d unbounded and no physical axis dividing perfect r, not deduced from an equivalent divisible format.

## 2. Exact shared label support: one LOW group, g−1 HIGH groups

Split actual d-dimensional factor into d coordinate rows, partition into g GROUPS of m physical rows each. One group is LOW, others HIGH. Every low row has total original labels
    N_L=(h+1)a+(h+2−g)/g,
every high row N_H=N_L+1. Since h≡−2 mod g, integers; sum m N_L+(g−1)m N_H=(h+1)p=r. This is floor/ceil r/d, genuinely nonuniform occupancy. Actual outer C factor split into h+1 binary slabs. Reserve one slab J. In reserved slab low-row own count
    t_L=a−4g+5,
and high-row count t_H=a+4. Their total m t_L+(g−1)m t_H=m(g a+1)=p. All own counts >=2 and +1<=A by a>=d>=20g².

Nonreserved h slabs: every slab has count a+1 in exactly ONE of the g row groups (all m rows there), and count a in other groups. Allocate to the low group exactly
    h_L=(2g−1)(D0−2)/g+k
and to EACH high group exactly
    h_H=(2g−1)(D0−2)/g.
These are positive integers: D0≡2 mod g; h_L+(g−1)h_H=h. Every slab total owner count m(a+1)+(d−m)a=p. For low row, rest owners h a+h_L and add t_L gives N_L: h_L=h/g+4g−6+2/g, so sum (h+1)a+h/g−1+2/g. For high row, h_H=h/g−4+2/g, add t_H gives N_H. Thus exact total and original labels supported on one real d line and one real physical binary outer slab. No free labels unaccounted, no fusion.

All local binary cells have true marked ordinary count t_{ji} and true actual radial labels N_i−t_{ji} (original outside slab same d row) plus p−t_{ji} actual pure d-arm products (same slab other rows). Their exact expected local rank by CP0883 own counts 2<=t_i<=A<=B and true generic pure append, shared actual original label space, as in previous family. Every local raw count D0 t_{ji}+2N_i+p, so room R_{ji}=2AB−D0 t_{ji}−2N_i−p. Let x=p/2 exact ideal density one outer coordinate. From dAB= x(G+C) and r=Cx, we have
    2AB−2N_i−p = D0 s_i,
    s_L=a+1/g+2(g−1)/(g D0),    s_H=a+1/g−2/(g D0).
For these expressions: their weighted average over d rows equals p/d=a+1/g because sum_i (AB−N_i−x)=D0 x; they differ exactly 2/D0; and high vs low row proportions (g−1)/g and 1/g. Both s_i strictly between a and a+1. Thus rest row receiver room (low ordinary count a)
    delta_L=(D0+2g−2)/g,    delta_H=(D0−2)/g,
and donor room magnitude (high count a+1) kappa_i=D0−delta_i. All positive integers. For each row type, number of donor slabs equals h_type=h s_fraction, so sums raw room =0 across all nonreserved slabs. Exact check h_type=(h/D0)delta_type=(2g−1)delta_type equals formulas above.

In reserved binary slab, low row t_L=a−4g+5 subtracts D0 times that integer; high row t_H=a+4. Direct substitution gives LOW coker room
    R_L=(g−1)M,
HIGH kernel room
    R_H=−M,
where
    M=(K D0+2)/g.
Indeed row global imbalance (C+D0)(r/d−N_i) has those values, rest zero; C+D0=K D0+2 and r/d fractional part (g−1)/g. M positive integer ODD: D0/g=8g a+m−4+2/g, hence M=K(8g a+m−4)+8, K,m odd. So every high source row has odd kernel M, each low recipient coker (g−1)M odd, exactly balanced counts (g−1)m : m. This is not paired equal rooms except g=2 (excluded here).

## 3. True actual scalar outside-reserved rank per row

For each of g row GROUPS choose one integral donor→receiver slab transport m_{js} with row capacities its kappa_i, receiver demands delta_i; exists integer balanced totals as above. Use that same transport on every physical row in its group. Each nonreserved slab is donor in EXACTLY ONE row group, receiver in all others. Hence an actual donor slab j only needs destination colors of that one group's transport. For each target slab s assign distinct actual original marks of color s (one destination each) in number ell_{js}=ceil(d m_{js}/(d−1)), distributed cyclically across d physical rows, one consecutive segment per color. Every slab physical row capacity at least a. Total color count <=2 kappa_i <=2D0 <=d a, since D0<= (8g²+1)a (d<=a) and d>=20g². Thus cyclic placements fit each d row (at most ceil(total/d)<=a). Each color per row at most ceil(ell/d)<=ell−m_{js}, hence at least m_{js} genuine available labels of that color OUTSIDE each physical row.

For fixed physical row i (in chosen group), its donor slab j selects m_{js} distinct color-s labels from other rows. Total selected kappa_i genuine scalar d-arm coordinate columns in source cell i. True deletion of these columns leaves exact independent raw ambient by CP0883+remaining independent pure products; kernel projection onto selected list is iso. In target outer slab s same physical row i, each selected label absent because original owner outside row i; free true A,B factors and actual recipient binary vector provide independent delta_i pure product classes by true generic pure spanning. All rank-open conditions common on shared actual supported label chart, finite intersection. Outer tilt of each colored original mark only into its one fixed recipient outside-reserved slab, actual C-vector change, transfers these source coefficients into SAME internal row. Outer radial C-axis arms unchanged. Original pure variation maps physically preserve row; hence every true nonreserved first-order block is per internal row. For chosen row take rates zero except its selected labels, true row-block iso; finite nonempty opens in SAME tied common rate chart guarantee ONE actual tuple with every row block iso simultaneously. No independent final per-row rates or split of original label supports. Thus nonreserved full donor→receiver kernel/coker isomorphism row-wise, not arithmetic only. Reserved block unaffected by this outer-only transfer (marks outside reserved have unchanged C-axis radial contributions inside it).

## 4. True reserved binary parity guard and many-to-one final unit probes

High donor t_H=a+4,u_H=N_H−t_H; low target t_L=a−4g+5,u_L=N_L−t_L. Explicit
    u_H=h a+h/g+2/g−4,
    u_L=h a+h/g+2/g+4g−6.
These are integer (h≡−2 mod g). All primitive/promotion guards in reserved binary parity theorem checked. Every donor high row has kernel M odd, enough actual exterior distinct radial labels ceil(M/2). Indeed put X=(2g−1)a. Exact
    u_H−ceil(M/2) = X D0 − D0/(2g) +1/g−9/2.
This exceeds A+B−1=D0+2 at given a,d,g. Donor primitive product (A−t_H+1)(B−t_H+1)=(X−1)[D0−(2g+1)a−2]. Difference of above deletion count minus this product equals
    (1−1/(2g))D0+(X−1)((2g+1)a+2)+1/g−9/2 >0.
All terms except final bounded constant nonnegative and enormous at a>=d>=20g². 

Low receiver primitive guard is conservative (needed only in some binary parity cases, nevertheless true here). Its product bound
    (A−t_L+1)(B−t_L+1)
      =(X+4g−2)[D0−(2g+1)a+4g−3].
Then u_L minus this product is
    −(4g−2)D0 + (X+4g−2)((2g+1)a−4g+3)
      + h/g+2/g+4g−6.
Use a>=d>=20g², hence ((2g+1)a−4g+3)>=2g a, D0<=(8g²+1)a. Main two terms bounded below by
    (4g²−2g)a²−(32g³+4g)a >0,
and remaining positive, true g>=4. Also u_L>=D0+2. So all literal primitive radial margins and promotion t_i+1<=A hold. These proofs are elementary exact integer inequalities, no rank samples.

Actual reserved transfer: assign exactly g−1 high donor rows to each of m low recipient rows. Each donor M odd; recipient raw coker (g−1)M. Pair all floor(M/2) complete binary radial blocks per donor into its assigned recipient via true source kernel coefficient projection (actual deletion) and target full radial insertions (true promotion expected rank). This transfers (g−1)(M−1) independent modes per recipient; residual source each one, residual target dimension g−1. All source original selected labels distinct, count ceil(M/2) including final unit; they are owned outside reserved slab same source physical d-row. Such a label absent in its assigned recipient reserved row. Source and target dimensions and literal residual maps exactly as in reserved parity theorem (actual deleted/promoted local maps, not arbitrary pivot subspaces).

For each recipient residual dimension g−1 choose its g−1 unit source primitive deleted-source conormals alpha_i (radial deletion count and primitive guards proven). They are pairwise nonproportional by actual cross-row source-own-pure promotion between deleted-source residual cells, which fills codim1 using binary own t+1 and pure append. Selected source new pure A,B labels absent from every compared deleted-source and target cell (different outer slab and d row). True image generators from ker alpha_i(p_l) have linear span annihilator inside recipient conormal at most scalar line alpha_i, by primitive bilinear wedge. Any two of these annihilator lines intersect zero, so each individual image span dim at least g−2≥1, and every subset of >=2 fills entire g−1 target quotient span. The exact independent-representative theorem for ACTUAL pure image sets supplies g−1 independent target vectors from those separately free pure AB labels (not arbitrary abstract subspace orientation). This is precisely previous parity transport case more odd sources than odd recipients. Hence every such recipient residual full and every donor unit matched. All full2 and final-unit rates on original d-factor vectors are true; nested Schur in rates transfers exact total reserved source kernel to target coker. Common rank opens on original supported chart and distinct physical parameters. No leftover units or pairwise-only rank assumption.

## 5. Combined true original perfect rank

Nonreserved outer scalar kicks target only outside-reserved slabs, C-axis radial arms unchanged, so their first-order map iso on all nonreserved kernels/cokers and zero on reserved. Reserved d-kicks can affect original other slab arms, but restricted to reserved kernel/coker their exact iso established above. Both conditions nonempty rank opens in SAME literal support and mark chart with checked count allocation; finite intersection. Perturb actual pure original factor vectors with combined rates Phi_out+eta Phi_reserved; if a label selected both directions, product variation first derivative adds these two legitimate factor changes, quadratic cross terms irrelevant. Exact first-order Schur pivot on nonreserved iso at eta0 yields reserved leading eta iso, hence global first-order full for some nonzero eta. True physical CP0806 pivot then full original ambient tangent rank at perfect r. Raw columns exactly ambient, independence; delete/append all ranks. This proves one broad infinite no-axis-divisible fourfactor family with arbitrary many genuine unit source rows into one residual target, not an isolated GF witness or a same-sign split. No unsupported generality asserted.
