# Unified actual PERFECT no-axis-divides-r fourfactor family with arbitrary nonuniform rational row ratios

2027-01-02 JST. Generalizes the three explicit no-axis-divides-r families SHA3179398be94c0b1ed4e1352315948af472c2adf3a7032f45475ffaf67c02238f, SHAfb08da28ecf79c0c565e7905da9ef80aedb42b393999e2d60a8e18e2fd24e18f, SHAe8d1ee25dca00c6537cc867294c1d5f8f0ebb26db5008e249a3437ad74f1c509 (earlier lower min bounds retained). Uses true binary CP0883 local marked rank, actual CP0806, colored scalar transfer CP1637 SHA82c3da2fc269f333bf6c361940f17b5589bfe83f87e397e7ecc12f9ced03e05f, genuine primitive-pencil SHAebf066f6eca9afb7b01c0f27b955f1cb8a17d06774714bf63812994a7a359509, full reserved-binary parity transport/nested Schur SHA1c4cfc75c2bf9c19c6f74d2fe2506ec95da16d36d879c2ef609f7c5df2a3cccc (+ guards c08ba881246d28ca0818be0041f1cdb18aedab17b68c9c834248dc0eae1f6c59). Independent review pending for latest sources. Actual mathematical proof, not a rank-test scan. Arbitrarily many row groups, any odd fraction numerator, all true parity transfer branches; NOT all perfect formats or AOP.

## 1. Explicit actual dimensions and true perfect no-axis-divides-r condition

Choose EVEN integer g>=2 and ANY ODD integer 1<=s<=g−1. Let m odd and d=g m>=20g³. Choose integer a>=d. Define
    K=4g−1, k=4g−2, w=g a+s,
    A=2w,
    B=K A+d+2−3K,
    D0=A+B−3=8g² a+8g s+d−12g+2,
    C=k D0+2,
    h=C/2−1=(2g−1)D0,
    p=m w,
    r=(h+1)p.
Actual sorted physical dimensions d<=A<=B<=C (parameters huge positive), D0 EVEN and D0≡2 mod g. h+1 ODD, p ODD since g even, s,m odd. True affine width S=d+A+B+C−3=K D0+d+2=(K+1) B=4g B. Thus
    2dAB=4g m w B=p S
and exact perfect r=dABC/S=Cp/2 integer. Since h+1≡−1 mod g, r mod d = m(g−s), between0 and d. A=2w does not divide r because r/A=m(h+1)/2 noninteger; C does not divide r because p odd. 

Let b0=d+2−3K>0; B=2K w+b0. Modulo B, D0≡2w−3, so if B|r it divides this integer's congruent expression
    r ≡ m w[(2g−1)(2w−3)+1] mod B.
Multiplication by (2K)^2 and substitution 2K w≡−b0 gives positive constant
    2m b0 [(2g−1)d−1].
Choose also a so B>this constant (always possible). Thus B does not divide r. No physical dimension divides perfect r. Infinite a for every g,s,m, unbounded d, and fraction of high rows (g−s)/g varies over dense rational values with odd numerator/even denominator. This is not a disguised axis-divisible or single fixed residue example.

## 2. Exact physical global owner support

Divide actual d coordinate rows into g GROUPS each size m. Choose s groups LOW and g−s groups HIGH. Every low row total ordinary labels
    N_L=(h+1)a + (h+2)s/g −1;
every high row N_H=N_L+1. These integers because h≡−2 modg. Exact sum s m N_L+(g−s)m N_H=r, and they are floor/ceil r/d. 

Split C into h+1 actual width2 outer slabs, reserve ONE J. In J low rows own
    t_L=a−4(g−s)+1,
high rows t_H=a+4s.
These obey 2<=t and t+1<=A (using a>=d>=20g³). Total reserved owners (s m t_L+(g−s)m t_H=p). 

Every other binary slab (h of them) has ordinary count a+1 in exactly s actual row GROUPS, count a elsewhere. Need each low group high-degree 
    H_L=(2g−1)s(D0−2)/g + k,
and each high group
    H_H=(2g−1)s(D0−2)/g.
These are integers (D0≡2 modg). Both in [0,h] (proved also by row fractional room below). Their total s H_L+(g−s)H_H=s h. Existence of group incidence with each slab exactly s high groups: order all g groups, assign each group a contiguous sequence of its required H_L/H_H many columns of the cyclic list of h columns starting where previous stopped. Since each group degree<=h, no within-group repeated column; entire sequence length s h so each column visited exactly s times by distinct groups. This is actual incidence, not a randomized degree conjecture. Each nonreserved column now true total d a+s m=p. Low row rests count h a+H_L, with reserve t_L yields N_L; high row h a+H_H+t_H=N_H (substitute h=(2g−1)D0, k=2(2g−1)). Thus all original marks assigned precisely one actual outer binary slab and one d-line (counts across each row and each slab exact). No coordinate fusion and no hidden free labels.

For every cell, own ordinary t within [2,A−1]. Actual (2,A,B) local map has t ordinary, N_i−t genuine binary-axis exterior radial labels from SAME d-row other outer slabs, and p−t actual pure binary,A,B products from own slab other d-rows. True expected rank by CP0883 marked own/aux and actual independent pure append. All labels are original distinct indices in common support, all local rank/deletion/insertion opens nonempty, finite intersection. Raw columns D0 t+2N_i+p, ambient2AB, room
    R_{ji}=2AB−D0 t−2N_i−p.
Use exact x=p/2 and P−r=G x. Define s_i^* = 2(AB−N_i−x)/D0. Average over d rows =p/d=a+s/g; low/high differ 2/D0, high fraction (g−s)/g. Thus
    s_L^*=a+s/g+2(g−s)/(g D0),
    s_H^*=a+s/g−2s/(g D0).
Both strictly between a,a+1. In a nonreserved slab, low own count a gives coker room
    delta_L=(s D0+2(g−s))/g,   delta_H=s(D0−2)/g
by row type; high count a+1 gives donor kernel kappa_i=D0−delta_i. All positive integers because D0≫g and 1<=s<=g−1. Required donor high degrees H_type=(h/D0)delta_type true, giving each physical row EXACT zero balance across nonreserved slab cells. Also proves every group degree in [0,h] asserted above. 

Reserved row true imbalance (C+D0)(r/d−N_i), all rest cells zero total. Let
    M=(K D0+2)/g=K(8g a+8s+m−12)+8, ODD since K,m odd.
Then each low row receiver coker (g−s) M, each high row donor kernel s M. Counts s m recipient and (g−s)m donor rows, exactly balanced. All these room sizes ODD. This family can have more odd source rows than recipient rows (s<g/2), the reverse (s>g/2), or equal (g=2,s=1), so all three actual parity branches may be required; no uniform row divisibility assumed.

## 3. Actual outside-reserved donor/receiver scalar isomorphisms

For each of g row GROUPS choose one integer transport m^{(i)}_{js} from its donor slabs to recipient slabs with source kappa_type and target delta_type (exact balanced integer totals, all entries unrestricted nonnegative). Use same matrix on its m physical rows, original labels distinct. Every nonreserved slab is donor in exactly s groups; for each donor slab j allocate disjoint original color-label lists for EACH donor group i and each intended recipient slab s', of sizes ell^{(i)}_{js'}=ceil(d m^{(i)}_{js'}/(d−1)). Each actual label gets one prescribed destination outer slab (no independent copies per group/cell). Total labels required per original donor slab <=2 s D0 <=2g D0 <=d a. Last uses D0<=(8g²+2)a from a>=d>=20g³ and s<g; hence 2g D0 <=(16g³+4g)a<20g³ a<=d a. Every physical row of that slab has at least a actual original marks. Arrange all chosen list labels cyclically across actual d rows (consecutive segments by color/group), each row used <=a and each list has at least its required m^{(i)}_{js'} labels OUTSIDE every physical row (ceil(ell/d)<=ell−m). Fill uncolored actual owner counts freely.

For fixed physical row i in its group, donor slab j chooses required color lists' labels outside row, kappas many genuine scalar d-arm columns into source cell i. Actual deletion of those pure products leaves true independent ambient raw rank; kernel projection iso. Same-row target slab distinct from source, each label supported outside row i, so absent in receiver cell (radial at its original other d support, and not receiver own mark). Actual recipient binary vector times free pure AB pair yields target coker class; by genuine pure spanning independent chosen delta classes, common physical opens with source deletions. All colored marks direct their original outer C-vector kick into prescribed recipient outer binary slab. Outer kick preserves actual d-cell and leaves all true C-radial columns unchanged. For a fixed row, set nonselected color rates zero to witness its first-order iso; every row-block rank condition nonempty open on SAME supported label and shared rate chart, finite intersection. Different groups may use different disjoint original label lists, but the final actual physical tuple/rates common. This is previous true colored transfer proof with row-variable population and group transport, justified here. Thus nonreserved first-order transfer iso within each row; no derivative in reserved target, nor source reserved (only exterior unchanged C-axis radial columns of kicked labels there). 

## 4. Literal primitive counts in reserved slab, any s

Reserved high donor t_H=a+4s, u_H=N_H−t_H; low receiver t_L=a−4(g−s)+1,u_L=N_L−t_L. Let X=(2g−1)a. Exact counts
    u_H=h a+(h+2)s/g−4s,
    u_L=h a+(h+2)s/g+4(g−s)−2.
Source row kernel s M ODD. Need ceil(s M/2) actual exterior binary-radial labels. Exact remaining donor radial number after maximal chosen full + final unit deletion is
    u_H−ceil(s M/2)
       = (X−s/(2g))D0+s/g−4s−1/2.
It is >=A+B−1=D0+2 (trivially since X huge and s<g). Donor primitive product
    (A−t_H+1)(B−t_H+1)
      = (X−2s+1)[D0−(2g+1)a−6s+4].
Subtract from remaining donor count:
    (2s−1−s/(2g))D0
       +(X−2s+1)[(2g+1)a+6s−4]+s/g−4s−1/2 >0,
because g>=2, s>=1, coefficient of D0>0, and a>=d>=20g³ dominates constants. Thus all exact source primitive guards (and label supply).

Recipient low primitive product:
    (A−t_L+1)(B−t_L+1)
       =(X+4g−2s)[D0−(2g+1)a+4g−6s+3].
Subtract from u_L:
    (4s−4g−s/g)D0
       +(X+4g−2s)[(2g+1)a−4g+6s−3]+2s/g+4(g−s)−2.
Using a>=d>=20g³, D0<=(8g²+2)a, bracket [(2g+1)a−4g+6s−3]>=2g a, and X+4g−2s>=X, this difference is bounded below by
    (4g²−2g)a²−(4g+1)(8g²+2)a >0
(the remaining constants positive). Also u_L>=D0+2. These are exact literal sufficient primitive guards for EVERY row. Every ordinary t_i and t_i+1 in binary actual CP0883 gate. All primitive/deletion/promotion counts from reserved parity theorem thus met, not heuristic.

Reserved global balance: (g−s)m donor rows with odd k_i=s M, s m receiver rows with odd c_j=(g−s)M. Use actual full binary block transport for floor capacities, then exact parity residual theorem:
- if s<g−s, more odd donor lines than recipient rows, actual many-unit source independent-representative/Rado case;
- if s>g−s, more odd recipient rows than donor lines, actual full-block to TWO primitive distinct unit targets case plus single final lines;
- if equal, paired rank1 primitive.
All source radial labels chosen in genuine other outer slabs same source row and absent receiving cells, supply proved above; all local actual promoted/deleted rank and primitive pencil guards hold. Exact row target/source totals equal; true reserved first-order mixed iso by previous actual parity transport, with all label supports shared as constructed. This is not an all-generic-kernel transversality claim.

## 5. Exact nested physical Schur composition and consequence

Nonreserved scalar outer kicks target only outside slabs and leave reserved map's C-axis radial columns unchanged. Hence their first-order Phi_out is iso on all nonreserved donor/receiver local pieces, zero on reserved kernel/coker. Internal physical d-vector kicks of selected actual reserved transfer labels may also affect other nonreserved arms, but restriction from reserved kernel to reserved coker exactly established iso. Same original mark support, all local ranks and respective nonempty rate opens intersect (including genuine primitive conditions). Independent rates for outer and inner factor perturbations; if label shared between them, actual product derivative is sum at first order, higher cross order not used. Set physical first-order Phi_out+eta Phi_reserved, Schur pivot nonreserved iso at eta0. Reserved projected leading block eta times true iso, giving actual full first-order kernel/coker rank for some nonzero eta despite any spill into solved nonreserved spaces. Apply physical CP0806 actual tangent pivot to original pure mark perturbation. Full ambient rank at perfect r, ordinary independence, delete/append all ranks. 

Thus broad infinite no-axis-divides-perfect-r family with unbounded minimum and arbitrary odd-over-even nonuniform internal row proportions. Does NOT assert all such dimensions or general nonuniform mixed proof beyond this exact supported construction. Earlier individual families may admit smaller d thresholds; retain them independently. No tensor computation or presumed unresolved external theorem.
