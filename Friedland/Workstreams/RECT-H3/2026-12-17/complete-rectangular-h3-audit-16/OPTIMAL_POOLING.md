# Optimal pooling of marked-source interpolation rows (audit 16)

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Pinned inputs: 86a6ee8426471beec4089b22aa4eda229bd8e4aa, first-gap-and-widthfree-third/MARKED.md §§2–5; 406860f29b06ae98dba887dbedf753496ea0803d, complete-rectangular-h3/LOWER34.md §1 and PROOF.md. This is a mathematical strengthening of a component test, not a proof of the remaining whole H3 dependencies.

## Exact rank

Let X=C^a, 1<=k<a, s=a-k, 2<=q<=k+1, d=q-1, M=k+C with C>=0. Let F:X->C^q be general surjective. For n>=1 general pairs x_j,y_j in X x C^M consider unknown covectors beta_j in (C^q)*. Put T_iu=sum_j x_ji y_ju beta_j. The equations are:
(1) beta_j(F x_j)=0 for all j;
(2) T_iu(F e_u)=0 for i>k,u<=k;
(3) T_iu=0 for i>k,u>k; T_iu(F e_i)=0 for i<=k,u>k.
This is the ordered marked-source to distinct unmarked singleton target test, after the quotient frame equations of MARKED.

The exact generic rank is min(nq,n+H), where H=ks+C(s d+a-1). Equivalently the generic nullity is max(0,nd-H); the optimal capacity in this test is C s+floor((ks+C(a-1))/d). For q=1 the rank is n generically (no capacity restriction).

Upper bound: there are n+ks+C(sq+k) scalar equations, with C independent identities: for each ordinary u, summing the evaluations T_iu(F e_i) gives sum_j y_ju beta_j(Fx_j), a linear combination of (1). Each relation contains its own ordinary marked-row equation with coefficient 1. Thus rank <= n+H as well as nq.

Lower bound: write ks=dU+v and a-1=dZ+l, with 0<=v,l<d. Use U base products in the marked columns, assigning d consecutive distinct columns to each product from the cyclic list 1,...,k repeated s times. Give their second factors the sum of the assigned basis vectors and choose their first factors generally. Each marked column is used s or s-1 times, with exactly v deficient columns, whose indices are distinct. In each ordinary column use s coordinate products with first factors e_i for i>k, and Z further products whose first vectors are e_p+sum_{i in I}e_i for disjoint d-element sets I partitioning the indices other than pivot p and l unused indices. Choose p>k. This is possible since a-1-l=dZ. Call the total number n0=U+C(s+Z).

Choose d distinct marked labels containing the v deficient columns; order the labels with these v first. Allocate the l unused indices of each ordinary column as the next l entries of this cyclic ordered label list, continuing from position v (never restarting). The total R=v+C l residual positions have counts r_i in the d labels differing by at most one. Each label occurs at most once in any column.

For n>=n0 add m=n-n0 products with one common first vector x*, general, and second vectors y_j with every rectangular row submatrix having maximal rank (e.g. the columns of a Vandermonde matrix on M distinct nodes). Choose F and x* with F x* together with the d selected F e_i independent, and all x*_i nonzero. The base marked first vectors can be chosen with every assigned list of their nonmarked parts independent, also together with the nonmarked part of x* in each deficient column; these are finitely many nonempty open conditions. Also F x_j and the d images F e_u assigned to that base marked product are independent. All ordinary base sets likewise have F e_p and the d images of their assigned indices independent for general F.

At each unused ordinary cell (i,u) its row is marked, and the ordinary base products have no support there. Equation (3) therefore gives sum_j y_ju beta_j(F e_i)=0 for the extra covectors, after division by x*_i. At each deficient marked column u, apply to (2) a linear functional on the s nonmarked coordinates killing the s-1 base first-vector projections but not x*. This gives the same scalar equation with label u. For each label i the residual equations thus have rank min(r_i,m) on the m values beta_j(F e_i). The d values are independent coordinates of each beta_j subject to beta_j(F x*)=0. Summing ranks gives min(R,md) because the r_i are balanced.

Restriction from the full kernel to the extra covectors is injective: if these vanish, the original base tests kill all base covectors. In marked columns use independence of the assigned nonmarked first-vector parts, then the d assigned images and F x_j. In an ordinary column each assigned marked index gives one scalar equation for its extra base covector; for an assigned nonmarked index pair the vector equation with F e_i, which kills its coordinate covector by (1). The assigned d images and F e_p kill the base covector (use (1) for F e_p); finally the vector equations kill the coordinate covectors. This works also with a nonmarked pivot. Thus nullity <= md-min(R,md)=max(0,nd-H). If n<n0, delete base products from the injective system with n0 products. Deleting products means deleting unknown blocks and retaining the associated equations, and cannot create a kernel. This proves the rank formula. Nonzero minors are open polynomial conditions. For the actual marked source with n<=aM-k, product independence with the fixed diagonal marks is another nonempty open in the same irreducible source/target parameter space, so repeated first vectors in the rank witness impose no restriction on the final generic configuration.

## Unmarked-source corollary
For a distinct unmarked source group with C columns and no marked columns, allow 1<=k<=a and 2<=q<=a. The same proof with U=v=0 and any pivot p outside the d labels (labels need not be marked) gives exact rank min(nq,n+C(s d+a-1)). For an unused nonmarked coordinate, pair the vector equation T_iu=0 with F e_i; the sole coordinate base product there contributes zero by (1). This also works when k=a, s=0. This applies to the distinct ordered pair of LOWER34 §1 with unmarked source and an unmarked singleton target, when its target F is a general quotient and the product count is admissible. It does not cover the self pair or an arbitrary multi-column target.

## Consequence for MARKED
Keep all hypotheses of MARKED §1 except its second packing inequality, which can be replaced by
aM-(a+M-2)-k <= (M-k)(a-k)+floor((k(a-k)+(M-k)(a-1))/(h-1)).
The bound decreases with q-1, so q=h suffices for both target heights. The other ordered tests and geometric steps of MARKED remain in force. This is optimal for the indicated marked-source/singleton-target differential test, not a necessary condition for dominance under arbitrary specializations.

Example: (a,b,c)=(6,11,41), L=15, r=49,E=17; k=3,M=10, B=1,h=q0=3. The first MARKED condition holds. Required 43 products. Original separate capacity 39; audit 14 disjoint bridges capacity 42; this proof capacity 43. (The same holds at c=42,43.) Thus the improved MARKED gate applies; a full H3 proof for those formats still uses the downstream incidence exclusion, not merely this gate.

## Independent checks
Over F_1009, integer modular elimination: 996 marked-source rank witnesses (a=3..8, k=1..a-1, q=2..k+1, C in {0,1,3,5}, n=capacity, capacity+1, capacity+2), all passed after 7 extra attempts; 50 parameter sets improve audit 14 packing. Max 172 columns. 448 unmarked-source witnesses (a=2..7,k=1..a,q=2..a,C=1,3,n=capacity,capacity+1), all passed first try. Example matrix 136 x 129 rank 129. The formula is proved over C independently of finite testing. The tests are not a replay of the remaining 2757 catalog ranks.

Limits: no all-catalog replay, no full downstream contact proof, no Lean or official submission. The previously claimed full proof coverage is not an independent certification. Next: classify LOWER34/UPPER35 ordered-pair catalog by target and source types, replace only tests within the proved hypotheses; retain same-group and multi-column certificates. No claim of novelty relative to all literature.