# G59-R — Single-centre cyclic blocks: all reduced numerators at most the short axis

2026-12-15 JST. M (general constructive proof) + C (four finite arithmetic/flow exceptions, exact integer cuts). No unrestricted H3 claim.

## 1. Statement

Let 4 <= a <= b < c < (a-1)(b-1), L=a+b-2, c>L. Put R=ceil(abc/(L+c)), E=ab-R. Write R/c=T/v in lowest terms, c=vQ, R=TQ. Then **H3 holds whenever v>=2 and T<=a**, without additional restrictions on a,b,c,v,T, or critical surplus. This includes every nonintegral half-integral ratio, since R/c<a/2 implies T<a when v=2. For integral ratios v=1 the same construction works only if s>=T(T-1). This is a sufficient family, not an equivalence.

Here R/c>1 because c+L<ab, and R/c<a/2 since R/c<ab/(2L+1)+1/(L+1)<a/2; the latter follows from a(2a-3)(L+1)>2(2L+1). In particular T>v. Also R>ab/2 and
    0<=s=T L-vE,     E>T L/v-2.
Indeed 0<=RL-cE<L+c and c>L. We will use the exact integer s, not merely its positivity.

## 2. Single-centre block and actual tangent construction

Use Q third-axis blocks of size v. Assign exactly T distinct axes of A=C^a to the centres in each block: read R successive labels from the infinite periodic sequence 0,1,...,a-1,0,1,..., and cut into runs of length T. This is possible precisely because T<=a. Each axis h gets M_h in {floor(R/a),ceil(R/a)} owners; K_h=b-M_h in {floor(E/a),ceil(E/a)}. All M_h>=1. Below K_h>=1 in the required ranges.

Fix one block and write A0 for its T active sources. Choose generic third marks z_h in C^v, one per h in A0, so any v distinct marks are independent (e.g. distinct Vandermonde columns); marks in other blocks lie in their own blocks. Choose rank-one factors x_hi=e_h+lambda v_hi, with second factors y_hi whose spans W_h have dimensions M_h. Normalize at lambda=0 exactly as G58-R §1 (actual C-arm minus B-arm divided by lambda). After factoring out the radial C-arms and centre B-arms, receiver g has quotient V_g of dimension K_g in the second factor and Z_g of dimension d_g^*=v-1 if g active, v otherwise in the third factor. For h active, h!=g there is one ordinary row P_g y_hi tensor Q_g z_h from its centre. Each of M_h-1 other owner labels may be routed independently to ONE g!=h with row P_g y_hj tensor Q_g z_h: set centre velocities zero and set its external velocity to e_g. There is only one centre per source in this block, so this uses exactly one genuine difference derivative per external label, not a fictitious independent direction.

For receiver g let r_g=1_{g in A0}, d_g^*=v-r_g, ordinary count O_g=T-r_g, deficit D_g=max(0,(v-r_g)K_g-(T-r_g)). It suffices to route D_g labels into g, at most K_g-1 per h!=g, from active donors with supply S_h=M_h-1. To see this, if ordinary rows suffice, keep any (v-r_g)K_g of them. Otherwise keep all ordinary rows and the routed rows. The kept labels number exactly (v-r_g)K_g, with at most K_g from each source. Lay out consecutive groups of labels of each source in cyclic order in K_g lanes. Each source has at most K_g labels, so each lane contains distinct sources, and receives exactly v-r_g labels. For fixed receiver g, choose the projections of these distinct raw second factors into V_g to be its lane coordinate vector, and choose W_g independently. The projected third marks of v-r_g distinct active h!=g are independent, since the marks formed a uniform matroid before quotient. Thus the kept rows span the full receiver. Extra raw factors can be chosen freely; the required rank and generic W_h dimensions are nonempty Zariski opens (the specialization need not itself have every W_h independent). All receivers' opens intersect in the affine space of the common raw factors, and the fixed prescribed velocities for this block. All block rank conditions also intersect in the common unrestricted raw parameters, including velocities (each block witnesses its open using its own specialization, without constraining the other blocks). Thus the radial tangent limit is full rank. A nonzero lambda lifts the genuine tangent rank to abc; the integer-polynomial abc minor has degree <=2abc, so successive interpolation produces a point of the prescribed integer grid as in G58-R §1. The dimension count supplies the opposite generic-rank bound. This is an actual H3 construction, not a statement about a surrogate matrix alone.

## 3. Exact flow criterion

Use the bipartite network source -> h active (cap S_h), h -> g!=h (cap K_g-1), g -> sink (cap D_g). By max-flow/min-cut and integrality, full demand is attainable iff for each H subset A0,
    sum_g [D_g-(|H|-1_{g in H})(K_g-1)]_+ <= sum_{h in A0\H} S_h.  (F)
This is obtained by minimizing over the receiver side of a cut, or viewing H as the donors on the source side. Edges of cap K_g-1 are nonnegative. If ordinary counts do not exceed receiver capacity (including the zero-dimensional active quotient for v=1 separately), sum S_h-sum D_g=s. If ordinary counts exceed capacity, their excess must be subtracted from this slack; it is never silently discarded below.

## 4. Integral partial result and all half-integral ratios

v=1: T>1 and a>2T. From E>T L-2 and b>=a, E/a>2T-(2T+2)/a>=T (since a>=2T+1 and T>=2), so K_g>=T. Only inactive receivers have demand K_g-T; active demand is zero. The total surplus is T L-E-T(T-1)=s-T(T-1): compute sum S_h=T(b-1)-sum_active K; sum D=sum_inactive K-(a-T)T. The T(T-1) ordinary rows at active receivers project to zero. Any H nonempty has enough edge capacity to cover every demand (all donors differ from inactive receiver). Therefore every cut holds if s>=T(T-1), but we do not assert the integral near-perfect case. For example (a,b,c)=(12,36,170), T=2,v=1,s=0, fails the chosen architecture, not H3.

v=2: T>=3 odd, a>=T+1. The inequality E>T L/2-2>=T(a-1)-2>=a(T-1)-1 implies E>=a(T-1), hence K_g>=T-1. All ordinary counts fit. For |H|>=2, every deficit vanishes, as active g has at least one eligible donor and D_g=K_g-T+1<=K_g-1, inactive g has two and D_g=2K_g-T<=2(K_g-1). H empty is total budget. For H={h}, the residual equals
    E - sum_{g in A0\{h}} K_g - (a-T+1)(T-1).
The supply from remaining donors equals (T-1)(b-1)-sum_{g in A0\{h}}K_g. Thus the cut is equivalent to E<=(T-1)(a+b-T), implied by E<=T L/2 and L>=2(T-1). No rank or format enumeration.

## 5. All v>=3, T>=2v+1

First K_g>=ceil((T-1)/(v-1)). Indeed E/a>2T/v-2/v-2/T because a>=T; this lower bound is at least 1+(T-2)/(v-1)>=ceil((T-1)/(v-1)) (T integral). The difference from the first term 1+(T-2)/(v-1) is (v-2)T/(v(v-1))-1+2/(v(v-1))-2/T. At v=3,T=7 it is positive and increases with T; for v>=4 its first positive term is at least 3/2 and 2/T<=2/9. This also ensures vK_g>=T, since T>v. Thus all ordinary rows fit and the total budget is s.

For 1<=x=|H|<v, the residual of g inactive or active outside H is at most (v-x)/v times D_g. For an active g in H, it is at most (v-x)/(v-1) times D_g. These follow from D_g<=(v-r_g)(K_g-1), valid since T>=v. Consequently the left side of (F) is at most
    (v-x)/v (sum D_g + sum_{h in H} K_h)
<=  (v-x)/v (sum S_h + sum_{h in H} K_h).
Subtracting this from the right side of (F) gives a nonnegative number if
    sum_{h in A0\H} K_h <= (T-v)(b-1).       (G)
Indeed the difference, multiplied by v, equals at least
    x[ (T-v)(b-1)-sum_{h in A0\H}K_h ].
Since R>ab/2, K_h<=ceil(b/2). For b even, (T-1)b/2 <= (T-v)(b-1) follows from (T-2v+1)b>=2(T-v), using b>=T>=2v+1. For b odd the needed inequality is (T-2v+1)b>=3T-2v-1; it holds at b=T because the difference there is (T-2v-2)T+2v+1>=0 for T>=2v+1. Hence (G). For x>=v the residual is zero (eligible donors >=v-r_g). Empty H follows from total budget. This proves all cuts.

## 6. Remaining v>=3, v<T<2v

Coprimality excludes T=2v. Write T=v+u, 1<=u<v. We first prove a balancing lemma based on fractional flows, then invoke integral max-flow.

Suppose for every active target D_g=(v-1)K_g-(T-1)>0, and for inactive targets D_g=vK_g-T>=0. Assign uniformly across eligible donors, f_g=D_g/(T-r_g) at each incoming edge. This is within cap K_g-1. Let k=K_min and r be the number of active donors with larger K=k+1; all other active donors have K=k. If all active have equal K, their uniform outgoing loads are equal, so each is <= its supply by total surplus. Otherwise, outgoing load from a high-K donor is smaller than from a low-K donor by (v-1)/(T-1), whereas its supply is smaller by 1. For each high-low ordered pair, transfer e=(T-v)/(T(T-1)) of outgoing flow from high to low: use the same receiver, so receiver totals are unchanged, and distribute equally among the T-2 active receivers other than the pair. As a result, high-low load difference becomes exactly 1 (the high donor loses (T-r)e, the low gains re), matching the supply difference. All donor slacks are now identical, hence nonnegative. At any active g, each high donor loses at most (T-r)e/(T-2) <= (T-v)/((T-1)(T-2)) <= 1/(T-1)<=f_g (integer D_g>0). A low donor gains at most r e/(T-2) <= (T-v)/((T-1)(T-2)), no more than spare cap (T-v)K_g/(T-1). Thus all fractional capacities respected. Integral flow exists.

We prove applicability:
* For 1<=u<=v-2, if K_min>=2 all active deficits strictly positive: 2(v-1)-(T-1)=v-u-1>=1; inactive demands nonnegative. When u>=2 this K_min bound follows from E>T L/v-2>=2a+2u*a/v-2T/v-2>2a-1, because a>=T and 2u*a>2T+v.
* u=1: E>2a-2 since a>=T=v+1. If E>=2a, same positive case. Otherwise E=2a-1, exactly ONE K_g=1 and all others K_g=2. At this receiver the ordinary count exceeds dimension by precisely 1 (whether active or inactive), so the total surplus is s-1>=0: s=T L-vE>=2a-v-2>=v. Uniform flows still fit. If the low K axis is not active, donors have equal supplies and loads. If active, the one low donor's load exceeds each high donor's by (v-2)/v, whereas its supply exceeds theirs by 1. Transfer e'=2/(vT) from each high donor to this low one, equally among T-2 active receivers other than the pair, all with K=2. Each high donor loses at most e'/(T-2), and the low gains at most (T-1)e'/(T-2)<=2/(v(T-2))<=1/v (as v>=3); the positive uniform flow there is (v-2)/v>=1/v and spare cap is 2/v. The adjusted high-low difference equals 1, hence all outgoing load slacks are equal and nonnegative. Integral flow exists.
* u=v-1, T=2v-1: K_min>=3 makes active deficits positive and inactive demands nonnegative. If E<3a, the strict bound E>T L/v-2 and integrality force
    T b-(3v-T)a < 2T+v,
and b>=a implies (v-2)a<5v-2. For v>=5 this contradicts a>=2v-1, since (v-2)(2v-1)>=5v-2 (equiv. 2v^2-10v+4>=0). Thus only v=3 or 4 and finitely many a,b remain, with a<=12 or a<=8 respectively. Since c=vQ is bounded above by (a-1)(b-1), the exact exhaustive arithmetic yields four formats (6,6,12),(6,7,15),(7,7,18),(9,9,33), all v=3,T=5 and none for v=4. Check every block and every one of its 32 donor subsets by (F); all pass (check.py and verification.log). This is a finite proof of the explicit residual, not numerical tangent-rank evidence or a cutoff at arbitrary a.

This exhausts all v<T with v>=2. Combined with §2 it proves the claimed unbounded family; the integral supplemental result has its separately stated surplus gate.

## 7. Remaining issue

If T>a, a block cannot assign one centre per source, and external velocities are shared by several centres per source. The flow proof no longer applies: a packet may need to split across receivers with coupled centre-specific coefficients. G58 width/Hom approach and other G50F / Gale branches remain relevant there. No assertion of new priority over every previous theorem, no full H3 or Lean/official acceptance claim.

## Source / dependency

Shmuel Friedland, On the generic and typical ranks of 3-tensors, arXiv:0805.3777, Linear Algebra Appl. 436 (2012), conjecture 5.1 and tangent/Jacobian setup.
G58-R actual radial normalization: c65e607c9a786c778773937072489519123bf72c, Friedland/Workstreams/RECT-H3/2026-12-15/homogeneous-width-extension-all-critical-budgets/PROOF.md §§1–2.
Max-flow/min-cut and integrality theorem (ordinary directed capacitated network with integer capacities).

## 8. Explicit family with unbounded primitive denominator

For every integer v>=3 and d>=3 set a=v+1, b=v(d-1)+1, c=v(v-1)(d-1). Then L=vd, c>L, a<=b<c<(a-1)(b-1). The exact critical ratio is R/c=(v+1)/v: take R=(v+1)(v-1)(d-1); E=ab-R=(v+1)d and RL=cE, so R is exactly the critical quotient. T=v+1=a. Thus the new theorem covers a family with all three dimensions and reduced denominators unbounded, not just infinitely many widths at any fixed ratio.
