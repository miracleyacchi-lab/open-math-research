# Dependent-label packing and arbitrary remainder second-order routing

2026-12-04 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical remains open. M (mathematical sufficient theorem) + C (exact computations), Lean P pending. Start ledger a1c30869954dbba717f8cb4805f8564735a09516, source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Depends on literal double-limit equations from ../split-second-order-triangular-parity/PROOF.md (blob dd268d132512aa1c1012f0e5b717b3782d20c95e), but not its independent-common-label hypothesis. Compact proof, not byte-identical to ZIP detailed proof.

## 1. Arbitrary dependent-label lower bound

Take an a-by-b grid of r marked cells, ordered supports R_h of degrees d_h. Each earlier position k (zero-based) sends its token, of weight d_h-1-k (all pairs with later marks), to one other row p. Literal factors x_hi=e_h+eps*tau^k e_p (last mark unperturbed), y_hi=f_i+eps V_hi, z_hi generic. The cited double limit tau->0 first, then eps->0, gives base evaluations at holes and recovered evaluations H(e_p,V_hj-V_pj,z_hi) at marked endpoints j. Column-star diagonal evaluations follow from first arm at (h,j) minus third arm at (p,j). Nonzero minors lift to actual differential; no equality of singular and generic differential is claimed.

Fix p. P its own labels; hole j has base label set S_j (P, column-j labels, routed evaluations there). All routed evaluations at a fixed hole are distinct and new (pairs used once, evaluating labels belong to another row and different column). K_j=ann(z_(S_j)), B_j=[c-|S_j|]_+, D=sum B_j generically. For each donor row h sending any token to p, direction group g=(h,j) at shared marked endpoint j has distinct label set L_g (column-star diagonal plus routed partners). Directions V_hj-V_pj are freely independent for FIXED p. Non-donor stars are W single-label evaluations with distinct labels outside P, donor labels, and all S_j.

For ANY map phi from donor direction groups to holes, specialize each direction on holes to coordinate e_phi(g). Put U_j=(union_{phi(g)=j} L_g) minus S_j. The specialized donor rank is exactly R_phi=sum_j min(B_j,|U_j|) because each union of distinct generic z labels has rank min(c,cardinality); all finitely many minor conditions hold together. This does not require independence of the entire donor label union. Variables at separate holes are disjoint. Generic rank is AT LEAST this specialized rank. Non-donor stars add min(W,D-R_phi) to this witnessed rank by independently selecting their labels/directions: rank-one evaluations supported at a hole with arbitrary z span the residual dual. Thus a full-row sufficient condition is D<=R_phi+W. Row witnesses can differ, since their nonzero minors lie on the same irreducible actual V,z parameter space; product nonzero gives simultaneous full rank, and the two-limit argument lifts it. Dominant tensor-sum map plus constructibility and dimension lower bound yield expected generic rank if r=ceil(abc/(a+b+c-2)).

## 2. Uniform packing on unmarked columns

Suppose H wholly unmarked columns, each with S_j=P and C=c-d_p>=0. Each donor has <=H direction groups; each group has <=D0 labels. Distinct donors have disjoint label sets. Place the groups of each donor on distinct holes, matching descending group sizes padded with zero to ascending current loads. Every column has distinct assigned labels. Spread stays <=D0: for x<=y and u>=v, |(x+u)-(y+v)|=|(u-v)-(y-x)|<=max(old spread,weight spread). If Trect=sum_g |L_g| <= H*C-(H-1)*(D0-1), max load <=C: otherwise m>=C+1 gives total>=H*m-(H-1)*D0>=H*C-(H-1)*(D0-1)+1. Hence all donor rows independent on the base residual, with NO bound on common label count. Even if this inequality fails, sum min(C,load_j) is a valid lower bound. Not an exact generic rank formula in general.

Obstruction to extending the independent-label maxflow unchanged: two complete rectangles with direction and label spans U_i,V_i of dimensions u_i,v_i in H,C dimensions have intersection (U_1 intersect U_2) tensor (V_1 intersect V_2), by bases adapted to the pairs of subspaces. Exact generic rank u_1 v_1+u_2 v_2-[u_1+u_2-H]_+[v_1+v_2-C]_+. H=C=3,u_i=v_i=2 gives rank7 rather than8. This is a local-model obstruction, not a counterexample to Friedland.

## 3. Pure packing with arbitrary counts and no self route

a=P+Q,P,Q>=1,d>=2. P lists of weights 1,...,d-1 and Q lists of weights 1,...,d. For ANY a nonnegative integer bin capacities summing to total weight, descending greedy succeeds: if weight w>=2 cannot be placed, total remaining capacity<=a(w-1), but all a copies of smaller weights are still unplaced, totaling a*w*(w-1)/2>=a(w-1), besides current w. Weight1 is immediate. Tie-breaking arbitrary. No prohibition on capacity1.

Assign bins to physical receiver rows after packing, separately within each degree class. Bin total weight <=B means it forbids <=B sender labels. Every source forbidden by <=d bins. In a class of size n>=B+d, any bin subset of size <=n-B has union of allowed labels >=n-B; larger subsets have size>d so every label allowed by at least one bin. Hall gives perfect matching, no self. Direct matching may work even outside this inequality. No repeated grouping, no gcd condition.

## 4. Global sufficient theorem

For oriented (a,b,c) and expected r, r=ad+Q,P=a-Q, assume d>=2,0<Q<a. S=b+c-2,
X=bc-r-d*S+d(d-1), Y=bc-r-(d+1)*S+d(d+1),
Wtot=P*d(d-1)/2+Q*d(d+1)/2,
U=ceil(max(0,X)/2), V=ceil(max(0,Y)/2),
slack=Wtot-P*U-Q*V, B=max(U,V)+ceil(slack/a).
Assume slack>=0, min(P,Q)>=B+d. If some integer l>=1 with H=b-d-l>=d+1 satisfies
 c>=d+1+ceil(Q/l)+B,
 (d+3)B<=H(c-d-1)-(H-1)d,
then the r-term actual differential is surjective, proving the conjectured generic rank in its sorted critical nonexceptional range.

Proof: every row has d core columns; each large row one extra petal among l, balanced multiplicity <=ceil(Q/l), ordered last. H wholly unmarked columns reserved. P bins lower quota U, Q bins V, distribute slack evenly, maximum B. Section 3 gives pure self-free routing. T_p=twice quota>=X or Y. Core always marked; at any petal hole base has <=d+1 own + ceil(Q/l) column + B routed labels, since each incoming token hits a petal at most once (extra ordered last); no overflow. At most B donors, <=d+1 direction groups each, <=d+1 distinct labels per group, <=2B directed routes. Thus Trect<=(d+3)B. Section 2 gives all donor equations independent (even |P union F|>c). With E=sum of column degrees on p's marked columns, D=(b-d_p)(c-d_p)-(r-E)-pure, Trect+W=E-d_p+overlap. Difference D-(Trect+W)=bc-r-d_p*S+d_p(d_p-1)-T_p<=0. Section 1 proves full. An alternative certificate uses actual matching, support and per-row assignment ranks directly, rather than uniform inequalities. General mixed parity and dense cases remain open.

## 5. Coprime unbounded family

Every integer d>=2,k>=1: Q=d(d+1), M=2Q+3, b=dM,c=2d+QM k,a=(M-1)c-b+2-(d+1),r=ad+Q. Sorted b<=c<=a<=(b-1)(c-1) by substitution (upper difference=(d-1)Mc+d>0). bc=d(a+b+c-2)+Q; slack of expected ceiling is QS>0 and QS<=2Q(c-1)<Mc-(d+1)=a+S, so r expected. X=d(d-1),Y<0,U=d(d-1)/2,V=0, packing slack=Q^2/2<a, B=U+1. min(P,Q)>=B+d, l=1 satisfies (2) since H>=d+1,c>=QM>=d+1+Q+B and H(c-2d-1)+d>=(d+3)B. a=1 mod Q, gcd(a,Q)=1; r mod a=Q; r mod b=-d(c-2) nonzero (c=2d mod M and 0<2d-2<M); r mod c=-d(b-2) nonzero (0<d(b-2)<c). Thus all axes and degree unbounded, no repeated grouping possible, no axis divides r. Nonperfect family; literature overlap not assessed.

Remaining: general mixed parity, dense regime with few unmarked columns, exact dependent-label rank in arbitrary patterns, all-format allocation, unrestricted multi-active-row rank, geometry Lean, original conjecture. No official submission or old repository writes. Sources https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 ; https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ .
