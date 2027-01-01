
# Independent audit: an infinite room-one family, ordinary three-core independence, and a small exact m=6 certificate

Scope: mathematical proof and finite-field replay, not Lean. No assertion of full AOP conjecture and no new classification novelty claimed. The positive exact witness is for the floor-critical rank of (5,5,13,13) only. General family t>=9 and ceil-critical rank are not closed by this artifact. Source context: AOP CP0755, fixed-core quotient lemma; mixed-repair lane supplied the t=6 path construction and seed. This replay independently implements linear algebra and verifies its reported values without forming a 4225-by-4224 raw matrix.

## 1. Exact family arithmetic

Let t=3k >=3, a=t-1, b=2t+1, N=a^2 b^2, T=2a+2b-3=6t-3, r=(t^2(2t-1)-2t)/3. Since ab=t(2t-1)-1 and T=3(2t-1), we have N=Tr+1; thus r=floor(N/T) with room 1.

For any chosen dimension d in {a,b}, put H=N/d-r and G=T-d. Then dH-Gr=1, so gcd(H,G)=1, and G>d. At any proper split 0<u<d with population l, the room uH-Gl is not zero (otherwise G divides u). Its complement is not zero either. Their sum is 1. Thus no same-sign split exists. Every arithmetic specialization loss is at least one. In the b-axis split with u=6 and l=2t^2-2t-1, direct expansion gives 6H-Gl=2, and the complement has room -1. This is a proper split even for t=3, with 0<l<r. Thus the minimum arithmetic loss is exactly one for every t in the family.

Define h=ak-1, G=4a=12k-4, H=a^2 b-r, q=H-hG=10k-3, s=G-q=2k-1. Then r=b h+(b-k). For k>=2 the b labels split into k-1 groups of six labels and one group of seven labels, with extras 5 per six-label group and 6 in the seven-label group. Counts: 6(k-1)+7=b; 5(k-1)+6=b-k. The six-label group selected as receiver has 6h+5=l. The right subspace of dimension b-6 contains k-2 other six-label groups and the seven-label group.

## 2. Independently audited general ordinary-core lemma

The affine tangent spaces at ak=h+1 general pure points in W=A tensor B tensor C, dimensions (a,a,b), are independent. Proof over characteristic zero:

Split A into k-1 summands of dimension 3 and one summand of dimension 2 (so their dimensions sum to a). Place a points in each summand. To prove that one fixed summand M of dimension m in {2,3} attains the required rank, choose its a own points x_i tensor e_i tensor f_i, i=1,...,a, with pairwise distinct first-factor lines span(x_i). Other summands' points contribute only M tensor y_j tensor z_j in this summand. In the M-valued cells of B tensor C, the sum of own affine tangent spaces has dimensions:

* i=j<=a: full M, dimension m.
* i≠j, i,j<=a: span(x_i,x_j), dimension 2.
* column ell>a: span(x_i), dimension 1.

The total is ma+2a(a-1)+a(b-a)=a(m+a+b-2), equal to the sum of individual tangent dimensions. To accommodate the a(k-1) outside points, assign distinct disjoint row pairs per column ell>a, with core marks (e_i+e_j) tensor f_ell. In the quotient of own spaces, the outside map M -> M/span(x_i) plus M/span(x_j) is injective because the two first-factor lines meet trivially. Different pairs have disjoint cell support. Available capacity is (b-a) floor(a/2)=(a+3)floor(a/2), at least a(k-1): using floor(a/2)>=(a-1)/2 yields difference at least (a^2+10a-9)/6>0. Thus own and all outside directional summands have the expected independent affine ranks.

This choice proves nonemptiness of the rank-open condition separately for each M. All these conditions apply to the same irreducible parameter space of independently chosen nonzero marks restricted to the prescribed summands. Their finite intersection is nonempty, hence all summand ranks hold at a single common generic choice. Sum over M proves the asserted independence of ak full three-core tangent spaces. It also proves independence for fewer points by taking subsets. This argument does not assert independence for more than ak points.

Now take r generic core points, S their span. Pure points span W, so generic simple points add one dimension until filling W. Starting with h or h+1 independently chosen tangent spaces, add the remaining r-h or r-h-1 simple radial points. Using rank-open conditions again on the common irreducible parameter space, one may simultaneously achieve:

* dim S=r, since r<=dim W;
* the projected h tangent spaces of each ordinary group in W/S span hG, with each individual dimension exactly G (at most G after its radial is removed), by h(G+1)+(r-h)=r+hG<dim W;
* each extra tangent image has dimension G (apply the same argument to a list of h containing this point);
* every extra tangent image projects surjectively onto every incident slot quotient Q_v of dimension q, since adding that extra tangent to the h ordinary tangents gives rank min(dim W, r+(h+1)G)=dim W.

Every use of simple-point extension is justified separately for the finite collection of needed rank conditions. No claim that distinct endpoint maps can be made independently arbitrary follows from this open-intersection argument.

## 3. Exact path gate and its limitations

For ell consecutive edges, let U_i be the common projected tangent space of the edge mark, dim G. Endpoint maps alpha_i:U_i->Q_i and beta_i:U_i->Q_{i+1} surject by Section 2. The edge column matrix has +alpha_i at slot i and -beta_i at slot i+1. For homogeneous equations in all rows except the last, choose z_0 in ker(alpha_0), and recursively solve alpha_i z_i = beta_{i-1} z_{i-1}. Because alpha_i is surjective, this solution space has dimension ell*s (each new edge adds a free s-dimensional kernel). The final map theta to Q_ell is beta_{ell-1} z_{ell-1}. Therefore path rank = ell*q + rank(theta), path kernel dimension = ell*s-rank(theta), and path cokernel dimension = q-rank(theta).

For five edges, 5s=10k-5=q-2; maximal rank of theta means injectivity, and gives path cokernel 2. For six edges, 6s=12k-6=q+(2k-3); maximal rank of theta means surjectivity, giving path kernel 2k-3. These conclusions require the stated theta ranks, not merely endpoint surjections.

Even injective pairs of endpoint maps (alpha_i,beta_i) do not force maximal transfer rank. Take all U_i=Q plus K, dim K=s, and identify all Q_i=Q. Let alpha_i(x,z)=x, beta_i(x,z)=x+Jz for the same injective J:K->Q. Both endpoint maps are surjective and their joint map is injective. Nonetheless theta has image J(K) and rank s, as its value is J times the sum of free kernel coordinates. In particular this does not attain 5s for five edges, nor q for six edges. This is a counterexample to a linear-algebra implication, not a geometric defect example; the actual geometric incidence between projected tangent spaces must supply extra joint rank.

Assume all the required five-edge path maps injective and the one six-edge path surjective. Across all b slots, the only remaining donor kernel has dimension 2k-3 and the total receiver cokernel dimension is 2(k-1). This reduces the original expected rank to a transfer of rank 2k-3. If every shorter contiguous subpath of the donor is injective (which follows from suitable longer five-edge subpath injections), then a vector in the donor kernel with any coordinate z_i=0 would split into two shorter path kernels and vanish. Thus projection of the donor kernel to any one edge space U_i is injective. One possible precise sufficient remaining gate is to fix one such donor edge, project its faithful kernel image to the two-dimensional cokernel of each receiver path via a chosen endpoint slot, and show the stacked map has rank 2k-3. Coefficients into different receivers can vary independently, but the two rows inside each receiver are tied to the same physical displacement. The ordinary-core lemma and individual endpoint ranks alone do not prove this last gate. For k=2 the donor kernel dimension is only one and there is one receiver, handled by the certificate below. For t=3 (k=1) the five/six-path construction does not apply; the known defective example is not contradicted.

## 4. The exact finite t=6 replay

Run `node replay.cjs > new.json`; compare via `cmp new.json replay.json`; verify `sha256sum -c SHA256SUMS`. No secrets, external packages, or floating-point linear algebra are used. Node 32-bit LCG arithmetic uses Math.imul and unsigned shifts; all field products are exact small integers. The program computes all ranks by independent incremental normalized column elimination with elimination certificates (pivot entries / pivot rows and source indices). It retains the actual 128 pure core vectors, split labels, null relation, six gain vectors, and the pivot and rank evidence for every reduced moved matrix in replay.json. Pivot products are nonzero elimination data; no assertion that their sign equals a particular raw full-sized determinant is needed.

GF(1009), seed42, core dimensions (5,5,13). Split-axis width13, split6+7, r=128, populations59+69. Ordinary slots j=0..12 each have 9 core points i=9j,...,9j+8, with split mark e_j. Five extra points 117..121 have marks e_j-e_{j+1}, j=0..4. Six extra points 122..127 have marks e_{6+j}-e_{7+j}, j=0..5. Each pure core component is generated with first coordinate1 and remaining coordinates 1+LCGstate%1008. The LCG state starts at 42, recurrence state=(1664525*state+1013904223) modulo 2^32, drawn in the exact point/factor/coordinate order. Core rows ordered lexicographically with the last coordinate fastest, tangent replacement columns first axis then second then third, exclude e0 on each axis. The split labels need not be positive: negative entries are interpreted as integers and reduced modulo 1009.

The rank of S is 128; the quotient W/S dimension is 197. All 128 single projected tangents have rank20. Every ordinary slot group rank180, quotient dimension17. All 22 incident endpoint maps rank17. Left path 102 rows by100 columns rank100; right path119 rows by120 columns rank119. The code explicitly verifies the returned right-kernel vector against every original reduced right path row. The corresponding transfer theta ranks are 15 and17. Independently computed gain vectors into the left two-dimensional cokernel, moving one extra right label by +e5, in right extra point index order, are [371,133], [738,819], [408,557], [13,678], [321,72], [537,924]. These agree with the other lane's exact computation. Each of six distinct one-site moves is additionally verified by actual reduction of a 221-by-220 joined path matrix of rank220.

## 5. Why this is an exact characteristic-zero certificate

Every tensor tangent vector used is an integer product of integer components. The full affine tangent span always contains split-axis space C0 tensor S, from the split-axis replacement directions. Its rank is 13*128=1664 mod1009. Modulo it, the remaining core replacement columns are the split-label tensor projected core tangent columns. Ordinary labels are basis vectors, so their projected spaces are a direct sum and have total rank13*180=2340; modulo those spaces, the remaining extra-mark columns are exactly the joined path matrix used above. This is equality of the actual column-space dimensions, not an estimate or a random independence assumption.

Before moving any extra mark: rank 1664+2340+100+119=4223 mod1009. The characteristic-zero upper bound is 4223 because the direct-sum split has children rooms +2 and -1 (the right child loses at least one column; rows of left/right disjoint). A modular nonzero minor is a minor of the integer tangent matrix with determinant not divisible by 1009, hence the characteristic-zero rank is at least 4223; equality follows. For any one of the six one-site moves: rank1664+2340+220=4224 mod1009. A modular nonzero maximal column minor likewise lifts to an integer nonzero minor in characteristic zero. Since at most r times T=128*33=4224 columns can be independent, equality holds, i.e. expected projective secant dimension 4223 by Terracini at a generic tuple. Ambient affine dimension is 4225. No direct characteristic-zero numerical estimate is involved, and quotient basis changes never require a claim of integer invertibility beyond the mod-1009 rank argument.

This witness closes the floor-critical nondefectivity of the indicated tuple and all lower ranks by taking subsets of its 128 independent affine tangent spaces. It neither certifies the ceil-critical rank129 nor any larger t. The path transfer ranks and cross-receiver rank for general k remain exact geometric obligations.

