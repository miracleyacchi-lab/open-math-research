# Mixed width-four rank for odd own population, from three constant-size exact head seeds

2027-01-01 JST. Actual characteristic-zero mixed tangent theorem for width four and arbitrary own count t in [4,min(B,C)]. Even t is already a direct consequence of CP0813 equal binary splitting and is explicitly NOT treated as new. The new argument covers odd t>=5 via three fixed small algebra head/cross seeds and a general symbolic expansion for all t. Full local expected ranks, not a mixed-sign global claim. No sequential axis/width sweeps.

## 1. Exact statement and previously known even case

For vector dimensions (4,B,C), own full affine tangent count t with 4<=t<=min(B,C), auxiliary pure first-arm count s>=0, true generic span rank is
    min(4BC, t(B+C+2)+4s).
Own pure factors and external B,C pairs actual and independently variable. For even t, split A into two binary planes, each owning t/2 actual marks. Each pair also sees s+t/2 external products. CP0813 exact binary rank for t/2>=2 gives
    2*min(2BC,(t/2)(B+C)+2(s+t/2))
      = min(4BC,t(B+C+2)+4s).
Common actual projected local pair rank opens intersect as in CP0813, and direct sum A arms yields the stated rank. This even case is known; we now prove new odd t case with constant seeds and general physical expansion.

## 2. Actual own conormal and simple hyperplane configurations

Let odd t>=5 and p=B-t,q=C-t. Choose own marks x_i⊗e_i⊗e_i, with x_i∈C^4 such that every four different x_i independent (nonempty open, e.g. moment curve). Any smaller distinct subset independent. Let W_i=x_i^perp plane of dim3, W_ij=W_i∩W_j of dim2. Actual own conormal H (C^4-dual valued bilinear form):
- head diagonal zero,
- offdiag (i,j) arbitrary independent W_ij vector,
- head i×Ccore or Bcore×head i arbitrary independent W_i vector,
- core×core arbitrary C^4-dual (4 dims).
Dimension
    Cdim=2t(t-1)+3t(p+q)+4pq=4BC-t(B+C+2).
Thus own full tangents independent. Auxiliary pure mark y⊗z imposes actual four scalar H(y,z) components. We build an ordered external list imposing 4 new independent constraints per mark up to the possible final remainder1..3. 

## 3. Three exact characteristic-zero head/cross seed dependencies

The only small-size numerical dependencies are these three fixed rational true linear-algebra seeds (not solving a sequence of global secant formats):
- head block of 5 indices, x_1..x_5 in C^4, all its off-diagonal cell W_ij variables dim40, 10 actual pure products supported on that 5×5 head block give full40;
- head block of 7 indices, corresponding dim84, 21 actual pure products supported on that 7×7 block give full84;
- disjoint row block of 5 head indices and column block of 2 head indices (total 7 distinct x), all its 20 scalar variables (W_ij dim2 per cell), 5 actual pure products supported on the 5×2 rectangle give full20. Transpose for 2×5.

The raw fixed input file seeds.json contains their integral actual x vector, y,z components. Each x is moment-curve (1,lambda,lambda^2,lambda^3) with distinct lambda=1,...,5 or7. The exact replay verify_seeds.mjs constructs RAW linear equations on four coordinates per off-diagonal/rectangle cell:
    dot(x_i,H_ij)=dot(x_j,H_ij)=0,
    sum_{ij} y_i z_j H_ij[k]=0 for every mark, k=0,...,3.
It reduces those full square systems mod1009 (all data integral), proving ranks respectively 80/80,168/168,40/40; reduced conormal ranks40/40,84/84,20/20 independently checked. Nonzero mod-prime raw determinant proves nonzero rational determinant and characteristic-zero full rank at those exact inputs. No lifting of an arbitrary finite-field abstract matrix assumed. Since each x_i pair independent, the own cell constraint dimensions true. Each mark in the seed eliminates exactly four new rows in any order because the full conormal evaluation matrix square and invertible. The three seeds make nonempty rank-open conditions in the actual supported block vectors and physical x parameters.

## 4. Expand all odd head sizes with true common x, not independent cross copies

If t=5 or7 use its head seed directly. If odd t>=9, partition the t head indices into ONE 5-head block and m=(t-5)/2>=2 disjoint two-head blocks (pairs).

Fill the 5-head block by the first seed. Fill every rectangle between the 5-head block and a pair via the 5×2 seed (transposed when needed). Fill each oriented rectangle between two DIFFERENT pairs by this exact symbolic 2×2 rank:
Rows i,k and cols j,l are four distinct head indices, x_i,x_k,x_j,x_l form a basis of A. In its dual coordinate basis, each of the four components occurs in exactly TWO relevant cell variables: for component i or k one row of two cols; for component j or l one col of two rows. Thus the actual products supported on rectangle with y=(1,1),z=(1,1), and y=(1,2),z=(1,3) give rank2 at each component independently (both vectors nonzero coordinates and two distinct slopes), filling all8 variables in 2 marks of rank4 each. This uses actual pure products, not separate per-component evaluated rows. Rectangles occupy disjoint sets of head cells; diagonal absent in cross-blocks.

The seeds need not use identical special x_i assignments across distinct rectangles. For each required supported head/cross seed condition, its physical x restricted to that set and its own auxiliary pure factors range freely; the fixed seed exhibits a nonempty rank-open in the SAME larger unrestricted x tuple and all block-labeled pure external parameters. Extend other coordinates freely. The simultaneous any-four independence is another nonempty open. Finite intersection in this irreducible parameter space yields a single actual x tuple and pure products making all blocks full. No requirement that X-values in the three small seed witnesses literally coincide in different blocks. This is the same legitimate common-open principle as CP0813/ternary proof.

After these marks, every head cell killed except the two reciprocal offdiagonal cells within each two-head block. Label pairs (a_i,b_i), i=0,...,m-1. For each i use actual mark
    y=e_(a_i)+e_(b_(i+1)),  z=e_(b_i)+e_(a_(i+1))
with cyclic i+1 modulo m. Its residual cells are precisely forward arc (a_i,b_i) and reverse arc (b_(i+1),a_(i+1)); both crossed cells between distinct pairs already killed. Their W-space direct sum is A^* because endpoints four distinct with independent x (intersection zero, each dim2). Thus rank4, fills these 4 variables. Cyclic assignment uses every within-pair forward and reverse arc once; m>=2 essential and t=7 handled by own seed separately. All head variables therefore filled in blocks of4, for arbitrary odd t>=5.

## 5. Exact strip pairing in groups of four and all remainders

First fill each core×core cell by its one pure coordinate product, rank4. For strips the plane variable now is a hyperplane W_i (dimension3) for each head i and each core coordinate, either orientation. Given r<=4 such residual cell variables with DISTINCT heads i_1,...,i_r, if actual pair-sum evaluations of consecutive variables are available, the r-1 sum marks each give rank4 (for r>=2). Indeed after one sum relation v_1=-v_2 residual lies in W_i1∩W_i2 dim2. After k-1 sum relations, variables restricted to signed common vector in intersection of k independent hyperplanes dim4-k. Adding next W_i(k+1) of dim3 gives full sum dimension4 and new intersection dim3-k (true any-four independence). Thus for r=4 three marks kill all12. For r<4, one final single cell mark kills last intersection dimension4-r (when r=1 directly last3). All earlier rows4 and only last remainder<4.

Within one core coordinate, pair sum of head cells from W_i,W_j realized by sum B heads against that Ccore vector or transpose. Across two different core coordinates in same orientation, use sum of the two head coordinates and sum of two core coordinates; crossed cells are zero when omitted head sets of the two coords disjoint (or singleton different). Across opposite orientations, choose y=head_i+Bcore_u, z=head_j+Ccore_v; extra head and core cells already killed. These are actual same physical pure products, not independently prescribed matrix components.

For each literal core coordinate group all but t mod4 heads into groups of four. Use successive pair sums for each group in that coordinate. Omitted heads can be chosen independently per core coordinate. There are two odd cases:
- t≡1 mod4: one omitted plane per coordinate. Pool groups of4 across coordinates, with distinct heads selected within each group, use successive pair sums as above; crossed cells already killed because one omitted head per coord and distinct. Final r=1,2,3 leftover planes with distinct heads handled by chain+last4-r.
- t≡3 mod4 (odd t>=7): three omitted planes per coordinate. Order all literal core strip coordinates (either orientation) arbitrarily. Choose omitted heads A0={1,2,3} for the first coordinate, A1={4,5,6} for next, alternating these DISJOINT sets throughout. Form the ordered list of residual planes by listing those 3 heads in fixed order per coord. Every 4 consecutive planes in this list have distinct heads (pattern period6 with six distinct). Partition consecutively into groups of4, final r<4. Consecutive sum marks within one coordinate have no cross issue; across coordinates in the same orientation their omitted sets disjoint, so cross cells already killed; across opposite orientations head/core already killed. Thus genuine rank4 per chain mark, full groups filled; final remainder by chain and last 4-r. This works for any count of core coordinates including zero. t5 uses first case, t7 second.

All H variables removed in blocks of4 up to a single final remainder. Select prefix of this actual list for any requested s smaller than saturation, append arbitrary external marks afterward. Own tangents full parameter rank plus these exact increments gives min(4BC,t(B+C+2)+4s), witnessed in actual physically supported factors. Hence generic rank exact by nonzero minor rank-open. No other numerical dependency.

## 6. Direct global same-sign split into widths 2,3,4, any axis

After independent acceptance of width3 theorem, combine CP0813 binary, exact ternary local source, and this width-four rank. For each chosen split axis of vector dim a, partition into groups of dimensions d_i in {2,3,4} (any arrangement sum a), with t_i own labels satisfying d_i<=t_i<=B (other dims B<=C), sum_i t_i=R. Foreign labels contribute exactly full A_i first-arm pure fibers. Actual projected local rank by respective source
    min(d_i BC, t_i(d_i+B+C-2)+d_i(R-t_i))
     = min(d_i BC, d_i R+t_i ell), ell=B+C-2.
Common projection rank opens intersect on same actual supported-axis factor family, as in CP0813 and AOP Thm3.4/3.5. Thus if all projected rooms have lower sign get global independence; if all upper sign get ambient full. This is new flexibility when a width-four group has ODD own count t (equal binary split impossible at some mixed residues). We do not re-label even own t width-four as novel.

For literal R with H=BC-R>=0, lower capacities P_d=min(B,floor(dH/ell)); upper minima Q_d=max(d,ceil(dH/ell)). Lower at subabundant R requires total R between a and sum P_d, and used P_d>=d. Upper at superabundant R requires sum Q_d<=R<=B*#groups and used Q_d<=B. Integer population fill within bounds straightforward. For counts n2,n3,n4 solve 2n2+3n3+4n4=a with these affine inequalities (nonnegative integers). No proof from arbitrary mixed signs. Exact lower/upper at the two critical ranks can use different axis/profile as always; lower/ceiling remain separate unless perfect. Later dispatcher can avoid scanning profiles: for given n3 with parity a, n4 bounds 0..floor((a-3n3)/4); n2=(a-3n3-4n4)/2, all sums affine, lower use extreme n4 by sign P4-2P2, upper Q4<=2Q2 if valid so maximize n4 subject to max-capacity inequality. Solve remaining affine intervals by n3 mod4 (constant many cases); invalid width types force their counts zero. Scope extension useful particularly near mixed rounding when width4 group can absorb odd own count directly.

No exact AOP statement outside these true local gates, no duplicate credit for earlier full min≥161 etc. The named width3 source remains a separate combinatorial dependency and only combine after its own independent acceptance; width4 local proof does not consume it. No fixed axis sweep. Three constant-size GF seeds are the sole computational algebra inputs, all raw integer factors stored and rerunnable; rigorous char0 implication as §3.

Sources: CP0813 immutable 06d1b8964a768d493e4f1114fd8f184264c9cbad source SHA87eba4a70be7b7f56f5b49ab4fa7acb9392cb54b270d55acb81518b8c513f687 (even width4 source and global splitting); AOP arXiv:math/0607191 Thm3.4/3.5 prior same-sign principle. Ternary local source separately saved SHA b3ab22cd3c7251bf831558f5bf0fac63adc820f8429d7895c44fbd5003fefca4 (consume only after independent acceptance). No H3/Lean work, no official submissions. Independent mathematical and exact seed reproduction audit requested.
