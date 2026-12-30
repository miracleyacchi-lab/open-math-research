# Equation-free generic inner projection: exact arbitrary local mixed ranks and true block splitting

30 December 2026 JST. Mathematical proof candidate, independent of projective σ-section methods. This gives a genuine alternative for high residues/low k when actual degree and block-allocation gates hold. It does not solve all primitive perfect ratios or arbitrarily large blocks.

## 1. Coordinate B_D sets and generic inner projection

Let X=prod_i P^{a_i−1} be the actual base Segre, N=∏a_i, S=Σ(a_i−1). A set of q0 coordinate tuples in the full tensor grid has the B_D property if any two multisets of at most D tuples of the SAME positive size that have the same per-factor coordinate multisets are equal as multisets. Equivalently the degree-j products of its coordinate monomials are distinct monomials for every 1≤j≤D. (Different sizes automatically have different multidegree.)

Project from the complementary N−q0 true pure coordinate vectors. The projected X has precisely those q0 monomial coordinate functions, so no nonzero homogeneous polynomial of degree 1≤j≤D vanishes on its image: distinct products are linearly independent in the actual polynomial ring over C. For N−q0 unrestricted generic true pure center marks, the same absence of equations holds on a nonempty open. Indeed their independent-span rank chart gives a quotient W0 of dimension q0; at each j the symmetric-power restriction map Sym^j(W0^*)→H^0(X,O(j,…,j)) is a linear matrix of polynomial/rational functions on that chart. Its injectivity is a nonzero rank minor, witnessed by the coordinate complement. Intersect finitely many j rank opens. The induced actual projected pure vectors span W0. This property means, in particular, any nonzero polynomial multihomogeneous of separate degrees ≤D on any finite tuple of W0 variables cannot vanish on the entire actual projected pure tuple: tensor the injective homogeneous restriction maps over C for the separate variables. We use this multihomogeneous version, not the false assertion that projected pure points themselves form an arbitrary open set of W0.

Two explicit B_D constructions:
(a) Coordinate tuples a code of mutual Hamming distance >m−ceil(m/D) automatically B_D. For equal marginal multisets of size j≤D choose a tuple of first multiset; its matching coordinates across the j tuples of the second multiset force it to match one of them in ≥ceil(m/j)≥ceil(m/D) positions; by distance it is the identical tuple. Cancel one occurrence and induct. For example field q_field≤a_min with q_field≥m, evaluations of polynomials of degree <ceil(m/D) at m distinct field elements form a code of size q_field^ceil(m/D) of distance ≥m−ceil(m/D)+1, as any nonzero difference polynomial has at most degree roots. The field symbols label ordinary complex coordinate indices; the monomial independence proof is over C.
(b) A probabilistic sparse-grid code, often allowing sublinear growing D and mixed alphabets. Assume D≤a_min and
   e^{1+m/2} q0 (2D)^{m/2−1} / sqrt(N) ≤ 1/2.             (C)
Then there exists a B_D set of q0 coordinate tuples. Proof by sampling q0 labeled tuples independently uniformly in the mixed grid. If two different multisets of same size ≤D have equal marginals, cancel common tuple multiplicities. Their support consists of t≤2D distinct tuple labels, t≥2, and at every factor each coordinate occurring among these support tuples occurs in at least two tuples (one from each sign). Thus it suffices to avoid every subset of labels of size 2≤t≤min(2D,q0) with that property in all axes; avoiding t=2 also rules out duplicate labels. For a fixed t-subset, on axis dimension a_i its probability of all used coordinates repeated is at most
    Σ_{u=1}^{floor(t/2)} binomial(a_i,u)(u/a_i)^t
    ≤ (e t/a_i)^{t/2}.
For the bound use binomial(a_i,u)≤(e a_i/u)^u, then e^u(u/a_i)^{t−u}≤e^{t/2}(t/(2a_i))^{t/2} as t≤2a_i and u≤t/2; number of terms ≤2^{t/2}. Axes independent. Union bound over binomial(q0,t)≤(e q0/t)^t label subsets gives probability ≤[e^{1+m/2} q0 t^{m/2−1}/sqrt N]^t. Since m≥3 and (C), total over t≥2 ≤Σ(1/2)^t=1/2<1. Thus some distinct tuple set avoids every such stopping subset and is B_D. This is a rigorous existence proof, no numerical-only or random unverified rank claim. Either code condition or any genuine independently supplied B_D construction suffices.

## 2. Actual local mixed block rank via arbitrary quotient witness

Fix p total generic pure radial marks in base V, q=N−p≥S. Select A0 actual active labels among these p marks, and a genuine last-coordinate block of dimension D≥1. Suppose:
* actual generic A0 ordinary affine base tangent spaces independent;
* choose integer q0 with max(q,A0 S)≤q0≤N−A0, and a genuine B_D code of size q0 from §1.

Then the mixed block formed by these A0 active true reduced tangents and all p radial fibers into this D-dimensional actual last-coordinate space has generic rank
    min(ND,pD+A0 S).

Proof. Choose p0=N−q0 of the p marks including those A0 active labels. In the quotient W0 by their actual p0 radial vectors, the A0 reduced base tangent spaces (S each) can and generically do remain direct: before quotient, actual A0 affine tangent sum independent dimension A0(S+1), then add p0−A0 generic remaining pure radial vectors, possible because A0 S+p0≤N. This is rank-open. Combine it with the independent nonempty actual p0-center rank open of §1 on which projected X has no homogeneous equations up to degree D. Both hold on a common actual tuple.

Now temporarily allow an arbitrary additional linear quotient W0→Q dimension q. Because A0 reduced spaces are direct, their images can be freely prescribed as chosen actual abstract S-dimensional subspaces of Q (each restriction is an isomorphism to its target), and the quotient map can extend surjectively to W0 if those images do not already span Q. Prescribe them as coordinate subspaces generated by S distinct coordinate axes of Q, allocated cyclically by taking A0 successive blocks of S indices in a q-cycle. Because S≤q, no within-owner repetition; axis counts differ by at most one. Their union spans min(q,A0 S) coordinate axes. Thus if not full, unused complement of their original direct sum in W0 suffices to extend to surjection, since q0≥q.

Choose A0 genuine nonzero last vectors z_i in C^D with every ≤D distinct vectors independent (finite rank opens, e.g. Vandermonde). For each coordinate axis of Q the corresponding reduced tensor contribution is the span of the z_i assigned to it. In the subabundant case A0 S≤qD, each axis count≤D, so all independent. Superabundant case A0S≥qD, each count≥D, so all axes fill. Hence reduced rank min(qD,A0 S) at this *arbitrary-linear-quotient* witness, used only to establish a polynomial nonzero.

To turn it into genuine extra pure markers, let w_1,…,w_{q0−q} be a basis of arbitrary quotient kernel in W0. Combine fixed actual reduced tangent basis columns tensored with the chosen z_i, and the radial columns w_j⊗e_l for l=1,…,D. At the above artificial witness their matrix rank is (q0−q)D+min(qD,A0S). Select a nonzero minor of that size. Its determinant polynomial in the variables w_j is multihomogeneous, separate degree at most D, because w_j occurs only in its D radial columns. By §1, its restriction to genuine projected pure tuples cannot vanish identically. Thus there exist actual extra pure markers projected into W0 with this minor nonzero; also choose them independent, by the common nonempty opens on irreducible actual tuple product (true projected pure products span W0). The arbitrary quotient has now been completely replaced by actual pure-derived radial lines. The resulting true reduced rank modulo those extra radials is at least min(qD,A0S), matching the dimensional upper bound. Add all pD true radial columns, proving the block rank. Rank openness gives conclusion on unrestricted generic full p actual mark tuple. We never assert arbitrary linear quotient maps themselves are physical; only a polynomial minor is transferred through the proved degree restriction property.

This also proves a useful intersection variant: for b fixed projected subspaces U_i, intersection after quotienting by t further independent vectors is kernel of the true difference system u_i−u_1=Σ_j λ_ij w_j. When projected dimensions individually preserve (quotient misses each U_i), that kernel identifies with the common projected intersection. Each relevant rank minor has separate degree≤b−1 in each w_j, since at most one column per difference for that marker. If projected pure X has no equations through degree b−1, any generic arbitrary-linear-quotient intersection dimension is also attained by actual pure further projection. For initial direct U_i, abstract generic quotient yields intersection expected max(0,Σ dim U_i−(b−1)q) when individually injective (independent arbitrary subspace images). As above ensure directness on the first projection open and individual injection on the last actual open. This variant may be useful for true multiple-group relation geometry; it does not imply arbitrary many subspaces without its degree/code gate.

## 3. Global block decomposition, exact arithmetic condition

Now original last dimension d, p generic actual base marks, A≤p active, q=N−p≥S, desire actual rank min(Nd,pd+A S). Choose any partition d=Σ_l D_l into positive integer widths, assign A_l distinct active labels to each, Σ A_l=A. If all local signs are compatible, the result follows:
  column/subabundant: require each A_l S≤q D_l;
  row/superabundant: require each A_l S≥q D_l.
For each block assume §2 true local rank gates with its own A_l,D_l,q0_l. Its nonempty open in full p physical pure tuple intersects every other block's open: each proof uses the designated active label subset and the same p radials, with all other owners temporarily passive; relabeling produces a legitimate rank-open on the whole product. Assign actual last vectors of each block inside its independent coordinate subspace of dimension D_l. Reduced contributions then direct across blocks; radial fibers common across all last directions, so global rank exact. In the row case one may simply choose a sufficient subset of active labels A_l whose local row blocks fill (ignore any remaining active owners temporarily while their pure radials remain present, then append their true tangent columns; ambient span already full). Thus an upper gate on A_l need only cover the minimal needed local counts.

Uniform explicit sufficient local conditions for any width D_l≤D_max and owner count A_l≤A_*:
  actual base A_* affine tangent independence,
  q0=max(q,A_* S)≤N−A_*,
  a B_Dmax coordinate set of size q0 via §1.
Use same q0 and code for all blocks, preserving directness of each active subset. For q=kS+σ with 0≤σ<S, take A_*=ceil(q D_max/S)≤(k+1)D_max, enough for both signs.

To allocate compatible signs for ordinary critical ranks r=p=A, check directly:
* column case capacity Σ_l floor(q D_l/S)≥A;
* row case requirement Σ_l ceil(q D_l/S)≤A.
Distribute integral counts accordingly, or ignore spare active labels in row case.
For example a **single denominator gate covers both signs and all remainders**: let g=gcd(q,S), B0=S/g. If B0≤D_max, divide d into blocks of width B0 and one remainder if needed. Full width blocks have integer qB0/S, so Σ floors=floor(q d/S) and Σ ceils=ceil(q d/S), exactly compatible with the respective global sign. Thus both critical ordinary signs at any format whose literal q's reduced denominator and local code/rank gates meet this (test each critical separately) are solved, even σ near S and no projective base-locus width gate. No claim all primitive denominators meet the code gate.

More generally choose a width b≤D_max and remainder r0=d mod b. For column sign the exact arithmetic loss relative real capacity is
   floor(d/b)*{q b/S}+{q r0/S}.
For row sign the exact excess is
   floor(d/b)*(ceil(q b/S)−q b/S)+(ceil(q r0/S)−q r0/S).
If the actual critical signed room divided by S covers the respective loss/excess, global allocation and §2 prove its sign. These are explicit integer/rational residue conditions on arbitrary dimensions; widths can be selected by best lower/upper rational approximation of q/S or any other exact available partition. No independent random matrix assumption.

## 4. Scope with growing local widths and top residues

For illustration with base m≥3 all axes proportional to n, k fixed, q=Θ(n), S=Θ(n), take local D_max and A_*≤(k+1)D_max. Then q0=O(D_max n). The random code sufficient inequality (C) holds for D_max up to a sufficiently small constant times n^{1−2/m} k^{−2/m}, as q0(2D_max)^{m/2−1}=O(k n D_max^{m/2}) and sqrt N=Θ(n^{m/2}). Actual base A_* tangent independence from proven BC far theorem and q0≤N−A_* hold at these sublinear widths for large n. Deterministic distance codes may help fixed D_max. Thus this method permits exact physical mixed blocks of growing width independently of residue position σ (including σ arbitrarily close S), no normal-section base ruling obstruction whatsoever. Its limitation is the actual integer allocation across last blocks: primitive perfect ratio may require width S, and near-perfect opposite signs can have rounding slack too small for available widths. No assertion that every such ordinary format is covered.

This is an independent general local rank mechanism, potentially useful alongside existing high-k no-width and low-k star/overlap proofs. No blanket AOP or priority claim.
