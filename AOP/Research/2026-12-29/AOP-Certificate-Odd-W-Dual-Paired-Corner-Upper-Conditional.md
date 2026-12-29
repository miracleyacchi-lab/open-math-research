# Odd W: dual paired-corner transfer and conditional low-gap even-width upper

Use the separate odd dual two-deficit paired axial theorem ONLY after its independent mathematical audit. This addendum states and proves the corresponding simultaneous corner combination and an explicit base-supply conditional consequence. W is a product of at least three odd small factors, dim M=2q+1, w=sum(d_i-1). A=C^n with n even, n/2>=M-1, B=C^b. Mixed actual state r full tangents, alpha A-fibers, beta B-fibers with r+beta=M n/2-1. All spans of actual pure labels. No H3/Lean or unconditional all-gap claim.

## 1. Dual paired corner

Suppose the old mixed state is full of column excess >=2, b>=w-1, and let
 L=M b-2(r+alpha), with 0<=L<=M(w-1).
Then n,b->n+2,b+2,r->r+M, alpha,beta fixed, preserves actual full span.

Use W'=W tensor new A2, even dim2M, and its exact perfect M points at B dimension w+1. Extract the corner moment map exactly as in Primal-Paired-Corner-Lower-Uniform: projecting B onto first two coordinates gives a full corner with K0 dim M(w-1), remaining w-1 B coordinates induce a genuine quotient moment isomorphism K0 -> Q_A tensor C^(w-1), where U_A span M actual W,A2 radial marks and Q_A=(W tensor A2)/U_A dim M. Moving the M new corner B labels into old-B directions makes these derivative images.

At zero the new-A edge receives U_A tensor B plus the r+alpha old W,B labels each with its entire two-dimensional new-A directions. We must show their projected columns independent and Q_A tensor the reserved w-1 old B coordinates surjects onto the remaining quotient of dim L. Put l=b-(w-1), choose l nonreserved coordinates.
- If l even, pair them. At generic actual U_A, the odd-perfect two-slice n=2 witness supplies M W,B labels in each pair, whose projected two A-direction columns fill Q_A tensor that pair independently. This is a nonempty open on U_A and the labels. Fill all nonreserved pairs, consuming M l/2 old marks. Assign remaining required marks in reserved coordinates by same pair construction and a possible singleton (up to q projected A-fibers independent there). The column count bound 2(r+alpha)<=M b guarantees capacity. The reserved coordinates span the remaining quotient.
- If l odd, fill l-1 via pairs as before. In last nonreserved coordinate, pair it with one reserved coordinate (exists since w-1>0). In the exact odd two-slice witness n=2, the q separate fibers in its nonreserved slice plus the one shared fiber project onto that entire Q_A slice: it had codim1 after the q fibers, and the shared fiber's two columns fill the last quotient (the exact 2x2 residual determinant3 proves this). These q+1 fibers are independent (subset of a perfect pair). Use remaining old labels in the same pair's q reserved-only fibers, then other reserved coordinate pairs/singleton. The lower count 2(r+alpha)>=M l and odd l,M implies 2(r+alpha)>=M l+1, just enough at least for the shared edge. The upper count ensures total capacity. Every such column subset independent, projection onto all nonreserved coordinates surjective. Hence the reserved block Q_A tensor C^(w-1) maps surjectively to the quotient L.

All these actual pair/singleton rank conditions on the same M U_A marks are individually nonempty opens. Choose U_A satisfying them and the intrinsic perfect corner moment open (projection of the perfect seed), then choose actual coordinate-labeled old marks in the nonreserved/reserved slots just as above. Movement into reserved coords via the exact K0 moment map is onto the actual new-A quotient. This gives a nonempty surjectivity open on the full actual old/corner/movement parameter space.

The new-B edge contains the r+beta=M n/2-1 old W,A labels repeated on new B2, plus M actual A_old fibers from the new corner W,B2 labels. It is exactly the two-deficit paired axial marker system, with independent columns and codim2. The audited dual marker repair gives a nonempty open where two old mixed-span kernel relations, by moving old B labels into new B2, yield independent images in that unique two-dimensional new-B quotient. This condition uses no new A2 labels (they remain free) and can intersect the new-A corner-surjectivity open. At zero old interior and corner are full, remaining cokernel exactly L new-A plus 2 new-B. Corner K0 motions (corner B labels into old B) map into new-A quotient; chosen old relations (moving old B labels into new B2) into new-B quotient. Old A-new and fiber extension columns may also change, but selected old kernel relations use only old interior coefficients, so their derivative images lie in new-B edge. Corner kernel columns unaffected by old moves. Both images are surjective onto their separate blocks on the intersection of nonempty opens. The full-row first-order minor lemma proves actual full spanning.

This establishes dual paired corner conditional ONLY on the audited dual paired axial normal-marker theorem, not on new genericity assumptions.

## 2. Low-gap upper for every sufficiently large even a, given an actual mixed base

Let target gap 0<=delta<=w-2, d=w-1-delta>0, C=delta+w-1, h=M d/4, m=ceil(h)-1. At a even the exact ratio is M a/2-h+hC/(2a+C), so for sufficiently large a (last fraction <1/4), true critical upper is M a/2-m (lower M a/2-ceil(h)). Note m>=1 here.

Choose a base gap delta0=w-1 and r=M n/2-1, beta=0, alpha0:
- if d even, alpha0=M d/2-m+1;
- if d odd, alpha0=(M d+1)/2-m.
These are integers, and for actual even width n the base excess is
 e(n)=(alpha0-2)n-2(w-1).
Assume ONE genuine mixed full seed at some even n0 with n0/2>=M-1 and e(n0)>=2, alpha0>2. At base gap, dual corner quotient L=M(w-1)+2-2alpha0 satisfies 0<=L<=M(w-1) (because alpha0>=1 and d<=w-1, with these large M; explicitly check numerical scope). Then dual paired corner extends fullness to every even n>=n0, as e(n) increases. A direct general seed supply from true three-factor floors is given in section3; it is a conditional separate input and not assumed for arbitrary W/d without those hypotheses.

For parent even a split A into m even coordinate blocks n_i=2p_i differing by at most two, each r_i=M n_i/2-1; total true upper. Other points give exactly alpha_i=M(a-n_i)/2-(m-1) actual A-fibers in block i. Start at mixed base b=n_i+w-1.
- If d even, enlarge B by a-n_i-d (even, nonnegative for large a), use paired dual axial, adding M fibers per two coordinates.
- If d odd, perform a SINGLE B+1 adding q+1 A-fibers first, then paired B+2 for remaining a-n_i-d-1 coordinates. The single step preserves full: the new B slice receives r=M n_i/2-1 actual W,A marks and U tensor A for q+1 pure W marks; generic projection of those old marks onto W/U tensor A of dim q n_i is onto (r-q n_i=n_i/2-1>=0, actual spanning). This slice full and old interior full, so zero-order direct filling. Excess increases by n_i/2-1 (since new columns r+(q+1)n_i=M n_i+n_i/2-1). This is why the single step can be first.

In both cases final B dimension a+delta and alpha exactly alpha_i (straight substitution, in odd case M(a-n_i-d-1)/2+(q+1)+alpha0 equals alpha_i). The final excess is
 (M d/2-m)n_i-a-C=(2h-m)n_i-a-C.
Write a/2=m p+s, 0<=s<m. At smallest n_i=2p this is 4(h-m)p-2s-C, with positive coefficient because h-m in {1/4,1/2,3/4,1}. Thus for all sufficiently large even a every child final excess nonnegative; all dual pair steps requiring a further step start with excess>=2 (single first if odd d). Each mixed child is full. These are nonempty opens on actual parent point labels, outside fibers' W,B labels free in each child's projection, and all meet. The direct A-block full tangent span therefore fills at the true upper. This proves even-width low-gap upper in the stated actual-base-supply scope. It does not prove odd-product true lower here.

## 3. Explicit general base supply from a true three-factor floor (conditional on its proved scope)

Let W=C^{d0} tensor H, H odd product with P words and w_H=sum its projective dimensions, w=d0-1+w_H. At base gap delta0=w-1=d0+w_H-2. Suppose the THREE-factor (d0,n,n+delta0) has true lower critical rank independent for all sufficiently large n (use a proved theorem only). Assume d0 w_H>=12 and alpha0>=w_H+3. Then the mixed full base r=M n/2-1,b=n+delta0,alpha0 A-fibers, beta0 exists for all sufficiently large EVEN n. In particular choose one n0 satisfying n0/2>=M-1 and e(n0)>=2.

Use all P coordinate slices of H, put v0=d0 n/2 actual full points in each except one distinguished word v*, where put v0-1. Total M n/2-1. Actual tangent columns in a coordinate slice are its own full three-factor tangents, A-fibers assigned to that slice, and one radial line from each full point in its adjacent Hamming words. Every vertex degree w_H. With v0 in all slices the baseline count exactly matches its ambient at parent perfect gap delta0 (saturating arithmetic only, not rank assumed). Reducing one full point at v* leaves a deficit D0=2n+delta0+d0-2 in that slice, and deficit one in each of its w_H adjacent slices; elsewhere count unchanged.

Assign three A-fibers to v*, one to each neighbor, and any remaining alpha0-(w_H+3) arbitrary labels/fibers after those have filled (extra columns irrelevant for fullness). The child true lower for sufficiently large n is at least
 v0+d0 w_H/4-1 >= v0+2,
because exact ratio =v0+d0 w_H/4 - positive O(1/n) and the leading constant is quarter-integer. Thus at the deficient slice its v0-1 full plus 3 actual A-fibers can be independent before adding radials (take v0+2 independent full child tangents, replace three by their actual A-fiber subspaces). At each neighbor v0 full plus one A-fiber similarly independent; ordinary v0 full independent. After these, available adjacent pure radials are sufficient to fill since 3n>=D0 for n sufficiently large and n>=1 fills deficit1. Each filling is a nonempty open in actual full, partial and neighboring point labels (outside radials free). All simultaneous by irreducibility. Hence the original mixed state is full. This proof requires no single-factor matrix perfect seed.

For example, if d0>=7 and the independently audited three-factor long-third signed theorem covers fixed delta0>=d0+24 (i.e. w_H>=26), and the explicit alpha0 inequality is satisfied, all conditions above hold; the true lower theorem must be verified/audited before use. Other exact three-factor scopes may also supply it. This remains a base-supply theorem with stated hypotheses, not a blanket odd-product result.

## 4. Remaining cases

Odd-product TRUE lower at low gaps, low upper without the stated base supply, and odd final widths require further arguments. In particular singleton child blocks at low-gap upper can be underfull by order a when allocated q points, and changing them to q+1 alters the even-block deficit count; no claim is made here. The underlying dual two-deficit paired axial theorem's audit is a required dependency.
