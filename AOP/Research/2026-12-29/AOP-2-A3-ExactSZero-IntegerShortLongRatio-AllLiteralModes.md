# Exact integer short/long ratio seam S=0: full actual literal Fourier rank

30 December 2026 JST. Independent exact special seam theorem for the actual unequal mixed a3 Gale framework. It does not assume S>0 or any limiting aspect approximation. It uses only constant left maps and physical residue evaluation, not the later tall pencil or target full-array degree lemma.

## 1. Scope

Use actual mixed definitions
    b,c<=r<=2b,2c; p0=r-b=ku+h, u=2b-r, k>=1,0<h<u;
    q0=r-c, v=2c-r; kq0<v<(k+1)q0; Δ=v-kq0;
    q0=NΔ+R, N>=1,0<R<Δ; s=Δ-R;
    z=u-h=h(N-1)+m, 1<=m<=h.
    ℓ0=2k+1,ℓ1=2k+3,P=k+1,L=P+2,
    D0=(L-1)N+1,D1=D0+L-1.
Assume the exact integer relation s=k0 R (k0>=1), and
    R>=ℓ1, z>=m(ℓ1+k0).
Then expected affine tangent rank min(3bc,r(b+c+1)) holds (both signed orientations). Requires the established actual W-kernel/last moment, pure extra-Q private pole, and conic Gale Schur theorems; no claim for integer ratios not satisfying these exact gates.

## 2. Equal long-start spacing and base derivative

Choose each long chain followed by exactly k0 short chains. Long starts e_j=e_0+j G0 (j=0,...,R−1), with
    G0=D1+k0D0, r=R G0, gcd(D0,G0)=1.
Each source/target X group is consecutive on physical r-th roots as before. The actual W kernel has one m-vector per short chain, W coker left size H=h−m per long chain. The actual pure-left theorem gives k0 arbitrary and independent left maps at generic extra poles preserving ALL baseline literal maps, by the displayed z budget. Right matrices on segment evaluations are full square R-by-R invertible weighted cycle resolvents (all R segment starts included, not sparse). For an extra pole ξ, each segment's coefficient polynomial (degree<k0) is evaluated at X=ξ^{-D0}; after dropping nonzero common factors the remaining right action is invertible on these R evaluations.

If H>=k0 m, choose k0 left maps into independent m-row blocks and distinct extra inverse powers. Every segment poly has k0 independent scalar evaluation constraints, all coefficients zero. W derivative injects entire residual and hence gives maximal-column stacked rank (both ordinary literal rows and any remaining W rows cannot hurt). Actual lift as usual. So assume H<k0m.

Let a=floor(H/m)<k0 and H1=H-a m (0<=H1<m). Choose a full m-block base evaluations, consuming a m R W rows and dividing each segment polynomial by common base factor F_base(X) of degree a. Now every segment has coefficient length d=k0−a>=1. If H1>0, take one further pole ξ_* and left map to the remaining H1 rows as the projection onto first H1 coordinates. Since the right segment map is invertible across all R sites, its kernel says precisely these H1 scalar coordinate polynomials vanish at X*=ξ_*^{-D0} in EVERY segment. Thus divide them by X−X*, dimensions d-1 in each such segment; all other left coords retain dimension d per segment. If H1=0 this step absent. All H R W rows have been filled exactly. Number of extra left channels <=a+1<=k0. Every base/final pole can be chosen with pairwise distinct relevant inverse powers and avoiding all physical inverse powers, nonempty opens.

## 3. Actual physical DFT literal constraints in the W derivative kernel

For each left component j and segment n (0<=n<R), write the remaining coefficient polynomial f_{j,n}(X), length d_j equal d−1 for j<=H1 and d otherwise (length zero means no variables). Its actual physical scalar evaluation at t_i=ω^i is
    F_j(t_i)=F_base(t_i^{-D0}) C_j(t_i^{-D0})
           Σ_{n=0}^{R-1} t_i^{-(e_0+D1+nG0)} f_{j,n}(t_i^{-D0}),
where C_j(X)=X−X* for the H1 divided components, 1 otherwise. All scalar factors multiplying the sum are nonzero.

Because r=R G0, the DFT over segment index n decomposes into R independent modes ζ_i=t_i^{-G0}; each residue i mod R corresponds one mode and exactly G0 physical labels. For fixed mode, each component j is an independent scalar polynomial of length d_j evaluated at nodes X=t_i^{-D0}. These G0 nodes in that residue class are DISTINCT: i progresses by R, ω^R primitive G0-th root, gcd(D0,G0)=1. Multiplying columns/rows by the above nonzero scalars does not change Vandermonde rank. Thus on any subset of at most d_j labels the component j scalar evaluations are independent.

Every physical source/target group is consecutive and has size<=ℓ1<=R. Hence in ONE residue class there is at most one label per group, even at wrap. Source literal coefficient forms ℓ'_s are generic on the actual global short-kernel coordinate chart, one form per contributing source group; target literal form at its single label in this mode can be set arbitrarily by actual pure increments from all sources since each c_{H,s}(i) nonzero and ℓ'_s span. These are independently arbitrary for distinct targets in that residue. As before no independent choices across modes claimed; finite generic opens will intersect.

For the scalar-polynomial direct sum within a fixed mode, choose a specialization of these label covectors assigning each used label to one coordinate j. With free capacities d_j, allocate labels successively up to these capacities: either all G0 labels if their count is smaller, or enough to fill every capacity. Within each coordinate the selected labels have distinct X and the scalar Vandermonde minor nonzero. Hence the full literal row family in this mode has exact generic rank
    min(G0,Σ_j d_j)=min(G0,m d−H1).
One-label-per-group justifies that this is a nonempty actual rank-open in the same source coordinate/target pure parameter space, even if a rank witness initially uses degenerate covectors (generic full coordinate rank open intersects). Intersect all R modes; their right coefficient variables independent via the actual DFT. Thus total literal rank on W derivative kernel equals
    min(r, R(m d−H1)),
and W derivative already onto H R rows. Adding gives exact stacked rank
    min(m s, H R+r),
as required.

## 4. Actual nested lift

The chosen independent left maps in §2 are realizable at generic true poles by actual pure increments preserving all baseline target literal maps, by k0-channel budget. In the rank-open witness one may first choose literal forms and desired W maps in the abstract coefficient product; generic achievable left freedom on the EXACT literal-map kernel gives the actual joint lift, as in earlier all-literal proofs. No target form freedom at all labels simultaneously needed: single residue nonempty opens on common pure-pair coefficients suffice. Scale the literal-preserving additions to dominate the ordinary Q derivative background. In row-full case the stacked rank implies baseline literal onto and derivative onto its W-only coker after literal restriction; in column-full case injectivity of derivative on literal-free kernel suffices. Earlier true source/target rank charts and successive actual Q and free-X Schur connect this to the conic Gale exact criterion. Thus the claimed literal tangent rank holds.

This theorem specifically concerns exact S=0. It does not close integer-slope limiting pairs with S bounded but nonzero; those require separate gates.
