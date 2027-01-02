# Private radial rows in actual mixed physical last blocks: high-deficit all residues and full ordinary ranks

Paper-level strengthening of actual block Rado source 13afd3a71d85ffc104c2537ab7170c5f8563ef24e592f82b2430a2f3e1bf1df1. New radial witness allows many owners per state projected quotient (n>h̃_l), uses actual private radial coordinate rows and a precise quotient-loss bound. Combining exact mixed integer packet allocation eliminates EVERY rank residue in a broad actual high-deficit region. In particular both adjacent ranks are covered throughout a full free interval of last widths for arbitrary prescribed minimum q≥3 and arbitrarily many factors. No Lean/no numerical rank, peer audit required. Does not assert min2 or other region outside gates.

## 1. Strengthened actual local block theorem

Use exact physical block setting and notation of source 13afd... §§1–3. Actual base Segre W ambient N, tangent width L+1. Adjoin actual outer width D≥2 and actual last factor C. J=L+D−1, full affine tangent F=C+J. Ordinary rank p; bookkeeping outer state totals t_l with Σ t_l=p, h_l=N−t_l≥0, R=sum h_l=DN−p. Partition actual last space into coordinate subspaces of widths w. In a fixed nonempty-owner block, n_l bookkeeping owners in each state, n=Σn_l>0, outside radial quotient in each state width h̃_l=h_l+n_l, so H̃=Σ h̃_l=R+n. Assume:
* h̃_l≤L, actual ordinary independence of base core at n owners;
* n≤w h̃_l for every state (outer-color capacity);
* wR≥(D−1)n+D(w−1) if w≥2 (private-row capacity);
* R≥J+D n/w.

Then the local actual rank is min(p w+n J,D N w), even when n>some h̃_l. If w=1 no private capacity condition needed, and n≤w h̃_l recovers previous direct radial assignment.

We use precisely the genuine physical outside quotient argument in 13afd...: local witness outside owners at their bookkeeping coordinate outer states, other actual last blocks generate pure radial spans S_{l,out} of dimension N−h̃_l. Since h̃_l≤L, general such quotient realized by true pure spanning basis (including zero-dimensional section via exact Koszul), no independent fake quotient. Inside actual core affine tangent frames are direct by ordinary lower n, so generic quotient maps π_l can prescribe arbitrary independent images of their q_i plus L nonradial frame basis directions, subject to extending surjective. Generic images do extend (dimension counts), and nonempty rank-open maps intersect the open of general kernels with pure spanning sections. Choose actual outside labels to span them. Genuine proof of pure quotient realization and simultaneous physical local opens remains in 13afd... §§2–3. Last-block tangent decomposition exact for ALL final outer vectors, not only that local witness.

## 2. Construct actual quotient radial color assignments with a PRIVATE row per owner

At a fixed local witness choose core pure-label images r_{i,l}=π_l(q_i) to be coordinate basis vectors in V_l dim h̃_l, allowing repeated colors. Each owner outer vector a_i generic with every entry nonzero, last vector c_i∈Z (dim w) generic, any subset of ≤w independent. Call each state/color pair a coordinate row in V=⊕V_l. We seek assignments with at most w owners per row and with at least one private row for EVERY owner (one row used only by that owner).

If w=1, all n labels fit in distinct colors of every state, done; there is no separate last variation after outer columns. If w≥2 and some h̃_l≥n, make every owner's color private in that state, assign all others with row load≤w using n≤w h̃_j. Otherwise all h̃_l<n. In state l reserve

   p_l≤floor((w h̃_l−n)/(w−1))

private colors for distinct specified owners. This bound is nonnegative since n≤w h̃_l, and at most h̃_l since h̃_l<n. After assigning these p_l owners to their unique colors, remaining n−p_l owners fit the other h̃_l−p_l colors of capacity w by this inequality. There exist integer p_l with sum n within these bounds because

   Σ_l floor((w h̃_l−n)/(w−1))
      ≥(w(R+n)−D n)/(w−1)−D ≥n,

the last exactly the private-row guard. Choose disjoint owner subsets of those sizes for their private colors, then remaining per-state allocations arbitrarily within cap. Thus all selected private rows globally distinct and each owner has one.

This is a true quotient-map witness: q_i frames independent across n owners, so prescribe these color images freely over states and extend generic quotient maps (we ultimately use an open, not necessarily the exact nongeneric coordinate maps). Nonradial core-frame image directions remain independent unrestricted entries of the same quotient maps. All actual outside labels from pure sections can be chosen for generic kernel as in §1.

## 3. Genuine radial span and its projection after deleting any last-factor subset

For owner i, outer variation columns consist in each state l of r_{i,l}⊗c_i supported on its assigned coordinate row. Since row loads≤w and c_i generic, all D n outer direction columns are independent. Write d_i=(a_{i,l}r_{i,l})_l∈V; its last variation adds d_i⊗Z modulo its own radial d_i⊗c_i already among outer columns. The private row of owner i is used by no other owner, and its coefficient a_{i,l} there nonzero. After quotient by outer span, its last variation maps injectively from Z/C c_i (dim w−1) to that private row's quotient; other owners' last columns vanish in its private row. Hence last directions across owners jointly independent modulo outer. The actual radial-related subspace B (outer+last contributions) has dimension n(D+w−1), with exactly that rank for any chosen nonradial frame basis (one radial not duplicated).

Fix any subset I of m owners with 1≤m<w. Let U=span(c_i:i∈I) dim m and project the radial subspace B by quotient last vectors mod U. Outer columns of I vanish, other owners' last coordinates now generic modulo U. In a row, if x is its number of outside-I labels, their projected outer span has dimension min(x,w−m). Summing rows, outer rank in this quotient equals D(n−m)−Loss, where

    Loss=Σ_rows max(0,x−(w−m)).

Last variation now adds w−m independent directions for an owner in I (its outer column vanishes, private row contains no surviving outer label), and w−m−1 for every owner outside I (its single private outer last vector survives). These are jointly independent modulo projected outer span by the SAME private-row argument, regardless of which owners were in I. Their upper bounds evident from projected last-space dimension, so exact additional rank n(w−m−1)+m.

Consequently

   dim(B∩(V⊗U))
     =n(D+w−1)−[D(n−m)−Loss+n(w−m−1)+m]
     =m(n+D−1)+Loss.

Every row occupancy x≤w, so max(0,x−(w−m))≤m x/w, and sum x=D(n−m), hence

   Loss≤m D(n−m)/w≤m D n/w.

This exact quotient-loss bound is the key new estimate; no assumption the repeated radial labels stay independent after arbitrary last projection.

## 4. Genuine nonradial Rado rank and local conclusion

For each owner i the L remaining core nonradial columns project to arbitrary vectors of E_i=image(V⊗C c_i) in (V⊗Z)/B, through the freely assignable actual direct core tangent images of the quotient maps, after fixing q projections and all outer a_i nonzero. Use the exact rank count on the radial color witness.

For a subset I size m<w, c_i span U dim m, so

   dim Σ E_i = (R+n)m − dim(B∩(V⊗U))
             = m(R−D+1)−Loss
             ≥ m(R−D+1−D n/w)
             ≥ m L,

by the guard R≥J+D n/w. For m≥w the c_i span Z, so their E_i span the whole remaining coker. Thus for every subset of L repeated actual column slots per owner, support m, the permitted span has dimension ≥min(number of slots, remaining coker dimension). Linear Rado independent-representative theorem then allows rank min(nL, remaining coker) (if upper, select that many slots; if lower, all). The actual prescribed quotient images from true independent inside tangent frames realize such choices independently; prove nonzero minor in joint actual quotient vectors, then intersect generic kernel pure-realization open. For w=1 the full span case applies to every nonempty subset and outer independent witness suffices.

Hence inside projected rank min(n(L+w+D−1),(R+n)w). Add outside radial rank (p−n)w, total local actual min(p w+n J,D N w). This is a nonempty open on the same global ACTUAL parameter product. For every physical last block with its guards, intersect all such opens; last-block decomposition is exact for all owner outer vectors, so local ranks add. Common block room signs yield global ordinary rank min(pF,DNC). We now give explicit block allocation meeting all guards with no rank residue restriction.

## 5. Global high-deficit theorem at ANY ordinary rank (both adjacent allowed)

Assume D≥2, actual core ordinary independence at M0=D floor(L/2) labels (hence all smaller). Choose any integer p with 0≤p≤DC whose R=DN−p satisfies

   J+D² ≤ R ≤ M0=D floor(L/2).

Then the full literal format has expected ordinary affine secant dimension at this p. This is the true arbitrary-rank mixed repair region; no divisibility by D/C, integer residue, or equal population requirement. The bounds may be empty for some D, notably D=2; no assertion in empty range.

Proof of exact allocation: let original coordinate occupancy counts a=floor(p/C) and a+1 over C last-coordinate positions, total p. As p≤DC, all occupancies in [0,D]. Their signed scalar block rooms R−J a_z. If all common sign, take each coordinate as its own block. Otherwise low room β=R−aJ>0, high surplus α=(a+1)J−R>0, α+β=J, gcd d0. Pack balanced packets with β/d0 high and α/d0 low coordinates, of width J/d0 and owner count

    n=a(J/d0)+β/d0=R/d0.

If overall room≥0, use full packets exhausting high groups as far as possible, then at most one remainder high group-count r'<β/d0 with ceil(r'α/β) low coordinates (available by residual total sign); leftover lows singleton. Opposite if overall room≤0. Each remainder contains no more high or low coordinates than one full packet, so its owner count ≤R/d0. Width≤J. Singletons n≤D≤R. Thus every constructed physical last block has common signed aggregate room wR−nJ, width w actual number of coordinate directions, and n≤R, n≤D w. All these are integral packets, perfect equality allowed. Empty-owner blocks, if any, handled separately (raw outside full independent at p≤DN).

Assign the n owner bookkeeping states in each block by cycling D state indices over all p owners in order, maintaining phase between blocks. Each block's n_l floor or ceil n/D, and global totals t_l floor or ceil p/D. Thus h_l=N−t_l floor or ceil R/D. We verify all local guards automatically:

* Actual core ordinary lower at n from n≤R≤M0. Each state t_l≤N since R≥0. Outside radial count t_l−n_l nonnegative by construction.
* h̃_l=h_l+n_l ≤ceil(R/D)+ceil(n/D)≤2 ceil(R/D)≤L, since R≤D floor(L/2). Thus true general outside pure sections allowed.
* h̃_l≥floor(R/D)≥D (because R≥J+D²), hence n≤D w≤w h̃_l (outer-color capacity).
* For w≥2, w R−(D−1)n≥w[R−D(D−1)]≥D(w−1), from n≤Dw and R≥D². Private row capacity holds.
* R≥J+D²≥J+D n/w, again n≤Dw, giving exact Rado lower bound.

All actual block conditions proved, so theorem §§1–4 and common actual opens yield true expected rank for ANY p in this numerical range. No unproved assertion of same-sign unit coordinate allocation; actual two or more-coordinate mixed colors within the packet proved above.

## 6. Full all-rank last-width interval with no residue restriction

Keep actual core lower at M0 as above, with M0>0, and assume interval nonempty. Suppose integer last width C satisfies

   ceil( N J / floor(L/2) − J ) ≤ C ≤ floor( D N J / (J+D²) − J ),

with N≥J. The true real critical ordinary rank is p*=D N C/(C+J), corresponding real R*=DN−p*=D N J/(C+J). The displayed bounds give J+D²≤R*≤M0. These endpoints integers, so R for BOTH true adjacent ordinary ranks also lies in [J+D²,M0]. Also lower bound C≥2N−J≥N, hence p≤D N≤D C. Therefore both adjacent ranks satisfy §5; deletion/append yields EVERY ordinary rank expected. This is the actual full interval theorem, not only ranks divisible by D or C, nor perfect subfamilies.

The upper bound is strictly below D N−J, the usual unbalanced outer-largest threshold (ratio J/(J+D²)<1), for N large. No invocation of unbalanced expected rank of full format. Outside numerical region or unavailable core small-count rank no conclusion.

## 7. Explicit unconditional broad interval for ANY minimum q≥3 and arbitrary factor number

Fix ANY integer q≥3 and K0≥32. Let core consist of K0 actual physical factors all width q, so N=q^{K0}, L=K0(q−1). Choose actual outer D=q, J=L+q−1, M0=q floor(L/2). Actual core ordinary lower at M0: use the true coordinate Hamming code, greedy choose centers removing radius-two balls of cardinal

    B2=1+L+Σ_{i<j}(q−1)^2 ≤(L+1)^2≤(K0 q)^2.

The greedy gives at least ceil(N/B2) centers of distance≥3, disjoint actual coordinate affine tangent supports. M0≤K0 q²/2 and M0 B2≤K0³ q^4/2≤N, since q^{K0−4}≥K0³ for q≥3,K0≥32, preserved with increasing K0. Thus actual ordinary independence at M0 without any previously unsettled core theorem. In particular N≥M0≥J and N≥M0 B2≥M0 L (the latter B2≥L; inequality N≥M0B2 was just shown).

The interval is genuinely nonempty with integer lengths: M0≥q(L−1)/2 > J+q² because (q−2)L/2≥16(q−2)(q−1)>q²+3q/2−1 for q≥3. Thus M0−(J+q²)≥1. The raw difference between the upper and lower last-width bounds before floor/ceil is

    q N J (M0−(J+q²)) / ((J+q²) M0)
        ≥ q N J/M0² ≥ q L J/M0 ≥2 J,

using N≥M0 L and M0≤q L/2. So there are many integer widths, not isolated congruences. For every integer C in the interval of §6, all ordinary affine secant ranks are expected in the actual format of K0 core q factors, one outer q, one last C: factor count K0+2, global minimum exactly q since C≥N≥q. This is arbitrary prescribed min≥3 and arbitrarily many actual factors, with full independent-variable C range including nonperfect ranks.

For fixed q and increasing K0, C lies roughly between 2N and qN (upper strictly below unbalanced threshold qN−J), and total cubic ratio Q/F³=qNC/F³≤q/N→0 as C≥N, so the established generic high-cubic-product criterion cannot directly cover this region. Existing other special-case overlaps are not counted as novelty. The result is a real broad high-deficit interval, not just perfect or multiple-state ranks. The min2/high or low other regions remain outside this sufficient guard.
