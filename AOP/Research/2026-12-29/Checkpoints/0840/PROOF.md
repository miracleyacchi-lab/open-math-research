# Multi-column extension of physical donor-surplus transfer (tied coefficients, arbitrary integer split)

2027-01-01 JST. New extension of the small-surplus donor proof in the separate artifact SHA256 474b4c44defe3671c3400b9eb9e005f97307e67d0774661054dec652bbff5997 (consume after independent acceptance), itself using CP0813 true binary mixed rank and CP0806 exact common-core Schur. This adds larger donor excess via multiple distinguished physical columns, NOT by treating the shared owner coefficients as independent per column. No universal AOP claim; no required new tangent sweep. The single-column theorem is its g=1 special case.

## 1. Exact expanded lower gate

Use all notation and genuine common-core maps of the single-column theorem §§1-2: R marks, other dimensions B<=C, ell=B+C-2, H=BC-R, donor own d, receiver own t=d-1, kappa=d ell-2H>0, delta=ell-kappa>0, p=B-d,q=C-d. All pair local actual ranks positive signs as before; optional extra blocks must be locally injective. Retain
    t>=2, R<=BC, R-1<=(B-1)(C-1), kappa<ell.

Choose g>=1 actual distinguished Ccore columns (g<=q), and positive integer decomposition
    kappa=sum_{r=1}^g kappa_r,   kappa_r congruent d mod 2 for every r.
Let kappa_max=max kappa_r and choose a common integer k>=1 such that
    2k+kappa_max <= d.
For each column set d_r=2k+kappa_r, h_r=k+kappa_r, nu_r=(d+kappa_r)/2. Fix h_r Vandermonde labels and (d-d_r)/2 ordinary pair labels in column r, total nu_r. Require
    d even OR p+q-g even,
    ell >= g(2p+1),
    R-2d+1 >= sum_r nu_r,
    t>=2, d<=min(B,C-g).
The last condition follows from d<=B and g<=q; displayed for the vertical proof, whose two remaining factors may be transposed (CP0813 symmetric). Split parity d odd requires the number of nondistinguished core coordinates p+q-g even; no fake half-pair. Total special labels are external to both donor and receiver. These are actual label counts.

Assign each donor to exactly one receiver. For receiver assigned j>=1 donors let w=(j-1)*kappa; require for every r
    2k>=kappa_r+w,     2p+1>=2 kappa_r+w.
Suffices to check maximal part. With maximal k=(d-kappa_max)/2 these read d>=2kappa_max+w, 2p+1>=2kappa_max+w. Unassigned receivers merely locally injective. Then all donor kernels are injected by actual physical one-sided transfer, hence global true independent rank R(a+ell). This is a lower theorem; upper/whole all-ranks require separate actual upper or perfectness.

## 2. Common donor core specialization and exact relation family in many columns

Use donor own d diagonal core labels e_i⊗e_i as before. Choose g different Ccore vectors v_r. In distinguished column r, choose an active subset I_r of d_r distinct head indices (arbitrary; e.g. first d_r) and match all excluded d-d_r head indices disjointly. Each excluded pair i,j gets one fixed actual external mark y=e_i+e_j,z=v_r. Because w_i,w_j independent, these remove their two strip variables. In addition h_r fixed actual external products
    y=sum_{i in I_r} tau_i^j e_i, z=v_r, j=0,...,h_r-1.
All τ_i distinct (same global nodes for every active subset, even when subsets overlap). These labels across different columns disjoint physical marks. Their actual count nu_r exact. Only these fixed labels plus the donor's own d labels are frozen; all other exterior core factors freely completable, in particular all receiver own t factors. 

Using actual CP0813 conormal, kill all core×core variables and all strips outside the g distinguished C coordinates by matching, including the same parity leftover procedure. Its count (Cdim_D-g d)/2 where Cdim_D=2BC-d(B+C). Together with sum nu_r=(g d+kappa)/2 fixed labels, exactly R-d external labels, by kappa=d ell-2H. The extra pair marks in each distinguished column kill excluded variables independent of active block. Core×core marks at these columns use Bcore only and do not touch active/excluded head strips. Thus as before a genuine explicit donor matching completion.

Set P(T)=(T-xi)^k, xi integer greater than all positive tau_i, and SAME physical donor slopes lambda_i=1/P(tau_i) for every column, including excluded owners (distinct). Active h_r external arms in column r have dependence polynomials A_r,Z_r of degrees<=h_r-1 with A_r(tau_i)=P(tau_i)Z_r(tau_i) at all d_r nodes. Degree of A_r-P Z_r <=k+h_r-1=d_r-1, hence identity. Exactly
    A_r=P T_r, Z_r=T_r, deg T_r<=kappa_r-1.
They provide kappa_r genuine dependencies. Thus every active strip filled, donor local ambient full with exact total surplus kappa. More importantly the literal raw relation modes, valid for ALL free core completions, have components
    z_i = sum_{r : i in I_r} P(tau_i) T_r(tau_i) (e_i⊗v_r)  modulo S.
For each column the equality to actual special external products' first-arm linear combination is the same componentwise polynomial evaluation as the single-column source. Hence their sum is genuine quotient kernel. No externally chosen map on K.

At donor matching completion all pure labels independent in S by same core-cell/fresh-strip argument; excluded matching products and active Vandermonde products within each distinguished head strip have disjoint support in head indices, themselves independent (h_r<d_r). Distinguished columns are distinct. Raw donor quotient kernel dim kappa; displayed polynomial modes span it as a direct independent sum across each owner's raw C-arm coordinate for different v_r. No nonzero tuple supported on one owner: any nonzero T_r has >=d_r-kappa_r+1=2k+1>=3 nonzero active evaluations. Thus raw U_i projections injective on donor owners, exact actual K_D these modes at donor-saturated/S-full completion. These nonempty opens in constrained donor free-label parameter space persist. The source owner coefficients are TIED across v_r, because the same physical x_i belongs to all its C-arm directions.

## 3. Receiver separate vertical completion and all-subset output dimensions

As in the single-column proof, keep the donor fixed inputs and ALL nu_r fixed special/excluded horizontal labels, but choose every other exterior free label INCLUDING receiver own t within C'=intersection ker(v_r^*), dimension C-g. Donor diagonal ext d independent B,C' vectors; CP0813 vertical mixed lower still nonempty with them fixed by GL(B)×GL(C') transitivity. Inside receiver, the span splits exactly into actual C' mixed tangent block and g separate actual distinguished columns: every own vertical mark adds one true C-arm vector x⊗y to each column, first-axis arms of each fixed horizontal core label remain in its own column. In column r, horizontal first-arm span is C_Q⊗S_r, where S_r in donor head span has dimension nu_r: direct sum of excluded-pair sum lines and active Vandermonde h_r span. Thus its quotient gives t actual own pure vectors x_i⊗bar y_i in C_Q⊗(B/S_r). They are independent for generic unrestricted free receiver factors because column room
    delta_r=2(B-nu_r)-t=2p+1-kappa_r >=0.
Each column rank open nonempty on the SAME free factors. Their simultaneous actual own vectors shared across columns; finite rank-open intersection, not arbitrary per-column y. Vertical room
    2[B(C-g)-(R-sum nu_r)]-t(ell-g)
      = delta-sum_r delta_r = ell-g(2p+1)>=0.
Hence vertical actual CP0813 independent. Its nonempty open intersects all column opens; receiver full-column rank actual, coker Q_R direct sum of vertical coker and g column cokers Q_r.

For column r and active subset J⊂I_r, images of e_i in B/S_r span min(|J|,k) because active Vandermonde quotient from d_r nodes by h_r rows is MDS (coordinate subset <=k independent), excluded-pair span supported disjointly. Thus actual output spaces V_{r,i}=im(C_Q⊗bar e_i -> Q_r), i∈I_r, have every-subset exact dimension
    dim sum_{i∈J} V_{r,i}=min(2 min(|J|,k),delta_r).
Proof as single-column: generic shared receiver own pure vectors project with maximal rank into quotient by C_Q⊗span selected cosets; finite opens for all subsets/columns simultaneously on common actual free y,x. Outside active subset i, source mode T_r absent (so no uncounted owner controls).

## 4. Arbitrary quotient avoidance with true shared owner coefficients

Fix ANY target subspace Z⊂Q_R dimension w (or smaller). Project Z to each Q_r via direct decomposition in vertical witness, obtaining Z_r with dimension<=w. For a specified r, apply independent-representative Rado criterion to projected V_{r,i} in Q_r/Z_r for distinct active owners i. For subset J size s, dimension >=max(0,min(2s,L_r)-w) where L_r=min(2k,delta_r)>=kappa_r+w by gates. Since d_r=2k+kappa_r>=2kappa_r+w, the criterion for kappa_r independent reps is automatic exactly as single-column: if s<=d_r-kappa_r, leftover owner count suffices; otherwise s>d_r-kappa_r>=kappa_r+w, rank sum minus w >=kappa_r. Thus some kappa_r DISTINCT owner displacement vectors u_i∈C_Q (all other zero for this one witness) make their actual target vectors independent mod Z_r. Evaluation of T_r at those indices invertible Vandermonde, giving injective T_r-mode map mod Z_r.

IMPORTANT: we do NOT set different coefficients for each column. For the fixed Z, each column's rank condition on the FULL COMMON physical coefficient space (u_i in C_Q for i=1..d) is a nonempty rank-open, by its own Rado witness (possibly different). The entries in each map actually linear in the same u_i:
    T_r -> sum_{i in I_r} P(tau_i) T_r(tau_i) pi_Qr(u_i⊗bar e_i).
Finite intersection in this irreducible affine coefficient space makes all column maps injective mod respective Z_r simultaneously with ONE u_i array. The combined polynomial source modes map into the direct sum of these g column images. If a combined image lies in Z, each projection lies in Z_r and corresponding actual column image, so each zero by the just-established injection mod Z_r. Hence all modes zero; actual joint map injective mod Z. This argument explicitly preserves shared physical first-factor tilt across every C-arm mode, rather than using false independent per-column controls.

At the vertical completion, obtain a finite physical control-family uniform in Z: for fixed Z, some kappa×kappa minor of combined map to Q_R/Z is a nonzero polynomial of total degree kappa in 2d independent scalar coordinates of ACTUAL u_i. Such polynomial nonzero on Cartesian grid {0,...,kappa}^(2d) by separate-variable root bound (induct on variables; degree in each<=kappa). Thus this fixed finite grid suffices for *all* Z, with no need to enumerate it in the proof or implementation. Not a numerical search for nonzero minors: the foregoing Rado and rank-open reasoning proves nonzero polynomial for every Z explicitly.

## 5. Two physical rank-open lifts and global lower

Use identical two-stage proper Gr bad-incidence argument as single-column §6:
- In constrained donor parameter space of §2 (fixed heads, slopes, distinguished/excluded horizontal labels; arbitrary free remaining core labels and receiver slopes), receiver vertical completion shows a nonempty actual target-coker uniform arbitrary-w quotient avoidance open for the finite grid, using the raw explicit polynomial source modes (always genuine relations whether or not donor already saturated). Bad incidence is that every finite grid map fails to have rank kappa mod Z; closed over projective Gr(w,delta), hence its projection closed. Local receiver coker charts regular. Intersect with donor matching completion's nonempty saturation/S-full open in same irreducible free core space; actual K_D equals precisely these polynomial modes and all owner U dims true.
- Thus on unrestricted full core-and-own-first-vector parameter space one common actual witness of donor/receiver expected ranks and finite control-family uniform quotient avoidance exists. Use regular maximal-rank kernel/coker charts and the same projective closed incidence to prove nonempty open of this uniform property. No specialized source mode formula frozen after perturbation. Intersect all assigned pair opens and all generic S/U/group rank opens from CP0806/CP0813 on the same irreducible shared parameter space. Fix resulting common core and all first vectors.
- For each receiver process its assigned j donors, previously embedded modes span Z of dimension ≤(j-1)kappa=w. Enlarge Z as needed, use actual finite control-family to inject next donor κ modes modulo Z. Different donors use disjoint actual owner coordinates and all moves one-sided, no other receiver moves. Thus combined actual Phi injective on all donor kernels; unchanged groups locally injective and CP0806 exact triangular formula gives full parameter rank. Lower true at literal floor, no upper unless independently proved as usual.

No claim this sufficient control capacity is necessary or that it handles arbitrarily many columns without geometric inequalities. It strictly extends the admitted excess bound of single-column in some actual mixed partitions (total kappa may exceed p or d/2 when individual parts small), not a claim all formats passing were previously unknown.

## 6. One fixed arithmetic gate illustration (no numerical sweep)

(10,10,11), split a=10 into u=5 pairs, B=10,C=11,R=37 true floor (N=1100,D=29). Let d=8,t=7,p=2,q=3,ell=19,H=73,kappa=6,delta=13. Two donors of d marks and three receivers t: sum 16+21=37. Assign each donor to a distinct receiver (j=1, w=0). Let g=3, kappa_r=2 for all, k=3, d_r=8,h_r=5,nu_r=5. Then g<=q, ell=19>=g(2p+1)=15, R-2d+1=22>=sum nu_r=15, 2k=6>=2,2p+1=5>=4. All actual gates pass, true lower follows, whereas the prior single-column excess kappa=6>p=2 could not be serviced by that particular mechanism. Same-sign lower at split a or B=10 fails (per-pair maximum own 7 and 5*7=35<37). This is only a simple arithmetic illustration of extended physical mechanism, NOT a claim that no old primitive filter/PAPER-upper route or other source covers the shape. No additional tangent rank run needed for the theorem; the single-column proof's fixed example is separately replayed. The true upper for this strict shape can still consume prior inherited paper if desired (not a new independent upper here).

Sources: CP0806 immutable 445979f3690c191449ba24a6268b476daaa1f377 (exact Schur, physical Rado and sparse coefficient grid), CP0813 immutable 06d1b8964a768d493e4f1114fd8f184264c9cbad local binary actual mixed proof, small-surplus single-column proof SHA256 474b4c44defe3671c3400b9eb9e005f97307e67d0774661054dec652bbff5997 (consume only after independent audit). Standard Gr projectivity closed-projection as before. No H3 changes, no Lean claim, no official submission. Independent audit requested.
