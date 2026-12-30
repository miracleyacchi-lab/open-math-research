# Actual simultaneous transverse strip repair preserving the full curve-only compatibility

This consumes the exact all-mark effective-motion kernel theorem of AOP-Certificate-NodalEffectiveAllMarkMotions-ExactKernelFactorization-TransverseDetector.md. It upgrades the separate LH/HL detector witnesses to a genuine joint physical rank gain, by using ineffective motions and keeping the already attained full curve-only compatibility unchanged. It does NOT yet repair HH owner transverse directions or a finite family of omitted HL detectors, and does not assert full AOP.

## 1. Scope and graph

Let W be a physical product core of dimension M and C=w−1≥1. Use the shared nodal pure curve and actual coordinate degree graph with a rows,b cols,r marks; p,p+1 row degrees, q,q+1 col degrees, p,q≥1,p+q=M−1. Let h,l high/low row counts and k,m high/low col counts, all positive. The graph is simple connected and has NO occupied LL cells. Thus all p owners incident to each low row lie in high cols (exactly l p LH owners); all q owners incident to each low col lie in high rows (exactly m q HL owners). Remaining owner count is

    e_HH=r−l p−m q.

Assume p,q≥C+1 (the exact ineffective transverse local detector gates), and

    d0=p C < m,   e0=q C < l.

Other curve-only nonzero generic opens from the preceding sources, including nodal product denominators, are used exactly. We make no assertion graph/no-LL gates hold for all literal (a,b,r).

A sufficient connected no-LL graph existence gate is:
* h≥q+1,k≥p+1, every count positive;
* l p≤k(q+1), m q≤h(p+1), so e_HH≥0; require e_HH>0;
* l p≥l+k−1, m q≥m+h−1.

Indeed construct the LH graph by assigning each low-row's p edges cyclically among k high cols, giving near-uniform degrees floor(lp/k),ceil(lp/k) at high cols, all ≤q+1 and positive by the connectivity count. Similarly construct HL with q per low col and near-uniform high-row degrees ≤p+1. Within either of these bipartite sectors the earlier two-switch between components using a cycle edge makes it connected, since its edge count is at least its vertex count−1, and all vertices positive; this preserves the specified degree multiset. The residual high-high row degrees are p+1 minus the HL degrees and high-col degrees q+1 minus LH degrees, both near-uniform nonnegative, with equal total e_HH. Their maxima are ≤opposite high vertex count by the first gate. Cyclic consecutive-stub realization of the residual row degree sequence yields exactly the near-uniform col degree multiset; relabel high cols in their LH graph to match these residual capacities. Add these HH edges. The two cross-sector connected graphs are disjoint vertex systems (low rows+high cols versus high rows+low cols), and any HH edge connects them. Thus the resulting graph is simple connected with the true degrees and no LL owner edge. This is only a sufficient graph gate, not an inferred universal existence.

## 2. Choose ineffective strip motions with exact joint detector ranks

Reserve a low-col set V0 of d0 indices and a low-row set U0 of e0 indices. All actual B motions we now add are INEFFECTIVE (zero effective Y scalar as defined in the previous source) and supported only on V0. All actual A motions we add are INEFFECTIVE and supported only on U0.

For a fixed LH owner in row u, the exact local transverse detector at target low col v in V0 is surjective onto C transverse values under the ineffective motion kernel, by the preceding source (q≥C+1). This is an actual nodal polynomial divisor-rank lemma; the no-LL condition supplies freedom of the extra root ω via the low-col product independently of the row's owner labels. For each specific u, its p LH owners sit in p distinct high cols. Their respective B motion variable groups are disjoint. For each such owner and each v∈V0, independently choose its C coefficient values; hence locally for that row the pC=d0 detector rows can be made an invertible d0×d0 matrix on its coefficients {c_uv:v∈V0}. This is a nonempty rank-open in that row's relevant actual ineffective variables and curve labels. The ineffective spaces can be parametrized explicitly by interpolation polynomial V in its nodal relation; all such coordinates over generic edge parameters form a product affine parameter family (solve its nontrivial one linear relation). Thus the opens for different low rows pull back to nonempty opens on the same irreducible common edge/motion parameter space. Their intersection is nonempty despite possible high-col variable sharing. This realizes the square full rank detector on the l×d0 strip for ALL LH owners simultaneously. It is zero outside that strip because those ineffective B motions have no other low-col components. No assumption that desired matrices themselves could be specified independently across different rows is needed, only their nonempty rank opens.

Symmetrically, using the A ineffective motions, for every low col v OUTSIDE V0 its q HL owners lie in distinct high rows. Their C transverse values on each target u∈U0 allow a nonempty invertible e0×e0 detector matrix on c_uv with u∈U0, using p≥C+1. Intersect their actual rank-opens simultaneously. This repairs the HL owners in the m−d0 low cols outside V0. We intentionally omit the q d0 HL owners in V0; their C transverse directions are not counted. The A ineffective motions are supported only on U0. A/B motion variable groups are separate physical parameters, and can share actual owner labels consistently in this construction.

Therefore the chosen LH and HL detector rows, at their leading order from ineffective motions, give a square full rank matrix on the union of the two DISJOINT coordinate strips

    S0 = {all low rows}×V0   ∪   U0×{low cols not in V0}.

The LH part has no coefficients outside the first strip. The retained HL part is supported in the second strip (its detector row is for a col outside V0). Even if the omitted detector rows in V0 impose further requirements, they are not used in this lower rank proof. The number of independent detector rows counted here is

    D0=l d0 + e0(m−d0) = C(l p+m q) − p q C².

All are genuine owner transverse W derivatives, over and above the curve-only derivative, not arbitrary linear functionals on c.

## 3. Combine with EXACT unchanged curve-only compatibility

Choose effective A/B velocities (for instance via one designated mark per high vertex) giving the full curve-only product-Cauchy compatibility T0. Also require its restriction to the complementary rectangular set

    {low rows not in U0}×{low cols not in V0}

of (l−e0)(m−d0)=lm−D0 coordinates to have maximum rank. This is another nonempty open of the same actual effective parameter and vertex-product family. To see it, use the proved all-rectangle product-Cauchy theorem on the selected lower rows/cols and all HH sources; choose prescribed high products and selected low products accordingly and fill the unused vertex products or solve the one total product equation as in the connected-graph witness. Under the main orientation h≤l,m≤k, deleting low rows/cols either stays in that theorem's orientation or enters the easy both-wide full-row case. The other orientations follow by selecting the physical transpose or easy both-tall/wide cases. All determinant opens are finite and live on the common irreducible actual parameter space, so this complementary-rank condition and the detector opens of §2 hold simultaneously.

Now add L times the chosen ineffective A and B motions to the primary effective ones, with L a positive real scale. The exact effective scalars, hence every entry of the curve-only HH compatibility, are UNCHANGED for all L by the preceding all-mark factorization; this includes when a physical mark receives both A and B motions and its true mixed derivative equation is present. This is the key distinction from the earlier failed strip combination where T0 itself changed.

The selected transverse LH/HL first-order equations depend linearly on the corresponding B/A motions. After dividing those rows by L, they converge as L→∞ to the genuine strip detector of §2. The exact curve-only compatibility remains T0. Hence the combined leading linear condition matrix on the lm baseline LL conormal coordinates has limit of rank

    D0 + min(hk, lm−D0),

by eliminating the invertible detector on S0 then using the expected rank of T0 on its rectangular complement. A nonzero limiting minor persists for some sufficiently large finite L. All actual mark velocities are then finite.

## 4. True physical finite deformation rank

At the coordinate baseline the curve-only annihilator is exactly the LL polynomial coefficients, dim lm. All true curve-only constraints admit their first-order lift for every coefficient tuple as in the earlier proof; allowing multiple physical motions simply sums their unique first-order interpolation formulas. The curve-only second-order compatibility T0 is a genuine necessary equation for a second-order lift, with first-order residual zero. The selected transverse LH/HL equations have zero constant coefficient on the baseline conormal (their owner cells are not LL); their first-order equations are exactly the physical detectors used above, with no omitted same-mark A/B term at first order.

Apply analytic pivot elimination to the full true constraint system. Curve-only second-order consistency functionals can be taken as fixed local Hermite nodal compatibility linear combinations of the corresponding HH residual equations (equivalently use the necessary-condition rank argument of the a priori curve-only proof). After solving the baseline pivots, the curve-only residual's order2 rank contains those compatibility rows; each added selected transverse residual's order1 row is the specified detector. Multiplying the latter by ε^(−1) and the former by ε^(−2) is a legitimate row scaling at finite nonzero ε; on the baseline conormal coordinates they have the finite combined leading limit of §3. Any further baseline kernel choices at first order do not change these coefficients: the curve-only first-order residual is zero on every baseline LL tuple, and the selected transverse owner constraints have zero constant coefficient on those tuples. Equivalently if a formal coefficient tuple lies in the kernel of all selected leading residuals, it must satisfy precisely the leading D and T conditions; their joint rank lower-bounds the actual rank of the leading rows. A nonzero minor persists at sufficiently small finite nonzero ε. Thus the asserted rank gain is genuine actual tangent rank at physically moved pure points, not a formal candidate.

Consequently the true full-W tangent codim is at most

    lm−[D0+min(hk,lm−D0)]
      = max(0,lm−hk−D0)
      = max(0, Δ+C e_HH+p q C²),

where Δ=Mab−r(a+b+C) and lm−hk=Mab−r(a+b)=rC+Δ. At true lower rank (Δ≥0), this means affine tangent rank is within C e_HH+p q C² of the true expected rank. The selected repaired transverse sectors are all LH owners and all HL owners outside V0. Remaining are precisely the C transverse directions of each HH owner plus the C directions at the q d0 HL owners in the omitted low-cols strip, and any further necessity to prove their joint rank; they are not counted as closed. If actual rank reaches the ambient cap earlier, that is only the stated bound with max(0,·).

No numerical or Lean claim; no global AOP classification inferred from the specific graph/density conditions. In particular the HH transverse detection polynomial (z−ω)(U−XE)(V−YD) from the effective factorization note still requires a genuine simultaneous rank proof on the remaining conormal.