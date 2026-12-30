# Explicit square and integer-terminal bounds, no finite rank seeds

This is arithmetic compilation of accepted source theorems, not new geometric claims. For fixed a≥7, combine with half-terminal finite-gate notes and compact-interior interval planner. All cofinal cutoffs are sufficient, not optimized.

## 1. Square and near-square short width

P=a−2. Threshold-free actual paired-plane short V3 theorem AOP-ThresholdFree-ShortThird-PairedPlane-Reservoir-Leakage-V3-20261230.md (independently accepted exact SHA4f3e9361…, root cp0286 e6461a0d232220efea3eb68813139a342f2be6db) covers c=b+P−τ, 0≤τ≤P, pure lower r0=floor[a(2b−τ)/4]. Exact real rank r*=a(2b−τ)/4 + aτ(2P−τ)/[4(2b+2P−τ)]. Fractional grid at most3/4. Thus every such short format achieves true floor whenever 2b+P>aP² (denominator≥2b+P, numerator≤aP²), including square τ=P. Sufficient integer bound B_short=max(a,1+floor((aP²−P)/2)). Diagonal c=b+P independent all widths separately. Strict upper prior PAPER source, not fresh Lean.

For even a, prior true square ceiling at all b from immutable all-even-square PAPER source pinned bc1d81d… blob5a81d4f1c6a49d73b5668778cf39a07e58fdc14a. Can instead consume independent donor upper and exact receiver plateau if avoiding this prior upper; current synthesis explicitly consumes it, so B_short suffices even square. Separate independently accepted even-square floor cp0144 stronger b+s−1>s(s−1)^2 for a=2s.

For odd a=2s+1≥7, exact odd square ceiling accepted cp0168 commit1d3fedf33c90244df22d709b888f8077fff8e423, sources AOP-2-General-Odd-Square-Even-Width-Special-Polynomial-Ceiling.md (even b both s parities), AOP-2-General-Odd-Square-Odd-Width-Polynomial-Floor-And-Special-Ceiling.md (odd b,a≥9), AOP-2-A7-Odd-Square-Odd-Width-Special-Cross-Corollary.md (odd b,a7 special exact raw GF1009 root replay). Receiver b0=c0 is s or s+1 with same parity as b: even b choose s if s even/s+1 if s odd; odd b choose s if s odd/s+1 if s even. Each donor width2, count N=(b−b0)/2. Exact pure-core completion needs N≥a b0², so uniform b≥s+1+2a(s+1)². a7 special b0=3,N≥63 suffices and m≥64, this uniform bound stronger. True ceiling plateau: r*=ab/2−(s²−1/4)+aP²/[4(2b+P)], correction∈(0,1/4) if B_short. Thus actual count ceil from source: even b=2m, ceil=a m−s²+1; odd b=2m+1, ceil=a m−s²+s+1. Source receiver counts match exactly. Odd square true lower supplied by same V3 τ=P (or separately cp0164/0168). Therefore explicit
   B_square(a)=B_short if even,
   B_square(a)=max(B_short,s+1+2a(s+1)²) if odd.
This yields all square ranks for b≥B_square, under stated prior upper even. No finite square inference below.

## 2. Fixed both-negative integer offsets: finite list and explicit seedless cutoff

Sorted a≤b<c≤(a−1)(b−1), literal floor r, σ→t integer interior 2≤t≤a−2, A=a−t. Define s=t b−r>0,s'=A c−r>0. Exact s(c/b)+s'=(rP+Δ)/b with Δ true floor slack, c/b≥1. Since r≤ab, Δ<D=b+c+P≤a b+P, obtain both s,s'≤C0=aP+a+1. Integer sequence r=t b−s=A c−s' and c=(t b+s'−s)/A. Exact Δ=M b/A+s[(s'−s)/A+P],
   M=t s + A s'−AtP.
For any possible actual fixed pair with M<0, Δ<0 once b>A·max(0,s[(s'−s)/A+P])/(-M); no true floor beyond this affine threshold. For M≥0, consume accepted root0498 (M>0), root0505 protected M0, root0509 extreme M0.

Precise integer grid:
Let C_base=A(t−1), B_base=t(A−1). If s≥C_base and s'≥B_base (both capacities), D_grid=1 (grid may be increased if other gate). Otherwise orient the factors to have deficient s'<B_base, s>C_base (M≥0 prevents both deficient; transpose if s<C_base). Let e=A(B_base−s')≥0, choose D_grid≥1+ceil(e/t). M=0 protected s'≥A−1 (or balanced) also requires A=2 ⇒ D_grid(t−2)≥a (t≥4). M=0 extreme s'<A−1 choose, in addition, h=A−1−s',J=A h and
  A(D_grid−1)≥J, t(D_grid−1)≥e+A.
These are exact §1 finite D gates from the source DAG:
- AOP-2-BothNegativeIntegerOffsets-ActualMultigridCornerExtension-FiniteSeedReduction.md;
- AOP-2-BothNegativeIntegerOffsets-StrictLeadingRoom-DefectDescent-SeedlessEventualFloor.md;
- AOP-2-ZeroLeadingIntegerOffsets-ProtectedColumn-OldCoreBilinearDefectDescent.md;
- AOP-2-ZeroLeadingExtremeIntegerOffsets-ActualDualOldTilt-MatchedCrossCollateral-AllT.md.
Readback confirms t,A≥2,a≥6, no unknown initial rank. Set p=A D_grid, q=t D_grid, r_increment=At D_grid. Compatible affine widths form arithmetic progression step A/gcd(t,A), t/gcd(t,A) (or empty if congruence fails). Partition into at most gcd(t,A)D_grid residue classes under steps (p,q). For each nonempty positive class choose least compatible starting pair (b0,c0) satisfying
   b0≥max(a,s(j t q+1)), c0≥max(a,s'(j A p+1)), r0=t b0−s>0,
where j=1 if M>0, j=3 if M=0. (Use chosen orientation; original sorted status not necessary for tangent descent; may transpose back.) Such pair computed by congruence and one ceil, no width scan. Source defect recurrence after each increment decreases positive integer defect by≥1, thereafter zero stays zero. Conservative E0=r0(a+b0+c0−2) bound on old generic defect, so every compatible pair with both coordinates reached by E0 increments independent. To convert to threshold in sorted original smaller b: if oriented as originally b, threshold b0+E0 p; if transposed, sorted smaller is original c, threshold c0+E0 q (one may take max of both conservatively). Max over residue classes and all finite t,s,s' provides explicit B_int_bothneg(a). Optional optimization if starting old compatible shape strict rectangular balanced and underabundant: pinned true ceiling at R=ceil(N/Dtan) gives old defect ≤R Dtan−N≤Dtan−1 by at most Dtan added rank per mark; then E0=Dtan0−1 can replace full r0 Dtan0. Label prior PAPER upper dependency; fallback conservative bound avoids it. No unknown rank seed.

For M>0 with both capacities and one equality, source conditional grid D=1 allowed. For M>0 with deficient orientation, positive room M accepted. For M=0 balanced root protected case, D≥1 and A=2 extra gate; if necessary choose D larger conservatively (does not break proof).

## 3. Positive/zero approaching integer neighborhoods (earlier exact dispatcher)

Choose sorted density σ=a c/(b+c). For each integer t interior, take rational ε_I=1/(128a) or smaller to ensure either oriented c/b ratio lies in [n/(2A), (n/A+n−1)/2] at continuous σ within ε_I (verify two endpoint rational values, decrease ε_I if necessary). This is possible since n=t or a−t, n,A≥2,a≥7 and n/A<n−1. At actual floor if oriented deviation h≥0, h/b≤ε_I (actual rank≤lim continuous a b c/(b+c)), hence h/b≤1/(64a) already. If both deviations negative use exact bounded line in §2, not assume limit. If h=0, actual E=Δ/b bounded by a+1 in sorted or orientation comparable; K=E+g finite, c≥A K eventual explicit. Require b,c≤r (at integer density n,A≥2 eventually), b≥n; exact prior integer-left coefficient theorem.

For 0<h and h≥H0 choose exact H0 from AOP-ThreeFactor-Min7To160-FiniteDispatch-Thresholds-And-RemainingAffineOffsets-20261230.md §10:
    E0=max(4g,(n+1)(d+1)) (for n2 max(8P,3(d+1))), H0=ceil((a−1)E0)
so E≥E0 since c/b≥1/(a−1). K/c≤1/(64a)+(a−1)C0/b (use oriented comparable denominator as needed), choose b sufficiently large explicit so K/c≤1/(32a), F/c≤1/16. Then x=Q/E≥32a−1 and y=z/h≥64a−1, rounded typed base gate k≥k_*+1 etc and exact stack (Q/E+2)K≤5(c+K+F)/4<2(c−2K)≤Af. Exact rounding rule as ledger §4, all other dimensions z, E positive and low gate automatic at these sizes via explicit integer checks. For 1≤h<H0 use ledger §7 explicit bounded-h planner threshold with H0,Emax,Kmax, T0max,NTmax,WTmax,PRE etc. Its finite max-flow feasibility follows explicit dense Hall inequalities with n,A fixed, no width scan. All capacity bounds linear in b once ratios bounded; invert them to get explicit threshold. This is already accepted source arithmetic, not a new proof.

This note gives concrete B_square, explicit finite list/recurrence B_int_bothneg, and accepted constructive positive integer thresholds. Terminal half and compact interior compile separately. No numeric overall B_a or count asserted here.
