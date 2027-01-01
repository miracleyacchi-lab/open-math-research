# Exact nonemptiness classification of the CONSERVATIVE strict asymptotic star slope gate
Proposed mathematics for independent review. This is a capacity-region classification for the sufficient pair-tile / separated scalar-cokernel construction, NOT a classification of arithmetic room profiles or of Segre defectivity. The arithmetic rational root-seed conditions are an additional independent requirement; even inside this region their solvability for all m,δ is NOT proved.

## 1. General slope variables, permitting more reserve indices than E blocks
Let m≥4, 1≤δ≤m. In affine arithmetic families with parameter p→∞, let positive slopes x=a/p, y=b/p, z=r/p, w=ρ/p. The exact star identities force x+y=m(δ−z). Reserve choice requires 0<z<δ, w≥max(z,δ−z), w<min(x,y). The extra reserve ρ may exceed r (r designated E-block reserved cells only), as permitted in the general theorem. This lets the C0 source gap g0/p=δ−z be covered even if r smaller. Write η=xy/(δ+1) (h_b/p leading), Θ=zη (h/p²).
Set n_A=x−w, n_B=y−w. Strict asymptotic integer gates become:
- Both exact matching interval limits nonempty:
  max(0,η−n_B)<min(η/2,w), and max(0,η−n_A)<min(η/2,w).
- Pair auxiliary capacity: with C_A=min(Θ/2,w n_A/2), C_B=min(Θ/2,w n_B/2),
  Θ−C_A−C_B < n_A n_B/2.
- Conservative C0 exclusive filler: max(0,Θ−n_A n_B)<Θ/2.
All other dimension/neutral/simple gates follow asymptotically from positive slopes and these strict margins exactly as in earlier arithmetic theorem: reserve+own count perturb O(1), pair matching losses O(p), shared simple capacity leading >0 for m≥4, neutral leading mxy/(δ+1)>0, eligible retained cell budget dominates, type filling strict. Choose integer reserve cardinal ρ near w p, rounding up as needed max(r,g0,4). Strict intervals unaffected by O(1). This extends the previous note's w=z subfamily.

## 2. Minimal reserve is always optimal for strict feasibility
For fixed x,y,z, choose w=minimal=max(z,δ−z). Matching inequalities equivalent to η<min(y,2 n_B) and η<min(x,2 n_A): lower max0 vs positive upper gives exactly these. Thus decreasing w improves matching, despite upper reserve count being smaller (that bound is subsumed by total axis size). C0 product n_A n_B increases, also improves.
For auxiliary condition let total available leading capacity
  P(w)=min(Θ/2,w(x−w)/2)+min(Θ/2,w(y−w)/2)+(x−w)(y−w)/2.
This is continuous piecewise differentiable. Where neither exclusive term saturated it equals (xy−w²)/2 decreasing. Where only A saturated it equals Θ/2+x(y−w)/2 decreasing, symmetric for only B. Both saturated gives Θ+(x−w)(y−w)/2 decreasing for w<min(x,y). Thus P(w) nonincreasing, and strict desired Θ<P(w) preserved when w decreases. Consequently no loss in taking smallest permissible w, even though other proofs may use more reserved indices for different geometry.

## 3. Symmetrizing slopes is optimal for existence of these gates
Fix z,w; x+y fixed. Normalize u=x/w, v=y/w, both >1, let u≤v, P=u v, s_u=u+v. Put
    λ=η/w = c′ P with c′=w/(δ+1),
    μ=Θ/w² = c P with c=z/(δ+1).
Matching equivalent to λ<min(u,v,2(u−1),2(v−1)). For fixed sum, λ/u = c′ v decreases as smaller u rises toward s_u/2; λ/(u−1)=c′ v·u/(u−1) also decreases (both factors positive decreasing). Thus matching easier or equal at symmetry. C0 equivalent to μ<2(u−1)(v−1)=2(P−s_u+1), i.e. (2−c)P>2(s_u−1); c<1 as z<δ, so larger P helps.

Aux condition becomes
    max(μ−(u−1),0)+max(μ−(v−1),0) < (u−1)(v−1).
If neither active, μ≤u−1, symmetry preserves this because μ/(u−1)=c v·u/(u−1) decreases. If both active, condition equivalent to (1−2c)P>1; implies c<1/2, then symmetry P increases and preserves. In mixed case u−1<μ≤v−1, strict gate gives μ<(u−1)v=P−v; add μ≤v−1 to get 2μ<P−1, again (1−2c)P>1 preserved at symmetric P′. At symmetry if both active this suffices, if neither then automatic. Edge equalities between cases covered by weak inequality for zero term. Therefore whenever any asymmetric x,y works at fixed z,w, their average works with all strict inequalities. Symmetric existence sufficient by taking equal slopes. This is a statement about open capacity inequalities, not existence of integer affine family with symmetric dimensions. (For actual arithmetic interpolation unequal slopes may be required, as previous examples.)

## 4. One-variable complete analysis
Take x=y, u=x/w>1. Matching reduces λ<min(u,2(u−1)); aux reduces μ<(u²−1)/2 (since if μ≤u−1, automatic, and (u²−1)/2≥u−1 for u>1); C0 μ<2(u−1)².

### Case I: z≥δ/2, w=z
Then u=m(δ−z)/(2z), 1<u≤m/2, and
    λ=μ= c u² /(1+2u/m), c=δ/(δ+1).
Need λ<min(u,2(u−1)) and λ<min((u²−1)/2,2(u−1)²).
For u≥2 these thresholds simplify respectively to u and (u²−1)/2 (since 2(u−1)≥u, and 4(u−1)²−(u²−1)=(u−1)(3u−5)>0). The matching upper bound is u<U1=1/(c−2/m) if c>2/m, otherwise no finite bound. (m≥4,δ≥1 means c≥2/m, equality m4δ1.) The remaining aux inequality is c<F_m(u), where
    F_m(u)=(1−1/u²)(1+2u/m)/2
strictly increasing for u>1 (positive increasing factors). Thus for u≥2 existence iff at U=min(m/2,U1) the strict bound F_m(U)>c and the matching upper bound allows nearby u≥2. The latter is automatic when the following derived condition holds:
- If mc≤4, U=m/2; F_m(U)=1−4/m², condition m²>4(δ+1). For m≥4, if U=2 exactly the matching bound is strict (c<1), and any needed nearby interior perturbed u<2 keeps strict inequalities by continuity.
- If mc>4, U=U1 and 1+2U/m=cU. At this endpoint λ(U)=U. Strict aux condition is U<(U²−1)/2 ⇔ U>1+√2 ⇔ c−2/m<√2−1. This automatically U>2. Choose slightly smaller u to restore strict matching.
No u<2 adds excluded cases: F_m(u)≤F_m(2)=3/8+3/(2m). For δ≥2,m≥6 this is ≤5/8<2/3≤c; for m5 only δ2 may work and already u≥2 works; for m4 δ3 gives equality and larger δ impossible. For δ1, m≤11 already have u=2 feasible (m4 included); m≥12 F_m(2)≤1/2=c no u<2. These checks use ordinary inequalities, no numerical optimization.

Therefore Case I supports:
- δ=1: m=4,…,23 (for m≥9, c−2/m<√2−1 gives m< 2/(3/2−√2)=23.313…).
- δ=2: m=4,…,7.
- δ=3,4: m=5 only.
- δ≥5: none.
All these satisfy δ≤m.

### Case II: z≤δ/2, w=δ−z (extra reserve indices allowed)
Now u=m/2≥2 fixed, θ=z/w∈(0,1], w=δ/(1+θ). Write A=u² c, B=u, C=(u²−1)/2. Then λ=A/(1+θ), μ=θ A/(1+θ). Need λ<B, μ<C:
    θ > A/B−1,
    if A>C, θ < C/(A−C), otherwise auxiliary bound automatic.
So exact existence iff max(0,A/B−1) < min(1,C/(A−C)) (omit second upper bound if A≤C). Even if strict upper cannot equal1, nearby smaller θ possible when margin. Necessary A/2<B implies m<4+4/δ. Test finite remaining m:
- m4 supports δ1..4 (substitute u2; e.g. δ4 lower 3/5, upper 15/17>3/5).
- m5 supports δ1..3 (u5/2; δ4 lower equals1, fail; δ3 lower7/8 upper>1).
- m6,m7 support δ1 only.
- m≥8 none by matching inequality.
These exact rational comparisons cover all m≥4, 1≤δ≤m.

### Combined strict capacity region, allowing any reserve ratio
    m=4 or5: δ=1,2,3,4;
    m=6 or7: δ=1,2;
    m=8,…,23: δ=1;
    all other integer m≥4,1≤δ≤m: NO strict slope region for this conservative gate.
All nonempty cases have rational feasible slopes by strict inequalities and continuity; case boundaries z=δ/2 may perturb within strict interval. To turn a rational slope into actual arithmetic progression still require rational root triple and compatible integer seed as earlier. Even when no strict region, sharper packing, more f copies per slot, alternative mode geometry, finite exceptional ranks or different receiver widths could work. This is not a Segre defect assertion. It also does not say every m,δ listed admits any arithmetic seed in its region; earlier generator gave several verified cases and more exploration necessary.

## 5. Applicability relation to earlier examples
- Uniform m6,δ2 lies in Case I (old equal-min family slope at matching boundary h_b asymptotic min a; prior proof handles exact margin separately). The strict region includes other nearby arithmetic slopes, and generator conditions needed.
- New m5,δ3 rectangular example lies strict Case I, as do several additional seed families from arithmetic progression note.
- Case II allowing extra reserved rows may produce new m4,δ3/δ4 families if suitable rational root/seed found; the prior w=r proof did not cover them.
- Requested skew R−1 family cannot fit singleton identical-width star arithmetic at all by previously sent mR=dδ−L identity; this capacity classification does not replace its variable-width/multiple-donor physical geometry.
