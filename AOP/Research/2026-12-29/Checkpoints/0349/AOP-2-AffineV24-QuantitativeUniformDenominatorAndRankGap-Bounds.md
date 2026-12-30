# Quantitative uniform denominator/rank-gap cover for V24 affine propagation

30 December 2026 JST. Prior-V24-dependent quantitative improvement. Uses actual strict-loss triangular growth to choose near-critical INDEPENDENT exceptional old base from a certified ceiling. Gives a uniform threshold over compact supported density intervals with an explicit denominator/gcd gate, not all widths. No H3 Lean restart.

## 1. Fixed compact interior and arithmetic

Fix a≥4,d=a−2, compact interval I strictly inside supported single-a actual projected packet density interval and (1,a−1), with positive margin η from endpoints. Use earlier pinned strict rectangular V24 true paper ceiling on sorted min a, not new audit. For arbitrary rational slope ρ>0 with σ=aρ/(1+ρ)∈I, reduce ρ=P/Q, θ=a−1−σ=B/A in lowest positive integers. A=(P+Q)/gcd(a,P+Q), so A and Q comparable uniformly on I. Let c=ρ(b+d) integer, R floor or ceil of R*=σ b, H=(a−1)b−R, signed u=H−θ b=R*−R. For nonperfect u≠0, |u|≥1/A. Constants below depend ONLY on a,I, not slope denominator.

For all n≥N0(a,I), any pure shape with width n and C near ρ(n+d) (o(n) error uniformly) has sorted min a and strict balanced box, except equality n=C at some choices. Strict source theorem can be used by shifting C ±1 when needed below. This follows from compact slope margins 1/(a−1)<ρ< a−1 and n,C→∞, so larger<(a−1)(smaller−1) uniformly.

Choose two consecutive compatible exact perfect seeds n0=A t0, n1=A(t0+Q), with c0=ρ(n0+d) integer etc. t congruence single mod Q because gcd(A,Q)=1. Ensure n0≥N0 and both strict sorted widths unequal (at most one equality width on ray, skip at most two candidate starts). Then n0≤N0+3A Q, n1≤N0+4A Q. V24 pure perfect full gives independent/full. Thus both seed widths O(A Q) uniformly; constants. Perfect targets b=A t in progression, Frobenius for t0,t0+Q divided by gcd gives t≥C Q² sufficient uniformly (t0≤C+3Q), hence b≥C A Q² for perfect actual assembly.

For nonperfect target choose exceptional n_e congruent b mod n0 in fixed interval [N1,N1+n0), N1 large only a,I. H_e=θ n_e+u integer (since A H−B b = A u integer and n_e≡b (mod A)), r_e=(a−1)n_e−H_e=σ n_e−u. Its density differs from σ by ≤1/n_e, inside supported interval and strict balanced margins for N1 large. Also r_e≥a,H_e≥d. Rest regular copies n0≥0 when b≥n_e. Thus n_e≤C A Q. True parent's exact local mixed room at exceptional block is
    Room_e=H_e(c+d)−n_e[R−c+(a−1)d]
          =u(c+d+n_e).
Regular rooms n_i u known. If choose exceptional pure seed old room with same desired sign and absolute value≤|Room_e|, then projected packet extension has same sign too. This is exact new-room identity, no asymptotic density guess.

## 2. Near-critical true lower old seed from strict-loss triangular growth

Use generic actual tangent rank R_j of a pure format, tangent dimension D, ambient N. If full ceiling r0=ceil(N/D) known, loss l_j=D−(R_j−R_{j−1}) is nonnegative and nondecreasing. Positive losses strictly increase by at least1 up through j=r0, as proved in `AOP-Primitive-Bounded-Multidegree-Filter.md`, §2 (same true unrestricted generic variety irreducibility/stationarity). At r0 sum l_j=Δ0=r0 D−N<D. Therefore if r≤r0−g and (g+1)(g+2)/2≥D then r tangent span is independent: otherwise first positive loss at j≤r gives at least g+1 strictly increasing positive losses by r0, sum≥(g+1)(g+2)/2>D−1≥Δ0. This lemma does not require primitive gcd or special source proof at r.

For exceptional lower r_e (n=n_e), choose continuous critical C*(r')=r'(n+d)/(a n−r'). Take integer g=ceil(C_g sqrt(n)) with C_g uniform large, r'=r_e+g still strict interior density for n≥N1 (increase N1 uniformly). Set old C0=ceil(C*(r')), increasing by 1 if equals n to meet V24 strict wide axes. Then expected rank R0*=a n C0/(n+C0+d)≥r_e+g and ≤r_e+g+2a, since derivative in C of that expression ≤a n/(n+d)<a. Old D0=n+C0+d≤C_D n uniformly (because density compact and g/n small). Choose C_g so (g+1)(g+2)/2≥C_D n; N1 enlarged to ensure g/n margin. V24 certified ceiling at (a,n,C0) is onto, strict-loss lemma yields true independent rank r_e. Its old room
    N0−r_e D0=(R0*−r_e)D0
satisfies 0≤oldRoom≤C_L n^{3/2}. Actual old radial products independent on common generic rank open as before. This is better than one-mark-per-C old room O(n²), and uses only prior known ceiling, no unknown floor theorem.

For exceptional upper r_e, set C0=floor(C*(r_e)), decrease by1 if equals n. Its pure ceiling ≤r_e, hence full by V24 (and append); strict balanced margin for N1 large. Expected r_e−2a≤R0*≤r_e, D0≤C_D n, so
    −C_U n≤oldRoom≤0.
Again actual old radial independent on common open. Both old C0=O(n_e), so if b≥C n_e then target c≥C0 (ρ bounded below).

## 3. Explicit sufficient bound (uniform on compact I)

Since c≥ρ_min b, lower |Room_e|≥u ρ_min b. Sufficient to dominate old seed slack:
- lower u>0: b ≥ C (A Q)^{3/2}/u;
- upper u<0: b ≥ C (A Q)/|u|.
This includes enough width to assemble regular copies and c≥seed widths by choosing uniform C larger. The exceptional actual projected packet uses accepted continuous radial density (r_e/n_e remains supported strict interior), and old/new room signs now correct. Thus prior affine assembly proves actual critical lower/upper respectively under these quantitative bounds. If both needed nonperfect combine with respective signed u. Perfect case already V24 full directly at sufficiently large strict widths (no assembly needed); semigroup bound only relevant if deriving from perfect seeds without using direct theorem there.

In particular since |u|≥1/A and A≤C Q, a uniform sufficient nonperfect LOWER threshold is b≥C Q^4. Upper already follows prior V24 in strict domain; independent assembly would need b≥C Q^3 worst. Thus for arbitrary shape b,c with density in compact I and
    G=gcd(c,b+d), Q=(b+d)/G,
the sufficient lower gate G≥C' b^{3/4} (for b large) follows. More sharp use actual fractional rank u=R*−floor R*: lower condition b u≥C Q³. If u bounded below by fixed positive margin, suffices G≥C'' b^{2/3}. These are uniform explicit nontrivial subregions; no claim all slopes or all large formats.

If local pure FLOOR known independently at the near-critical exceptional seed C0=ceil(C*(r_e)), then old lower slack O(n_e) instead of O(n_e^{3/2}); same derivation improves lower condition b≥C(AQ)/u and worst b≥C Q³. This extra improvement conditional on actual lower rank theorem at that seed; do not assume it from V24 ceiling. For large a where strict floors already independently verified, parent may use that directly.

The exact remaining uniform obstruction is rational denominators Q comparable to b (small gcd), especially tiny fractional rank slack u. These arithmetic bounds cannot cover such shapes, and true mixed opposite-sign transfer still needed. This is a quantitative fixed-ray proof improvement using actual known ceiling plus strict-loss triangular lemma, not arbitrary interval theorem or new V24 validation.