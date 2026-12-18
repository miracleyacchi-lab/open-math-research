# Rectangular H3 row #4, b≥600, c≤2L−6: scalar seam and exact small-profile intervals

Scope solely 13≤a≤24, b≥600, c≥L+5, c+6≤2L and the strict H3 hypotheses.
This audit and source contain no independent proof of the actual derivative construction.

## Exact dispatch

Let t=c−L. Critical rounding gives abc≤R(L+c)<abc+(L+c).
As c+6≤2L, 3c<2(L+c), so 3R<2ab+3 and hence 3E>ab−3≥13b−3>9b.
The correct split is 4t≤3b (NINE_TWENTYFOUR) or 3b<4t (SEAM_9_24; it can also handle equality).
The upper core-fan c≥2L−5 branch is not in scope.
The balanced counts are M_i=m+u_i with R=am+h, 0≤h<a, and u_i the
mechanical bit of slope h/a. Then K_i=b−M_i, D=2m−b,
d_i=D+u_i+u_{i+1}, n_i=d_i+1,
ell_g=a−2+t−D−u_{g−1}−u_g, N_g=R−M_g−M_{g−1}.
In the projected seam, sigma_g≤(2L+t)/a+1, p_i=M_i−q_i−e_i,
q_i=floor((C_i−min C+lambda)/d_i), and e_i is the indicator of a positive remainder r_i.

## Projected seam completion: additional exact scalar handoff

Write Delta=3E/a−b. From the exact rounding owner bounds we have
D>.262b, m≥378, 3D≤b, 1.5<Delta<.105b. Early t≤.85b gives
D≤.461m and ell_g≤.85m+32, while always ell_g≥.75m.
The geometric GATES §3.1 condition d_i<K_{i+3} is exactly the nonadjacent
three-width inequality. In terms of the balanced width bits with mean alpha,
s=b−3 floor(E/a), it follows since 3alpha−s=Delta>1.5:
s≤−1 is automatic, s=0 forces an adjacent one, and s=1 forces at most
one zero among four consecutive bits. The ordinary consecutive three-width
inequality gives K_{i+2}>d_i. Both use the actual mechanical word, not a
statistically chosen one. Adjacent and singleton balance also give
K_g−d_j<Delta+2 for j=g−3.

The published oscillation bound, from the corrected SEVEN cyclic identity,
is osc(C)≤(1−1/a)(2b+t+a−4)+4. With lambda=0, t≤.85b and D>.262b
give q_i<11. With t>.85b, D>.287b and 0≤lambda<D, they give q_i<12.
These imply the weaker published q_i≤12 and p_i≥m−13 used in the source.
For the late case, the mean-minus-minimum bound similarly implies
sum_i (Q_i+1)<172<D, where Q_i is the maximum over lambda and D is integral.
Since d_i≥D, a specified residue modulo d_i excludes at most one lambda
in the D-element shift interval. Thus there is a single common shift
avoiding all remainders 1,...,Q_i+1 at all owners, not separate target shifts.

For a late mixed donor this implies r_i≥q_i+2. In particular the incoming
core is onto, since p_i−d_i+r_i≥K_{i+1}+1≥K_{i+3}. One further
GATES §3.1 inequality is implicit in the manuscript and must also be checked:
m−2D=3(b−m)−b=Delta+3h/a>1.5, hence m−2D≥2 integrally.
Consequently p_i−2d_i+r_i≥m−2D+u_i+1−2(u_i+u_{i+1})≥0.
The physical secondary intersection condition
M_i−K_{i+3}≥d_i−1 follows from |K_{i+3}−K_{i+1}|≤1.
Early, p_i≥m−13≥2d_i and p_i≥ell_g; the actual projected core can
be deficient by at most q_i+1. Use the NINE_TWENTYFOUR §4 replacement:
lift the full map on core PLUS exceptional columns, then span modulo
the projected core using the primary rows. Do not assume the early core onto.

For a target g, let i=g−2,j=g−3,P=p_i+e_i,q=q_j,
ell_*=ell_g−q−e_j, and delta=N_g−p_i−q−e_i−e_j−sigma_g.
The checked scalar route gives p_i≥K_g+5, 2P≤5ell_*,
delta≥(a−3)K_g, and
  K_g ell_*−P n_i
  = delta−r_i−q(K_g−d_j−1)−e_j(K_g−r_j−1)>0.
Indeed sigma_g≤.385m, N_g≥(a−2)m−2, so
delta≥(a−3)m−.385m−17; the other quantities satisfy r_i≤m,
K_g−d_j−1≤.175m, q≤12, and e_j(K_g−r_j−1)≤m.
The actual equality at the displayed residual is the exact cyclic budget.
In the GATES projected-slot rule, if P>ell_* then K_g>n_i is needed;
the mere consecutive-width gate only gives K_g≥n_i, but the positive
projected product gap rules out K_g=n_i under P>ell_*.

The geometric endpoint remains the original SIX_GATES §§3.1–3.3:
genuine Cauchy-induced incidence and exceptional directions, the projected
exact rank minor, completion by submodularity in the common irreducible
mark family, and reversal of the genuine perturbations. For early deficient
cores the specific §4 replacement above is essential. None of this geometry
is claimed to be re-formalized by the scalar source.

## Lower small-D branch: only bounded arithmetic profiles, with sharp endpoints

Use the ordinary four-owner branch for the rounding identity, and G49B if h=0.
In the remaining D≤7 case the frozen NINE proof has 1≤y=t−2D≤4.
Put e=ay−4h>0, s=2a−4+t, A=ats. Directly
  4 sigma=A−e(2b+s).
Criticality is exactly e(2b+s)≤A<(e+4)(2b+s). The admissible b are thus the
integers of parity D in
  max(600, floor((A−(e+4)s)/(2(e+4)))+1) ≤ b ≤ floor((A−es)/(2e)),
with t≥5. All other scalar row-#4 inequalities are automatic for these
parameters. This classifies the unbounded width range by profiles, not by
probing any tangent ranks. The analytic maximum is 11505: if e≥2 then
b≤6665; if e=1, the congruence ay≡1 mod 4 forces y=1,a≤21 or y=3,a≤23.
The larger case has t≤17, s≤59, and 2b≤(23·17−1)·59=23010.

The complete pinned JS selector verifies its original superset (576 profiles,
555 common shift; 21 Hall exceptions). The independent integer-interval replay
here restricts that pinned classification to this true row domain: 507 common
shift profiles representing 201297 formats, and 11 Hall profiles representing
1532 formats. The Hall branch stops at b=1222 and no nontrivial small-D branch
survives b=11506. These counts certify arithmetic profile selection only;
the lower middle/repeated actual proofs and Hall/rank lifts remain those
in the fixed NINE_TWENTYFOUR and SIX_GATES manuscripts.

## Pinned sources

- Current dispatch: 97b3cbd47123406e5a0971c05bcceb7408efcaca,
  2026-12-17/PaperProofFromH3/Main/PROOF.ja.md #4.
- 1660eff1a996e3ec08a68beabc19a621409667b0,
  2026-12-16/first-gap-and-widthfree-third/NINE_TWENTYFOUR.md §§1–4.
- 86a6ee8426471beec4089b22aa4eda229bd8e4aa, same directory nine-twentyfour.js;
  SHA256 cbd49f909268f4923ac7dd4418d275eb3850bd6e55f7d9dcc4486f610d7ea0c2.
  Byte-identical replay SHA256 accf03914a342b61679a9be40ed658598ce32231482ab5f603389dc0f5a10d82.
- 5c58829710602c07debca018ee104c7769434c83,
  2026-12-16/nine-ten-and-core-fans/SEAM_9_24.md.
- 770ee67351d44ac9d36489d8f7579c205863e9e1,
  2026-12-16/six-row-closure/SIX_GATES.md §§1–3.
- b505b83240697dd4a9fd9153709471ad18f56122,
  2026-12-16/seven-eight-closure/SEVEN_EIGHT.md §1.
- 8b14b5d0642130d18c86c60b248c8e7b69089b52,
  2026-12-16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md.
