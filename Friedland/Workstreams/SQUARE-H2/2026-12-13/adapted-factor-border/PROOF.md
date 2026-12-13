# Adapted factor bases reduce local border elimination for all 107 anchors

## Scope
An exact change of coordinates in the existing head/core witness. The 58 literal anchors, 24 first-axis packet profiles, and 25 coordinate-core torus profiles are disjoint and together exhaust the previously listed 107 individual anchors. No change to the rank r, fixed marks, polynomial gluing or bounded-grid conclusion. No direct claim of Lean-verified H2 or official submission.

Pinned source audits:
- Friedland/Workstreams/SQUARE-H2/2026-12-13/literal-anchor-window-unification/audit.json at 2ee9d7f23450a1af3569925f5a32e37161ac6500, blob 8304df069d7810b6706c7955317465f1a0760e54
- Friedland/Workstreams/SQUARE-H2/2026-12-13/first-axis-core-packet-unification/audit.json at 1ea317ccd94692325a57efd60cc707b22ab1b34d, blob 977c5a011d0b616791e8111e83b9aef834512851
- Friedland/Workstreams/SQUARE-H2/2026-12-13/coordinate-core-torus-unification/audit.json at 94f7e38a8d4d7e1acdc6557cfcc3e45c34fedfb5, blob 0f4e05ca808cab0a26840831ba07f45af23315e8

## 1. Actual conormal equations in an adapted basis
Fix one head, with long spaces H_B + C_B and H_C + C_C, where dim H_B=dim H_C=2 and dim C_B=dim C_C=h. There are a pure points (x_p,y_p,z_p), p=1..a. The common core marks have first factors e_t (t<k) and long factors supported in C_B,C_C. As before, the common core is restricted to the kernel K=direct_sum K_i of those fixed marks; no core constraint is dropped.

Let X be the a-by-a matrix with row x_p. If X is invertible, an actual conormal F is equivalently represented on this head by a bilinear forms F'_p=F(x_p,-,-). In particular the pure first-arm equations become F'_p(y_t,z_t)=0 for every p,t. The two pure long arms at point p imply F'_p(y_p,-)=0 and F'_p(-,z_p)=0.

For each p choose a private coordinate lambda with (y_p)_lambda nonzero, and write mu for the other coordinate. Define
pi_y(w)=(w_mu-w_lambda*(y_p)_mu/(y_p)_lambda, w_core-w_lambda*(y_p)_core/(y_p)_lambda).
Similarly pi_z. These are the coordinates in the respective bases (y_p,e_mu,core coordinate units) and (z_p,e_nu,core units) after omitting the first coordinate. Each basis is invertible by its private pivot. They restrict to the identity on the core. By bilinearity and the two own-arm conditions, F'_p(u,v) is exactly a bilinear form on the projected vectors pi_y(u), pi_z(v). Conversely any such bilinear form reconstructs a unique F'_p satisfying both own-arm conditions. This is an exact kernel equivalence, not a rank estimate.

In these adapted coordinates the form has size (h+1)-by-(h+1); the (h-by-h) core is unchanged. There are therefore precisely beta=2h+1 private-border variables per transformed first slice, instead of 4(h+1). The pure first-arm equation at t=p vanishes; each of the other a-1 first-arm equations is the actual projected radial row. Its beta border entries depend only on that slice; its h² core entries are in the original shared K coordinates by F'_p(core)=sum_i X_pi F_i(core). We never independently rescale transformed core variables. The original fixed marks, their K_i and all later original first-factor window/torus scalings stay unchanged.

## 2. Exact residual construction
For each p pivot the beta border columns of the small (a-1)-by-(h+1)^2 projected radial matrix. If its rank on those columns is min(beta,a-1), its remaining free border count is max(0,2h+2-a). This rank is a finite condition, checked in all 3,626 slices; no universal generic-rank assertion is assumed. The local nonpivot rows give actual core equations. The remaining mixed head-arm rows (four per fixed mark) are exactly the projected vectors weighted by (X^-1)_{tp}, including the induced core coefficients from the projection of private directions. Subtract the pivot rows in each slice. This leaves only the coupled free border variables and original core K. The size of the coupled border is
D=a*max(0,2h+2-a).
If the mixed rows have full column rank D on this border, pivot them as well. This is the other finite condition; it holds for every one of the 298 bases. After the two stages, the remaining rows are equations on K with count
a*(a-1-beta)+4k=a*(a-2h-2)+4k=d.
They are exactly the projected constraints obtained by existentially eliminating all the local border variables: for a core in their kernel, the mixed pivot rows determine the remaining free border variables and each pure slice pivot determines its own border variables. Hence every original local solution corresponds to such a core, and if the core is zero, the local border vanishes uniquely. This equivalence also establishes border injectivity of the original 4a(h+1)-column local matrix. Nothing depends on a free choice of residual coefficients.

The actual computed d rows were checked to have rank d. The previous disjoint packet or window proof depends on the residual row space, not on a particular basis. The torus ordered groups also depend only on that row space. In the new replay the previous actual stacking conditions are checked anew on the new residual rows, not inferred from an untested numerical change of basis.

## 3. Lifting and arithmetic replay
All computations are exact in F_1009 with the previously stored LCG seeds. Inverting X and the private pivot, choosing the original core basis and each elimination pivot only divide by units modulo 1009. The same rational operations over Z localized at 1009 therefore reduce to the exact modular ones. In particular the local rank and stacking certificates lift, and the independently verified common polynomial-open and universal cross arguments apply. The exact bounded-grid target remains unchanged.

Actual local Python/NumPy executions in the working container succeeded for the 58 window profiles (97 base templates, 1245 slice checks, 728 windows), the 24 packet profiles (176 base templates, 2096 slice checks, 115 packets), and the 25 torus profiles (25 base templates, 285 slice checks, 691 groups). Total 107 profiles, 298 bases, 3626 small slice checks, 1534 old stacking checks. All 24 former disjoint packet profiles also succeeded with the overlapping-window proof using only 109 base templates total (prefixes of the same existing pools). The replay tested successive prefix sizes; reported sizes are successful, not a global optimality theorem. New total base budget across these 107 profiles is 97+109+25=231. These numbers are exact arithmetic results from the local executions; the consolidated repo script replays the same algorithm and data, but this consolidated copy was not separately executed at publication.

Maximum local border pivot width: 920 -> 19. Maximum coupled border width 39. Maximum small projected radial row width including core 100. 66 of 107 formats have D=0, so no coupled border pivot is needed. These reductions apply to the border stage only, not the size of all core residual matrices or official RAM/time. The original old code remains as backup.

## 4. Formalization
The key basis projection identity is in submission-kernel/AdaptedFactorKernel.lean (uncompiled at publication). The remaining bridge must transport the actual finite conormal equations, certify X inverses, projection pivots, small elimination operations, and the final residual/window equations using the already verified generic polynomial-specialization and cross lemmas. No numeric result here is an added axiom. Kernel checking of the exact original H2 and official acceptance are still pending.
