# All relation widths at narrow reverse-core t=h+k for controlled small k (exact finite-gate arithmetic)

Characteristic-zero symbolic theorem, pending independent audit of this arithmetic and the preceding repair gates. Let integers h≥16(k+2)^3, k≥1, t=h+k. Assume the actual FULL h-slot reverse-core leading Loewner pole square at this t is invertible for some admissible data. (The previously proved Loewner–Gale full-square sufficient conditions imply this for every k≥3 under the displayed h bound, for k=1 by complete single cluster, and k=2 with even h by divisibility. k=2 odd has the known obstruction to that specific pole, not claimed here.) Then for EVERY relation width 2≤e<h both optimal partial counts are attainable in this same narrow projected reverse core. Width e=1 follows from the prior ordinary normal-position theorem, e=h from full square, and arbitrary later h-tail blocks preserve counts. This gives a complete all-d fixed-rank theorem for these residues and actual sufficient physical widths, not universal AOP. No finite numeric search is used in this proof.

## 1. Counts and top inheritance

Put q0=2(h+1)+t, r=h−e, active extra count K=ceil(e q0/h)−2(e+1) (column) or floor (row), κ=K−e. Equivalently κ=ceil(e(k+2)/h)−2 or floor−2. Let D=e t−hK=e k−hκ. Column count D≤2r, row count D≥2r. Cases K≤e are already proved in AOP-Narrow-Partial-Widths-One-Or-Zero-Free-Coordinates.md and the small-e note under the much weaker h≥2(k+2)^2. Thus assume κ≥1; column has κ≤k and row κ≤k−1.

The entire top κ=k column case inherits the full pole square directly. Use a full dual of dimension k (the exact full Loewner–Gale correspondence), with P_full (t×k) and Z (t×(k−1)); its square invertibility is the hypothesis. Generic P_full can satisfy every k-row minor nonzero simultaneously (intersect full determinant open with Vandermonde nonzero-minor open on unrestricted P, keeping a valid Z and scalars). Select K=t−r active labels; P=P_full restricted to these rows has rank k, B choose any basis of ker P^T of dimension K−k=e, all rows nonzero generically. A kernel vector of the rectangular partial Gale dual extends to the full dual source by putting u_m=0 at inactive labels. At active targets the equations coincide. At inactive targets the stronger partial equation in full C^k implies the original full quotient equation modulo p_j. Thus extended vector zero by full square; original partial pole injective by exact rectangular correspondence. Genuine partial column proof follows, no regular H needed. This also covers k=1 whenever κ≥1. For remaining κ assume 1≤κ≤k−1, hence k≥2. In particular column e≤(κ+2)h/(k+2)≤(k+1)h/(k+2), so t−K≥ h/(k+2) in non-top column cases.

Write q=k−1 for colors.

## 2. κ=1 exact arithmetic (single source bin per color)

K=e+1. Let N_g denote inactive target count in color g, A_g active count, n_g=N_g+A_g. Choose all A_g≥1 summing K (possible K≫q under current h bound; if desired simply choose balanced). Then cap_g=N_g, δ_g=K−N_g. The one-bin condition automatic because κ=1 and total weight K+A_g=n_g+δ_g. The inactive counts must sum t−K=r+q. When N_g≥2 all n_g≥3. If N_g=1 choose A_g≥2 instead; possible under K≥2q (true in this high-h range for κ=1). All group Gale construction constraints then valid.

Column κ=1: 2<e(k+2)/h≤3. For k≥2, e k/h>2k/(k+2)≥1 (strict from e), so D>0. Need N_g between ceil(K/3) and K, which gives δ≥0 and δ≤2cap. Lower sum fits: using ceil(K/3)≤(K+2)/3,

  q ceil(K/3) ≤ t−K

follows from (k+2)K+2q≤3t, equivalent to e(k+2)≤3h (exact after K=e+1,q=k−1). Upper sum fits because qK−(t−K)=D≥0. Thus choose such integer N counts summing t−K. They are ≥2 at high h, and every odd δ meets the exact shared-cap gate (if tight cap=s+1 then s≥1 as cap≥2, otherwise loose). Therefore column regular rank by Addenda I–II of the rectangular Gale H gate, using ceil(D/2)≤r regular coordinates; append independent rows as needed.

Row κ=1: 3≤e(k+2)/h<4, so D≥2r equivalent to qK≥3r+q. Choose N_g balanced floor/ceil((r+q)/q), hence N_g≤K, all ≥1. If every N_g≤floor((K+2)/3), direct allocation r_g=N_g−1 gives sum r, δ_g=K−N_g≥2(N_g−1), r_g≤cap. Otherwise the balanced maximum exceeds that floor; because mean N≤(K+2)/3, only adjacent values at its fractional boundary occur. Cases:
- K=3m: N=m or m+1. Let L count larger N. D≥2r implies L≤2q/3. Baseline capacities floorδ/2 equal m on small and m−1 on large, cap adequate. Sum baseline q m−L, requested r=q(m−1)+L, difference 2L−q. If positive ≤floor(L/2), use that many shared rows pairing odd large colors (δ=2m−1, cap=m+1=s+2, loose). If nonpositive use direct allocation.
- K=3m+1: upper (K+2)/3 integer; cannot have larger balanced value, already direct.
- K=3m+2: N=m+1 or m+2. Let L larger count. Mean bound gives L≤q/3. Both baseline capacities m, requested r=q m+L. Small colors have δ=2m+1 odd and tight cap=m+1, s=m≥1 since K≥5. There are q−L≥2L such colors, so use L shared rows among pairs of them by the proved tight repair. Larger even colors need only baseline. Thus always full row. This includes q=1 (integer mean then direct). No arithmetic residue omitted.

## 3. Middle κ≥2: common balanced color arithmetic

Now k≥3, 2≤κ≤k−1. Choose n_g balanced floor/ceil(t/q). All n_g≥3. For each color with A active labels, δ=K−κ n+A. In the H repair cases δ≥0 choose distinguished bin heavy count

 a_* = max(0,A−(κ−1) floor(n/2)).

Distribute remaining A−a_* heavy labels among κ−1 other bins (each ≤floor(n/2)), then enough weight1 labels to make each ordinary bin exactly n and distinguished bin n+δ. This is legal if a_*≤floor((n+δ)/2); total weights and heavy counts guarantee remaining light counts match exactly, and bins nonempty. If κ≥3 then a_*≤1 because A≤n and (κ−1)floor(n/2)≥n−1. Hence legal and cap=n−1. If κ=2, a_*≤ceil(n/2); legal whenever δ≥1 or A≤n−1 (the only possible parity issue δ=0,n odd,A=n), and cap≥min(n−1,n−A+floor(n/2)). These are the only bin facts used below.

### A. Column with D≤0: pole alone suffices

D=K k−κ t≤0, so κ n_g−K≥κ t/q−κ−K≥K/q−κ>0 (K≥e+κ>3h/(k+2), h large). Allow A_g from 0 to U_g=min(n_g−1,κ n_g−K). This ensures d_g≥K and injective-bin heavy gate because A_g≤n_g−1≤κ floor(n_g/2) for κ≥2. Need ΣU_g≥K. If all unclipped by n−1, sum κt−qK=K−D≥K. If all clipped, sum t−q≥K. In mixed case κ n−K−(n−1) differs by κ−1 across the two balanced n values, so U_g≥n_g−κ on every group, and sum≥t−qκ≥K. The last two inequalities use t−K≥ h/(k+2)≫qκ. Thus choose A sums K; the rectangular Gale coloring gives injective pole and true optimal column.

### B. Column with D>0: adjust balanced A, then shared H

Begin A_g balanced floor/ceil(K/q), pairing larger A with larger n if needed; all A≤n, and actually margins A,n−A large. Quantitatively K/q>3h/((k+2)q), and (t−K)/q≥h/((k+2)q). Since h≥16(k+2)^3, these are >16(k+2), ample for the following changes. At balanced counts |δ_g−D/q|<κ+1. If any δ negative, mean D/q<κ+1, all positive δ<2(κ+1); transfer active labels from positive-δ colors to negative ones until every δ≥0 (total D positive), never reducing a donor below zero. Each color change ≤2(κ+1), so |A−K/q|≤2κ+3 and A remains between 1 and n−1 by the margins. Therefore |δ−D/q|≤3κ+4.

Use the one-bin assignment above, legal since A≤n−1. For κ≥3 cap=n−1≥t/q−2. For κ=2 cap also has lower bound n−A+floor(n/2)≥(t−K)/q−(2κ+4)+t/(2q)−2. Both lower bounds exceed r/q+8(k+2): for first, (t−r)/q=(e+k)/q>3h/((k+2)q)≥48(k+2)^2/q; for second, (t−K−r)/q=(k−κ)/q≥0 and t/(2q)≥8(k+2)^3/q dominates 8(k+2)+2κ+6. (The minimum of the two is therefore still at least that bound.) Since D≤2r, δ≤2r/q+3κ+4. Hence every cap≥ceil(δ/2), and for odd δ even cap≥floor(δ/2)+2. Shared regular repair applies with ceil(D/2)≤r, giving full optimal column.

### C. Row: balanced A suffice

Choose A_g balanced floor/ceil K/q paired with n sizes so 0≤A≤n; |δ−D/q|<κ+1. Because κ≤k−1,

 D≥2r and D=e k−hκ≥h−k r,
 hence D≥2h/(k+2).

Thus D/q≥2h/((k+2)q)≫κ+1, all δ≥1. The one-bin assignment legal even if some A=n. Same cap bounds as B (now smaller rounding error, and e≥(κ+2)h/(k+2)>3h/(k+2)) give cap≥r/q+8(k+2).

Let slack s=D−2r≥0. If s≥q(κ+3), then floor(δ/2)≥D/(2q)−(κ+3)/2≥r/q, and caps also ≥r/q. Thus Σ min(cap,floorδ/2)≥r, choose direct integer allocation. If s<q(κ+3), then δ<2r/q+2κ+4 by balanced deviation. Caps exceed floor(δ/2)+2, so all needed odd shared repairs permitted. Since D≥2r, pair enough odd residuals if direct baseline sum insufficient, exactly as shared H theorem. Thus every middle row count proved, independently of actual e parity/residue.

## 4. Scope and synthesis

Every optimal K count is now covered: K≤e by prior narrow theorem, κ=1 by §2, 2≤κ≤k−1 by §3, κ=k column by full-pole inheritance. The rectangular pole and regular rank results are exact actual projected-core tangent minor proofs, with nonempty common open and finite deformation parameters; they are not numerical certificate assumptions. At t=h+k the projected chart is (A,B,C) dimensions (h+k+2,h+1,2) or actual pooled-variable realization as previously proved. Its S0=h+t+2 has residue k+2 modulo h. For any actual base with enough physical/pool chart variables containing this core and remaining chart variable count divisible by h, attach arbitrary h-tail blocks, preserving every optimal row/column count. Combine h full-square groups, partial e groups, ordinary e=1, and independent late last factors as in prior rank synthesis to get expected secant tangent dimension at fixed rank R_h for EVERY d. All proof parameters h,k,e explicit; adjacent critical/all-format closure still needs same proof at h−1 on that actual base (possibly different residue k), not assumed by this fixed-layer theorem. General residue k large relative h, absent width/pool, and k=2 odd full pole remain not claimed. This is an exact wide-in-h narrow-remainder theorem, replacing quadratic-in-h core width for a cube-root-in-h range of positive residuals. No Lean verification claimed.
