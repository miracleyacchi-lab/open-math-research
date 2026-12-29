# All relation widths for two-type mixed cores with t≤h/2, and exact physical no-width gate

Characteristic-zero corollary of full binary-bipartite mixed core proofs (even private-star and odd affine-star), true generic active-subcore extension, and actual two-type partial cross theorem. Independent audit requested for the chain. No full AOP, no adjacent h−1 unless checked separately.

## 1. Actual mixed placements and fixed-rank goal

m≥3 base factors (each dim≥2), chart counts s_i=a_i−1, S=sum, N=prod a_i, h≥2 with 1≤t≤floor(h/2), t the least nonnegative residue of S−2 modulo h, S≥h+t+2. The h-layer r=N−S−h. Assume the base chart allows a core of S0=h+t+2 genuine variables: three actual distinct binary axes A,B,C, h−1 actual full-tail variables each using one of at most TWO effective binary pair projection types, and t actual extra linear pair variables all permissible with common scalar A (different physical axis from A). The remaining chart variables are arbitrary. Keep this EXACT same placement for all widths.

Core q0=2h+2+t labels and h-dimensional conormal of each. For width e (1≤e≤h), want both optimal column and row weighted ranks with k_e=ceil(e q0/h) or floor(e q0/h), respectively. Set
 j=ceil/floor(e(t+2)/h), K=j−2,
 so k_e=2(e+1)+K. For K≥0, choose e−1 active full-tail variables and K active pair variables to form actual smaller core h'=e,t'=K, exactly 2(e+1)+K marked labels. (If e=1 K<0 in current general range, prior ordinary/small-j proof.) All active full tails retain at most two effective types and all active extra pairs retain same actual scalar A. When K=0 take known mixed t0 full. When 1≤K≤floor(e/2) take exact new smaller FULL bipartite result (even or odd as e; attached physical variables satisfy all hypotheses). No need they already have generic maximal rank at common-coordinate projected cross witness; true nonzero open intersection from AOP-Mixed-Generic-Active-Subcore-Extension.md.

Remaining cross has e active source labels, h−e inactive full-tail target chunks, T=t−K inactive pair variables, R=K+2 rows per inactive chunk. At most two effective target types inherited from same fixed chart. Exact AOP-Mixed-Cross-Two-Types-And-H6g-Family.md §1 gives actual min(eT,(h−e)R) via shared physical binary projection, coupled source first coordinates, and true actual α and relation rows. This is precisely needed row/column count. Pair scalar A common as required. Use prior general small-j results for K<0, and trivial absence of inactive cross at e=h where new full square already proved. One-sided heterogeneous correction immaterial here because all pairs same scalar; if invoking general one-sided boundary, use mandatory component-specific correction.

## 2. Exact arithmetic for all widths and sole exceptional split

For row K=floor(e(t+2)/h)−2, use t≤h/2,e≤h:
 e(t+2)/h≤ e/2+2e/h≤e/2+2,
 hence K≤floor(e/2).

For column K=ceil(e(t+2)/h)−2:
- If h odd, t≤(h−1)/2, so e(t+2)/h≤e/2+3e/(2h)≤e/2+1.5. Both e even and odd give ceil≤floor(e/2)+2 (for e odd the half-integer +1.5 equals next integer +2).
- If h even and t<h/2, then integer t≤h/2−1, so expression ≤e/2+e/h≤e/2+1, again ceil≤floor(e/2)+2.
- If h even,t=h/2 and e even, expression ≤e/2+2 integer upper bound, good.
- If h even,t=h/2,e odd, expression equals floor(e/2)+1/2+2e/h. Thus K≤floor(e/2) iff e≤3h/4, with equality e=3h/4 included. Only exception e odd strictly >3h/4, necessarily e<h, h≥6 (h=2,4 no such odd e). Then 2(e−1)/h>1 because e−1>3h/4−1≥h/2 at h≥4, strict. Also 2(e−1)/h<2. Therefore
 ceil((e−1)q0/h)=2(e−1)+(e−1)/2+2.
 Since q0/h=5/2+2/h and h≥6, ceil(q0/h)=3. And exceptional ceil(e q0/h)=2e+(e−1)/2+3 (since 2<1/2+2e/h<5/2).
 Hence exact identity
 ceil(e q0/h)=ceil((e−1)q0/h)+ceil(q0/h).
 The two summand widths e−1 (even) and1 both in already-proved column cases. Use disjoint label groups of those exact counts and independent relation slots. Their generic rank-open conditions on the exact same marked core (permuting labels) intersect; block diagonal independent slot groups produce full expected e-slot column rank without assuming active width K outside smaller full theorem. Counts sum≤q0 since e<h.

Therefore all optimal partial widths achieved on the same real variable placement, all full h and both signs. Extend by actual arbitrary h-tail construction (each successive extra h variables use genuine binary monomials and scalar-pole extension, previous blocks held finite; scalar types of these added variables arbitrary). S−S0 divisible by h. Then previous disjoint relation-slot grouping gives weighted rank min(h r,ℓ(S+h)) for every actual relation width, with q/r exact as previously proven, including d≥r from simple grouped basis. The actual product-rule tangent quotient gives fixed r=R_h secant expected rank for every last dimension d. This is complete fixed-rank all-d under the physical placement hypothesis, not a statement that adjacent layers automatically satisfy it. At actual critical floor only, prove adjacent h−1 independently before all ranks.

## 3. Concrete exact Hall criterion for physical placement (no individual width needed in a wide residue region)

Choose three distinct actual base axes C,A,B, with C globally smallest s_i and A smaller of the other two chosen, so n_C=s_C−1≤n_A=s_A−1≤n_B=s_B−1. Remaining outside variables n_D, total U=S−3=n_A+n_B+n_C+n_D. We choose full tails OUTSIDE physical C: all variables in A or B or outside D can choose effective excluded A or B. This ensures only two full-tail projection types (included BC,AC). Pair variables OUTSIDE physical A use linear scalar A, exactly permitted. Union of these two pools all U tail variables; sizes U−n_C and U−n_A. Demands h−1 and t, disjoint.

Exact sufficient conditions (and for these chosen pools ordinary two-demand Hall necessary):
 U−n_C≥h−1,
 U−n_A≥t,
 U≥h−1+t.
The last follows S≥h+t+2. Second follows n_A≤U/2 and U≥h+t−1≥2t because t≤h/2 and h≥2, in particular U/2≥t. Thus only first is additional, equivalently n_C≤S−h−2. Standard Hall proof: allocate variables private to each demand first up to demand, then allocate remaining disjoint from common pool; inequalities precisely ensure enough. No variable used twice. Outside D variables can use either actual projection, as they are in distinct physical axes from all three binary vars. Any leftover variables for h-block extension.

In particular for arbitrary real shape with m≥3, globally smallest n_C obeys n_C≤(S−m)/m. If
 (m−1)t ≥ h+2−m,
 then at minimal S0=h+t+2 one has (m−1)S0≥m(h+1). This inequality only improves at larger S. Thus S−3−n_C ≥ S−3−(S−m)/m = (m−1)S/m−2 ≥h−1, as required. This is a uniform physical no-width sufficient gate for arbitrary base shape. It includes t≥(h−1)/2 (especially h even,t=h/2 and h odd,t=(h−1)/2), and for many factors notably smaller t. At minimal S0 the exact gate simply n_C≤t. If outside this threshold individual shape may still satisfy exact Hall gate; no failure inferred from missing sufficient inequality.

Every statement remains at actual fixed layer r=N−S−h and all d. For critical complete format one must additionally verify actual h−1 layer or use separate proven rank. This corollary doesn't infer all remaining residues, all h, or whole AOP.
