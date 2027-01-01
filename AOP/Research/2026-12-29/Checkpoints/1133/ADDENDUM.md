# Global mixed-shell label-order enhancement and explicit variable-gap perfect family

2027-01-01 JST. Immutable addendum to global actual mixed-shell proof a87e71f3e47553a7a0f559899b778440ad490348da67e4f74ee4bf6cfc733213 and global boundary platform 76d17177d18095a2076b34118a4f68a9a22b05a654b99f271d9cbf8601c69f37. No source overwrite. New exact label-routing condition avoids requiring one residue label per distinct high target, and gives a genuine infinite PERFECT variable-q family beyond the old listed pair/triple guard. Independent audit required of entire dependency chain; no global AOP or Lean.

## 1. Literal target-block order instead of all residue labels distinct

Keep real mixed-label setting of prior proof: L=A h actual high scalar labels (A per actual high target), L_c common, L_r residue, one actual mixed label. Set L_r=A u+rho, 0<=rho<A. Choose u full residue-only targets (all their A labels), optional one partial target T_p (rho residue labels and A−rho common labels), and v=h−u−1_{rho>0} remaining full-common targets (before selecting one actual mixed label). Select mixed target H* among these v full-common targets; its other A−1 labels stay common. No target is invented or reassigned to two distinct N-source coefficient copies. Actual moment list assignment independent of this literal label partition (unless x=1 restriction below).

Residue-shell order: A complete rounds of the u full residue target indices, insert one partial target label at the end of each of first rho rounds (if rho>0); then append the one mixed H* label for augmented rank test. Any two consecutive cyclic occurrences of same residue target in this order at least u indices apart (complete rounds length>=u; partial repeats separated by complete round; missing partial rounds only increase wrap distance; appending H* cannot decrease a gap). Thus all P-window actual target rows distinct if
    u >= ceil(P(L_r+1)/C)
for augmented residue Fourier block x>=2. Its first L_r row-full order also satisfies same stronger guard. Mechanical offsets due to L_r vs L_r+1 can differ; each rank-open independently witnessed, joint intersection as before, no demand identical mechanical offsets. If u=0 use original distinct-target labeling guard; this addendum sufficient for large u. For x=1 terminal singleton proof no Fourier target-window guard; require only all u full residue targets, optional partial, and H* belong to actual long donor's Q−1 distinct assigned targets, so
    Q−1 >= u+1_{rho>0}+1
suffices, instead of Q−1>=L_r+1. Each high target supplies n+1 genuine literal labels, as counted. Moment list assignment chosen to include these originals with no new labels.

Common-shell order: A rounds of v full-common target indices, insert partial target label at end of first A−rho rounds when present; omit H* in LAST round. In first A−1 rounds the positions of v full target indices independent of H* choice, even with fixed partial insertion. Last round doesn't include H*, may contain partial if no residual partial omitted (then no partial target existed). Fix mechanical row offsets for L_c and actual deficient times (depend only counts L_c,R). Forbid indices among first A−1 rounds appearing in any deficient-time row (at most s_c m). Choose H* among v indices not forbidden: requires v>s_c m. Final round omits H*, so absent all deficient rows regardless of other positions/partial labels. Any consecutive cyclic occurrences of a repeated common target separated by >=v−1 indices (one missing position in last round, or partial repeated across complete round); hence each required common P-window contains distinct actual targets if v−1>=m (count per common time <=m). This follows from v>s_c m since s_c>=1. Thus exact new sufficient mixed-target guard is v>s_c m and (for x>=2) u>=ceil(P(L_r+1)/C); x1 assigned-target condition above. Prior Toeplitz common map and residue injectivity rank-open proof applies literally on these actual labels, shared X and true b. These conditions are not inferred automatically from h alone.

For separate no-mixed shell case use same full-target/residual partial partition, no H* deletion, and target-window guards u>=ceil(P L_r/C) for x>=2, v>=ceil(P L_c/R) for common; x1 needs Q−1>=u+1_{rho>0}. Again original distinct-target guard alternative useful if u=0. Extra unused upper high labels may join common shell with their actual X, maintain literal counts. Global selected low-source count in x1 can be sharpened to n times number of actual selected dedicated source targets, not literal labels, since each source P_H polynomial shared by all its labels. All q_H and q_L finite source-count conditions preserved.

## 2. Explicit infinite perfect variable-gap family with genuinely mixed shell

Fix ANY odd a=2n+1>=7,P=a−2,A=n+1,g=nP,F=A P. Let j be a positive integer multiple of 2P, with j→∞ (j even and divisible P). Set
   q=2j,
   f=a j−1,
   b0=f(P+j),
   c0=b0+P+2j,
   r=(a b0+f)/2.

All dimensions sorted valid for sufficiently large j. Since j even, f odd, P+j odd, b0 odd, r integer. True perfect equality verified directly: continuous f*=2 a b0 c0/(a+b0+c0−2)−a b0= a b0 q/(2b0+2P+q). Substitute b0=f(P+j),q=2j, denominator=2(P+j)(f+1)=2(P+j)a j so f*=f exactly. Thus r equals exact expected quotient, Δ=0, both floor/ceil same. Actual positive chart E=(b0−f)/2−g=(j−1)T/2 where T=a(P+j)−1=C+F, C=g+f. This follows since 2E=f(P+j−1)−2g=(j−1)(aP+f) using f=a j−1 and a−1=2n. Actual h−E=f−nq=j−1, e0−T=aq−2f=2. Hence m=e0=T+2 even, h=(j−1)m/2, Q=ceil(E/T)=j/2, x=mQ−h=m/2 (strict middle), genuine two-shell perfect:
    R=E−CQ=(jF−T)/2,
    U=mR, V=xC, P L=U+V with L=A h.
These exact values apply true chart, no asymptotic rounding. Since P odd, a≡2 mod P, j≡0 modP, T≡−1 modP, m≡1 modP, R≡1/2 modP. Therefore s_c=U modP=(P+1)/2=n, s_r=V modP=P−n=n−1, both nonzero and sum P. Thus genuinely mixed label necessary in the separate-shell strategy. L_c=floor U/P,L_r=floor V/P, L=L_c+L_r+1.

All explicit physical theorem guards hold for sufficiently large j at FIXED a:
- f~a j≥2P, K=E+g~(a/2)j²>K requirement A f=O(j); E>0,m~a j≥3P. Q=j/2≥2. F−a=2n²−n−2>0, so R~(F−a)j/2→∞, R>s_c P, Q<=floor(E/C) follows R>=0; C~a j>=P.
- q_H=A h~A a j²/2, E~a j²/2, so q_H≤(a−2)E since A<a−2 for n>=3. Selected low source count q_L=n m=O(j) (x=m/2>=2, no dedicated spares required), hence total <=(a−2)(K−1) eventually. Actual global boundary realization allowed.
- Residue full target count u=floor(L_r/A) ~ a² j²/(2 P A). Total h~a j²/2. Ratio u/h→a/(P A)<1 since n>=3. Full common target count v=h−u−1_{rho>0} ~positive constant j², hence v>s_c m (linear). Residue time-window bound ceil(P(L_r+1)/C)≤x+P/C+1=O(j), so u≥ bound eventually. Full target order of §1 therefore valid.
- All original scalar module, moment interpolation, low clusters and actual finite normalized conormal lift gates explicitly retained. Consequently the new GLOBAL actual mixed-label proof plus boundary realization gives expected perfect full tangent rank at r on this entire variable-q infinite family, upon independent source audit. By deleting points from the full rank square Jacobian (perfect parameter row dimension equals ambient), at any lower r all retained original reduced tangent columns independent. Adding ordinary points preserves ambient full rank above r. Thus actual all ranks on this family, without PAPER ceiling. q grows with j, not fixed-gap eventual theorem.

Comparison with OLD LISTED grouping routes (not global novelty vs every prior theorem): in this perfect case all independent groups need zero signed slack. Since E/T=(j−1)/2 half-integer, H=w E/T integer forces even w. Prior partition into pair/triple therefore only pairs. Every pair uses H=j−1 and balanced moment D1=j/2−1,D2=j/2, common R. For large j,
    R/j → (F−a)/2 = n²−n/2−1,
    d(n+1)H/j → n²−1,
so common reserve R<(n−1)L_pair, old pair lower literal guard fails. For pair upper if R<d L_pair, extra exclusive X=C~a j while n L_pair−R has ratio nA−(F−a)/2 = 3n/2+1 <a=2n+1. Thus old pair upper extra guard fails too. Base equal-D sufficient e0 Q<=h fails since m Q−h=m/2>0. New actual all-high global boundary and one mixed label supply a real missing route for these prescribed sufficient strategies; do not assert no other old proof closes them. No raw finite rank extrapolation.

## 3. Exact small-f residual

For positive chart E>0, actual sorted b0=2K+f>2g=(a−1)(a−2). Continuous f*=a b0 q/(2b0+2P+q). If q>=4, then f*>=2 a b0/(b0+a)>2a−3=2P+1 since 3b0>a(2a−3) for every a>=7 (3(a−1)(a−2)−a(2a−3)=a²−6a+6>0). Literal floor f>f*−2>2P−1, integer f>=2P; ceil f>=f* likewise. Thus f<2P possible ONLY q∈{1,2,3} in actual chart. Those fixed-q families already have separate actual eventual lower+upper both parity proofs with individual finite guards. New boundary lemma intentionally doesn't claim f<2P. No unrestricted finite width or varying-a completion inferred.

Independent audit of §1 actual target ordering (full rounds/one partial and forbidden H* index) and §2 exact perfect formulas/physical finite guards requested following parent source audits. No Lean, no official submission.

