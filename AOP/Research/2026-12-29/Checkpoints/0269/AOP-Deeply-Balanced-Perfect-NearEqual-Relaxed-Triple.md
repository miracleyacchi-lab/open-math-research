# Relaxed triple-quotient lemma and deeply balanced perfect near-equal Segre families

Characteristic-zero proof extending AOP-Pure-Quotient-Triple-Intersection-Segre-Factorization.md (single-edge) and AOP-Interior-Perfect-Equal-Rounding-Matching-Family.md. Uses auditor's exact partition budget in AOP-PureQuotient-TripleIntersection-ExactPartitionBudget-Quantitative-Extension.md. Important: no initial total tangent independence at T=2k+1, no coordinate packet width. Gives complete perfect formats with all affine dimensions nearly equal and unbounded, using established AOP theorem only for smaller equal-factor base ranks far from its critical gap. Independent audit requested.

## 1. Relax initial triple arrangement hypotheses

In pure quotient triple lemma, initial direct TOTAL A+B+C was used only to ensure:
 (i) individual final dimensions preserved under generic pure quotients,
 (ii) each pair sum either direct (if proper) or spans whole W,
 (iii) initial triple intersection zero, giving exact initial E dimension.
Thus it is sufficient at initial stage that each individual subspace proper and its dimension will fit final q, EACH pair sum has expected min(sum dimensions,current dim W), and one pair is independent (or otherwise initial triple already zero). No need all three jointly independent. Initial pair min rank persists under later generic pure quotient: any proper sum avoids next generic pure line since pure image spans ambient; any full sum remains full. Individual dims preserved by final slack. Nonproportionality of f1,f2 from coker T uses only pair direct-or-full and individual proper (unchanged original proof), not joint directness. Initial E dimension c0=2(N−t0)−(dimA+dimB+dimC) by initial triple0; if E already0, all later zero and expected lower bound≤0. For nonzero E, each generic pure quotient reduces by2 unless pointwise dependence; same UFD partition obstruction with t+c≤B, where
 B=min_i a_i + N/min_i a_i −2
 exact maximum N_I+N_J−2 over nontrivial partitions (auditor proof: each N_I between min and N/min, x+N/x convex, endpoints attained).
At final number r≥B, any dependent-only stage with c≥2 has enough remaining r−t≥c pure quotients losing≥1 to kill E; otherwise every step loses2 until ≤1. Original conclusion:
 dim E_final=max(0,2(N−r)−Σdims),
 dim triple intersection=max(0,Σdims−2(N−r)).
This exact relaxation is crucial when base tangent union of all selected marks already saturates, but individual required pairs still have expected ranks.

## 2. Actual high→low transfer with only two base rank conditions

Fix base Segre product N, chart S, k≥1, T=2k+1 selected generic pure marks. Choose high group k+1, low group k, selected high mark A one, B=k other high tangents, C=k low tangents. Quotient by pure span of these T marks; W0 dimension N−T. Suppose base ORDINARY secant tangent rank at k+1 and at 2k is expected (sub/super as applicable); specifically k+1 tangents independent as needed below. For each subset of u tangent marks, u=1,k,k+1,2k, independence of extra T−u generic pure marks modulo their tangent span up to ambient (pure points span). Thus after quotient by all T pure radial marks the tangent sum has expected rank min(uS,N−T): before quotient rank min(N,(generic tangent rank at u)+T−u)=min(N,uS+T). Conditions hold for prescribed subsets on common nonempty opens, other radial marks generic independent of fixed subset.

Assume (k+1)S≤N−T, so A+B independent (and A+C), individual dims A S, B,C kS, B+C expected full/direct via 2k rank. Triple initially zero from A+B independent. Additional r−T generic pure marks, r≥max(T,B), final q=N−r=kS+σ with 0<σ<S, individual proper and unchanged. Use relaxed lemma. Then
 dim(A∩B∩C)=max(0,S−2σ).
High group relation kernel K dimension S−σ, projection to chosen A mark injective with image A∩B (other B k tangents independent, high sum Q). Low coker Q/C dim σ. Genuine single marked last-vector motion transfer K→Q/C rank min(S−σ,σ). This is exact same one-edge conclusion under far weaker initial independence. When σ=S/2, disjoint high→low matching closes every group on common generic actual marks, as in previous equal perfect note; no arbitrary multi-edge compatibility needed.

## 3. Perfect equal-rounding criterion in this relaxed regime

Let S even, odd T=2k+1 dividing N, d=2N/T−S positive even, r=T d/2, q=T S/2=kS+S/2. Perfect expected r, high/low occupancy equally d/2 each, high kernel and low coker S/2. Conditions:
 r≥max(T,B),
 (k+1)S≤N−T, equivalently S+2T≤T d (since 2N=T(S+d)),
 base expected tangent ranks at k+1 (independent) and 2k.
Then §2 single-edge invertible on common generic mark opens. Pair every high last basis group with one low, move one chosen high mark's last vector into matched low coordinate; no other motion. Schur rank repair induced map block diagonal square invertible, finite genuine perturbation full N d at perfect r. All smaller expected by deleting whole points and higher span. No coordinate packet M≤axis size requirement; works for k very large and d comparable to base dimensions.

## 4. Explicit infinitely many deeply balanced formats using AOP primary theorem

Take integer s≥1, m=4s+1≥5 base factors all AFFINE dimension n, c=(m+1)/2=2s+1 odd. Choose n odd divisible c and n≥m+1 (infinitely many, e.g. n=(2j+1)c with j≥1). Define
 N=n^m,
 S=m(n−1) even,
 T=n^{m−1}/c odd,
 d=2N/T−S=2 c n−m(n−1)=n+m even,
 k=(T−1)/2,
 r=T d/2 perfect.
Thus full affine format has m copies of n and one n+m, genuinely nearly equal for n→∞, fixed m. Balanced d≤N−S clear for n≥m+1, also d<S+2. q=T S/2, h=q−S=(T−2)S/2 enormous >S−2. This is not previously wide-last packet domain (k≈n^{m−1}/(m+1) huge).

Check partition budget exact for equal base min n: B=n+n^{m−1}−2. r=n^{m−1}(n+m)/(m+1), so
 r−B=n^{m−1}(n−1)/(m+1)−n+2≥0
 since n^{m−1}≥m+1. r≥T since d≥2. Initial direct pair inequality S≤T(d−2) holds: n≥m+1≥c gives T=n^{m−1}/c≥n^{m−2}; d−2≥n, hence T(d−2)≥n^{m−1}≥m(n−1)=S for m≥5,n≥m+1 (obvious powers). Thus all relaxed geometry arithmetic.

For genuine base rank inputs use PRIMARY Abo–Ottaviani–Peterson, *Induction for secant varieties of Segre varieties*, Theorem 5.2, arXiv:math/0607191 (PDF p23 in arXiv pagination): on equal projective dims (P^{n−1})^m,m≥3, let x=N/(S+1), s0=floor x, δ=s0 mod n (0≤δ≤n−1); all ranks ≤s0−δ have expected dimension, all ranks ≥s0−δ+n fill ambient. (This is citation of known theorem, not reconstructed proof; no priority claim.) Sufficient conditions k+1≤x−n and 2k≥x+n since s0−δ≥x−n, s0−δ+n≤x+n. Verify exact:
 k+1=n^{m−1}/(m+1)+1/2.
 x−(k+1)
 = n^{m−1}(n+m−1)/[(m n−m+1)(m+1)]−1/2
 ≥ n^{m−1}/[m(m+1)]−1/2 ≥ n,
 because n≥m+1,m≥5 gives n^{m−2}≥2m(m+1). 
 2k=2 n^{m−1}/(m+1)−1.
 (2k)−x
 = n^{m−1}(m−1)(n−2)/[(m n−m+1)(m+1)]−1
 ≥ n^{m−1}(m−1)/[2m(m+1)]−1 ≥ n,
 since n≥4 (n−2≥n/2) and same power bound. Thus base k+1 subabundant independent and 2k superabundant full by established AOP theorem, exactly outside its possible critical gap. No unsolved equal-base conjecture invoked.

Therefore §3 proves ALL secants expected for affine formats
 (n,n,...,n,n+m), m=4s+1≥5 copies n, n odd multiple (m+1)/2, n≥m+1.
Example m5, c3, n9 gives affine (9,9,9,9,9,14), N=59049,S40,T=2187,r15309,q43740,h43700≫S−2=38; expected denominator S+d=54, perfect r. As n→∞, max/min→1, so this is genuinely deeply balanced even asymptotically, not merely last dimension huge relative others. Generic actual single-edge transfer with initial pair rank and UFD projection, no packet coordinate width. Novelty against any other complete known theorem unclaimed pending literature comparison. Does not solve arbitrary unequal rounding or nonperfect balanced cases.
