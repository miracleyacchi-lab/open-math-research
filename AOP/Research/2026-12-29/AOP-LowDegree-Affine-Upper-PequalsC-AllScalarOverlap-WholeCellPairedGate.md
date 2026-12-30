# Affine upper scalar-overlap c=C−1: improved whole-cell gate and ALL P=C positive baseline

This strengthens the independently accepted true actual architecture AOP-LowDegree-Affine-PositiveBaseline-Upper-WholeMixedSeparation-ConditionalSlots.md. Same exact conditions C≥4,3≤P≤C,Q≥C+2,P+Q≥2C+2, actual fixed positive l=uQ+H,m=vP+L,r=Pa−l=Qb−m, 1≤u≤P−2,u+v=C−1,v≥C+1−P, 0≤H<Q,0≤L<P, 1≤D=PQ−PH−QL≤P+Q. No general upper beyond those conditions. Define K_R=v+min(u,Q−H),K_C=u+min(P−1−u,P−L) as prior.

## 1. Sharper allocation of whole LL cells

A stronger simple sufficient gate than previous pairs-only inequality is
    l A + m B ≥ lm,
    A=floor((P−1)K_R/2), B=floor((Q−1)K_C/2).       (♣)
If A≥m all row side can fill, if B≥l all col side can fill. Else choose A distinct whole cells per lowrow in consecutive cyclic lowcolumn order, advancing by A modulo m; each col has at least floor(lA/m) row-filled cells, so its remaining count≤ceil(l(m−A)/m)≤B. On each lowrow there are P−1 true mixed sources cap K_R. Split their capacity into exclusively allocated pairs and leftover singletons, at most one singleton per source. Pair any two singleton residues from DIFFERENT sources into one whole target cell (same-side pair actual rank cp0543), discard at most one leftover. Thus exactly floor((P−1)K_R/2) available whole cells; use only assigned count, unused capacity ignored. Same lowcol. Every cell has two slots, no row/col sharing needed, each source ≤one singleton. This yields prior exact actual mixed/HH separation rank, not arbitrary scalar duals. Compared to prior A=(P−1)floor(K_R/2), this recovers all paired singleton slots.

## 2. Prove (♣) for every P=C

Now C=P≥4, v=P−1−u≥1. Let α=H/Q,β=L/P, U=u+α,V=v+β. True upper D>0 implies α+β<1; U+V<P. Define
    δ_R=max(0,u+H−Q), δ_C=max(0,v+L−P).
Then K_R=P−1−δ_R,K_C=P−1−δ_C. They cannot both be positive: δ_R>0 ⇒ Q−H<u ⇒ L<P(Q−H)/Q<u, hence δ_C=0. δ_C>0 ⇒ L>u+1 ⇒ Q−H>QL/P>u, hence δ_R=0. Need A/m+B/l≥1.

Case δ_R=δ_C=0. Since Q≥P,
    A/m+B/l ≥ (((P−1)^2−1)/(2P))(1/V+1/U)
       ≥ (P−2)/2 ·4/(U+V) > 2(P−2)/P ≥1.
Here floor loses at most1/2 in each numerator; (Q−1)(P−1)−1 over Q ≥ ((P−1)^2−1)/P. Strong arithmetic through all H/L (including 0).

## 3. δ_R>0: t=Q−H integer 1≤t<u

Here K_R=v+t,K_C=P−1. α=1−t/Q,β<t/Q; U=u+α≤P−v,V=v+β. Write ε_R,ε_C∈{0,1} for parity losses from doubling A,B. Exact excess over 2 in twice A/m+B/l is
    E=[(P−1)(t−β)−ε_R]/(PV)
       +[(Q−1)(v−α)−ε_C]/(QU)−1/P−1/Q.
First numerator always positive (P≥4,t−β>1−1/Q>0). If v≥3, second positive term≥(v−1−v/Q)/(P−v)≥(2−3/Q)/(P−3)>2/P, so E≥0. Explanation: numerator increasing v, denominator decreasing; inequality P(2−3/Q)>2(P−3) follows Q>P.
If v=2, second term≥(1−2/Q)/(P−2)≥1/P. First term> (P−3)/(PV)>(P−3)/(3P) (since t<u<Q, β<1). For P≥6 this ≥1/P≥1/Q. Remaining P≤5 with t<u requires P5,u2,t1,v2; β<1/Q and L integer ⇒L=0. A=6,m=10, B=2(Q−1),l=3Q−1; sum>1.
If v=1, u=P−2. A=floor((P−1)(1+t)/2). Let k=floor((P−1)/2). Then A≥P−1+(t−1)k and k(Q+1)≥P−1. As β<t/Q, the ratio A/m≥(P−1)/(P(1+1/Q)) (elementary increasing ratio comparing t to1). This ≥9/14 using P≥4,Q≥6. B/l≥((Q−1)(P−1)−1)/(2Q(P−1))≥7/18. Their sum>1. This handles all δ_R>0.

## 4. δ_C>0: t=P−L integer 1≤t<v

Now K_R=P−1,K_C=u+t, β=1−t/P, α<t/P, V≤P−u, U=u+α. Twice ratio excess is
    E=[(P−1)(u−β)−ε_R]/(PV)
       +[(Q−1)(t−α)−ε_C]/(QU)−1/P−1/Q.
Both terms positive. If u≥3, first≥(u−1−u/P)/(P−u)≥(2−3/P)/(P−3)>2/P, done. If u=2, first≥(1−2/P)/(P−2)=1/P. Since t≥1, t−α>1−1/P and U<3; t<v implies P≥5 and Q≥7, so (Q−1)(1−1/P)−1≥3.8>3, second term>1/Q. Done.
If u=1, B=floor((Q−1)(1+t)/2)≥Q−1+(t−1)floor((Q−1)/2), and floor((Q−1)/2)(P+1)≥Q−1. Since α<t/P, comparing ratios to t1 gives B/l≥(Q−1)/(Q(1+1/P))≥2/3. A/m≥((P−1)^2−1)/(2P(P−1))=(P−2)/(2(P−1))≥1/3. Sum≥1.

Thus (♣) for every P=C positive-u scalar-overlap upper. Together with accepted u0 affine upper these cover all viable P=C at floor sum C−1 (not floor sum C−2 integral corner, not u≥P−1). More general P<C may satisfy sharper conditional (♣), but no universal inference: aggregate deficits still possible. All rank proof inherited exact true prior whole-mixed separation, cp0543 actual paired singleton geometry, no numeric rank.
