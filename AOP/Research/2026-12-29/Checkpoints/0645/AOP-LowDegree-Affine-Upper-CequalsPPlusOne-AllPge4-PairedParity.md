# Low-degree affine upper C=P+1: ALL P≥4 viable positive baseline scalar-overlap

Uses the actual independent whole-mixed separation theorem and sharpened whole-cell paired singleton gate in AOP-LowDegree-Affine-Upper-PequalsC-AllScalarOverlap-WholeCellPairedGate.md. Same literal conditions, now C=P+1,P≥4,u+v=P,1≤u≤P−2, v≥2,Q≥P+3,P+Q≥2C+2 (hence Q≥P+4), positive upper D=PQ−PH−QL≤P+Q. No assertion floor sum C−2 or hidden u≥P−1. We close all positive-u of this scalar-overlap layer, P3 separate.

Define α=H/Q,β=L/P,U=u+α,V=v+β (α+β<1), U+V<P+1. Let δ_R=max(0,u+H−Q), δ_C=max(0,L−u−1). Then
    K_R=P−δ_R, K_C=P−1−δ_C.
The δ positives mutually exclusive as before; δ_R>0 forces L<u, δ_C>0 forces Q−H>u. Whole-cell gate is A/m+B/l≥1 where A=floor((P−1)K_R/2),B=floor((Q−1)K_C/2). At one P4 parity profile use stronger actual half-slot allocation directly.

## 1. No positive δ

A=P(P−1)/2 exactly, B≥[(Q−1)(P−1)−1]/2. Hence
    A/m+B/l ≥ (P−1)/(2V)+[(P−1)−P/Q]/(2U).
For P≥5 both coefficients ≥P−2 so sum >2(P−2)/(P+1)≥1. For P4,Q≥8, both coefficients ≥5/2, so sum≥(5/4)(1/V+1/U)>1 since U+V<5. All H/L incl zero.

## 2. δ_R>0, t=Q−H integer 1≤t<u

K_R=v+t,K_C=P−1, α=1−t/Q, β<t/Q, U≤P−v+1. Twice ratio excess as in preceding P=C proof except second v−1−α:
    E=[(P−1)(t−β)−ε_R]/(PV)
      +[(Q−1)(v−1−α)−ε_C]/(QU)−1/P−1/Q,
where ε_R,ε_C∈{0,1}. First term positive. If v≥4 second ≥(v−2−(v−1)/Q)/(P−v+1)≥(2−3/Q)/(P−3)>2/P, done. If v3, second≥(1−2/Q)/(P−2)≥1/P. First >(P−3)/(PV)>(P−3)/(4P), giving ≥1/P for P≥7. Remaining v3 with t<u implies P5 or6. P5 u2 t1 forces L0; A8,m15,B=2(Q−1),l=3Q−1, sum>1. P6 u3 t1 or2 and Q≥10 forces L≤1; A≥10,m≤19, B≥(5Q−6)/2,l≤4Q−1, both ratios >1/2.

If v2, u=P−2. For P≥5 and t1, β<1/Q forces L0, m=2P, A=floor(3(P−1)/2). P5 A/m=6/10 and B/l≥((Q−1)(P−1)−1)/(2Q(P−1))≥1/2−5/(2·9·4)>2/5. P≥6, A/m≥(3P−4)/(4P)≥7/12; B/l≥1/2−P/[2Q(P−1)]≥1/2−1/15>5/12. For t≥2, comparison of increasing ratio (A grows at least floor((P−1)/2) per t unit, initial A(t2)=2(P−1), slope enough since Q≥P+3) gives
    A/m ≥ 2(P−1)/(P(2+2/Q)) ≥ (1−1/5)/(1+1/8)=32/45.
B/l≥1/2−P/[2Q(P−1)]≥1/2−5/(2·8·4)> 13/45. Done.

P4 and δ_R>0 forces u2,v2,t1,L0,H=Q−1 (only possible t<u). Whole-cell gate may fail; actual half-slot assignment below.

## 3. δ_C>0, t=P−L integer 1≤t<v−1

K_R=P,K_C=u+t, β=1−t/P, α<t/P, V≤P+1−u. Twice ratio excess
    E=[(P−1)(u−β)−ε_R]/(PV)
      +[(Q−1)(t−α)−ε_C]/(QU)−1/P−1/Q.
Both terms positive. If u≥3 first≥(u−1−u/P)/(P+1−u)≥(2−3/P)/(P−2)>2/P. If u2 first≥(1−2/P)/(P−1)=(P−2)/(P(P−1)). Second >[(P−1)Q−(2P−1)]/(3PQ), because U<3 and t−α>1−1/P. This last ≥1/Q+1/[P(P−1)] for P≥5: equivalent Q[(P−1)−3/(P−1)]≥5P−1, follows Q≥P+3 and (P−1)−3/(P−1)≥P−2, (P−2)(P+3)≥5P−1 for P≥5. Thus E≥0.
If u1, comparison of ratios increasing from t1 gives B/l≥(1−1/Q)/(1+1/P) (slope floor((Q−1)/2) sufficient since P≥4), while A/m=(P−1)/(2V)≥(P−1)/(2P). For all P≥4,Q≥8, these sum ≥(7/8)/(5/4)+3/8=7/10+3/8>1. P4 cannot have δ_C>0 with u2 (L≤3), so all.

## 4. Literal P4 parity profile: actual odd caps and half slots

C5,P4,u2,v2,H=Q−1,L0, Q≥8. Thus l=3Q−1,m=8, K_R=K_C=3. Each lowrow's three genuine row-mixed sources cap3 gives total9 slots: each one exclusive pair (3 pairs), two singleton residues from distinct sources fill fourth whole cell, final singleton at one half cell. Choose consecutive 9 slots on cyclic list of 16 slots (each of 8 LL cells paired adjacent), advancing by9 per lowrow, start boundary zero. Each row receives four whole cells and exactly one half cell (start/end parity alternates). All row allocations permitted by 0543 true exclusive/same-side singleton proof.

At lowcol j remaining LL demand n1 half cells + n2 whole cells, source count N=Q−1 each cap3. It suffices n1≤N and total n1+2n2≤3N. Indeed if n2≤N assign all pairs as exclusive, n1 singles to distinct source (each has one pair capacity+one singleton). If n2>N assign N exclusive pairs and remaining n2−N whole cells via two distinct singles, total singles n1+2(n2−N)≤N. All source slot counts and per-source at most one singleton. Opposite half cell receives genuine opposite singleton from row, valid since no R_sp×J_sp HH.

The row singleton half-cell column index of rows numbered 2k and 2k+1 is (k+4) mod8: start slot positions 18k or18k+9 (mod16); even start singleton at end, odd at start. Thus n1≤2ceil(l/16)≤(3Q−1)/8+2≤Q−1 for Q≥8. Aggregate row occupation in each col differs by ≤2 (full circuits plus final partial circuit of 9l slots); each remaining demand ≤7l/8+2≤3(Q−1) for Q≥11. The three literal smaller values yield exact maximum demand via 2l−2floor(9l/16) (or actual partial complement):
 Q  l   max demand   cap
 8  23     21          21
 9  26     24          24
10  29     26          27
(For Q8 partial remainder15, min occupancy is 25 not 24.) These follow direct division, no rank check. Thus every LL target fully allocated in every Q≥8. Prior simultaneous actual whole mixed separation and spare last-solve applies verbatim with K_R=K_C=3.

## 5. Scope

All C=P+1,P≥4 positive-u affine upper c=C−1 now proved via literal arithmetic and previously audited actual rank; u0 earlier theorem. P3,C4 residual L0,H=Q−1 has genuine aggregate shortage6 under this architecture; small L1 conditional cases also need more. No extrapolation from arithmetic or known lower. C−2 corner and C≥P+2 distinct. 
