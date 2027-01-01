# Nonperfect ordinary all-rank three-factor family for EVERY prescribed odd minimum m>=5

2027-01-01 JST. New arithmetic consumer of actual direct D/E source-coordinate split proof SHA67fda1db037f26cd74ea1c6341945303d75eee39478a613a3d304965d0a84e36 (independent literal derivative proof, no inherited PAPER upper). Unlike uniform-column CRT family, permits ONE active column of degree one rather than two. This suffices for all odd prescribed minima including primes m≡1 mod4. It proves explicit ONE strict balanced format for every such minimum, not all aspect ratios/all AOP. No numerical rank sweep or Lean.

## 1. Exact dimensions and occupancy parameters

Fix ANY odd integer m>=5. Define
    d=m, q=2m−7, B=q+2=2m−5,
    H=(m−3)/2, R=B H, P=R+B=B(H+1),
    ε=R mod2 ∈{0,1}, F=(dR−ε)/2,
    e=F+ε+H.
Vector tensor dims are (d,P,e) after sorting; W base vector factor width P, moving D-axis width d, E-axis width e. Important notation B here is integer q+2, not an additional physical axis. H is number of globally empty E columns; F number of ordinary active columns of degree two; ε=1 gives ONE special active column of degree ONE. Identities
    H(q+2)=R, q(d−2)=2(R−1)+1,
    dR=2F+ε
check directly (since 2R−1=(2m−7)(m−2)). q>=3,H>=1,R>=5.

All d,P,e positive. P>d for m>=5 (P=(2m−5)(m−1)/2). Moreover
    e−P=(m/2−1)R+H+ε/2−B>0
since R=B H, H>=1, m/2−1>=3/2. Thus d=m is indeed prescribed minimum, odd. Strict balanced sorted:
    (d−1)(P−1)−e
     =(m/2−1)R+(m−1)(B−1)−H−ε/2>0.
Because H>=1 and R=B H>=5H, first term alone exceeds H+ε/2. Hence not unbalanced flattening family.

## 2. Actual lower roster, true critical floor

Construct binary d×e grid with each row exactly R occupied centers, F normal active columns each degree2, optional special active col degree1 if ε=1, H globally empty columns. Count dR=2F+ε. Choose actual incidence by cyclic row assignment: process F normal cols then special if present, allocate their 2 or1 next consecutive rows in cyclic list of all d rows, advancing slot counter. d>=5 means no repeated row in one col, total dR slots exactly R per row. Distinct original owners each occupied cell. 
Total raw parameter count of r=dR ordinary labels tangent width S=d+P+e−2, ambient N=dPe. Real base W single factor, occupied source kernel decomposes into same-row neighbor coefficient coordinates (D movers) and same-col neighbor coordinates (E movers) exactly as direct-split theorem. Every normal active empty cell actual Q dim P−R−2=q. Optional special col empty Q dim q+1. Globally inactive empty Q dim P−R=B. All positive, no empty surplus.

For every normal active col D supply=2(R−1), D demand=(d−2)q=2(R−1)+1, exactly one unfilled dimension. If special col present, its supply R−1, demand (d−1)(q+1). Shortage
    (d−1)(q+1)−(R−1)=d+P−3
by q(d−2)=2R−1, P=R+q+2. Nonnegative. For each row E supply is sum over its occupied labels of (column degree−1): normal label contributes1, special owner contributes0. Thus row E supply R, except on the one actual row owning special label (if present) R−1. E demand H(P−R)=HB=R in every row. Therefore D and E both ≤ need throughout. The actual direct split physical rank theorem (same row/column incoming coefficient differences, tied actual rates per owner, independent target probes per true physical column/row and disjoint source and target blocks) proves full raw-independent rank r S.

Total room N−rS equals actual Q−K sum from literal cells, which splits into these D/E capacities exactly:
    N−rS = F + ε(d+P−3) + ε = F + ε(d+P−2).
For ε=0 this is F>0, <S because e=F+H. For ε=1 it is F+d+P−2>0, and S−room=1+H>0. Therefore N/S lies strictly between r and r+1, genuine lower critical and upper critical (not a chosen arbitrary rank).

## 3. Upper at r+1, both arithmetic parity cases exact

If ε=0 add one ordinary owner in any empty cell of normal active col j0. If ε=1 add one ordinary owner in an empty cell of SPECIAL actual col j0 (not the original special owner's row). Exists since old degrees 2 or1<d. Let row i0 get R+1; only col j0 degree increases by1. Other columns and row counts unchanged. Central empty cells remain with no surplus: old q>=3 active decreases by at most1 (doubly changed cell now occupied), inactive B>=5 decreases1 only in i0. All genuine new source/target dimensions as direct-split theorem.

Every unchanged normal active col j≠j0: if changed row i0 occupied there then D supply increases1 and demand unchanged; if empty then D demand decreases1 and supply same. Thus exact equality now there, prior shortage1 removed.

If ε=0, changed normal col j0 now degree3: D need (d−3)(q−1) vs old (d−2)q, drop q+d−3≥1, supply increases by R (new owner's row-neighbor count) and no decrease among old owners. Hence D≥need there too. For E capacity, every existing owner in changed col gets +1 true same-column coefficient; new owner contributes2, changed row demand decreases H, all others unchanged or increased. Previously equal every row, so all E≥need.
 
If ε=1, changed special col j0 now degree2. Old special row owner's D contribution R−1, new owner contribution R (its row R+1). Need (d−2)q=2R−1 by identity, exact equality. E-wise old special owner gains +1 from changed column degree, acquiring row total R and filling its previous sole shortage1. New owner's row adds actual one same-column coefficient compared to old R and its inactive demand falls from R to R−H. Others unchanged with exact equality. Thus E≥need on all rows.

All actual upper inequalities of direct-split theorem established for the genuine updated roster. Use fresh generic actual core mark choices and literal rates as proof; lower and upper need not same rank witnesses. D first-order images exclusively ACTIVE columns from same-row coefficient blocks, E moves only into INACTIVE columns from same-column coefficient blocks. True collective maps surject onto all respective Q by actual rank-opens; disjoint source and target support. CP0806 physical Schur proves r+1 full ambient. Since r lower independent and r+1 upper full, every ordinary rank expected for these actual dimensions. No borrowed upper.

## 4. Examples, scope and novelty distinctions

m=5: q3,B5,H1,R5,P10,d5,ε1,F12,e14,r25,S27,N700,room25,ceil26. Actual dims (5,10,14); one special column of degree1 essential to this certificate, previous bounded min5 result may overlap. 
m=7: q7,B9,H2,R18,P27,d7,ε0,F63,e65,r126,S97,N12285,room63,ceil127. Actual (7,27,65), all ranks by direct proof (min7 not just asymptotically large).
m=9: q11,B13,H3,R39,P52,d9,ε1,F175,e179,r351; inequalities exact as above. Minimum 9, actual (9,52,179) strict balanced. 
Thus all prescribed odd minimum values >=5 occur in this explicit nonperfect exact family, including all odd primes >=5. Larger min=161 prior asymptotic/PAPER sources may overlap and small examples may be previously known; no external novelty or percentage claim. This arithmetic expands previous uniform q1 and CRT families; even-min other proofs separately, no double-count. It does not establish all triples of given min values, nor even all rectangular aspects. True physical direct-split theorem SHA67fda1db037f26cd74ea1c6341945303d75eee39478a613a3d304965d0a84e36 consumed; CP0806/0947 actual source checks inherited. Independent mathematical audit requested, no finite tensor test, H3/Lean or official submission.

