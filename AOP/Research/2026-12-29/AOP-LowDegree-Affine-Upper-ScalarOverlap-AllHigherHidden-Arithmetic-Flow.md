# All higher hidden viable low-P affine upper c=C−1: arithmetic, donor and missing-cell flow

This is standalone exact arithmetic for the companion actual all-edge asymmetric spare/second-order proof. Conditions C≥P+2, P≥3, Q≥C+2, P+Q≥2C+2, 1≤u≤P−2, v=C−1−u, 0≤H<Q,0≤L<P, l=uQ+H,m=vP+L, 0<D=PQ−PH−QL≤P+Q. Put h=C−P≥2, α=H/Q,β=L/P, α+β<1. Define
    h_R=max(0,u+H−Q), h_C=max(0,v+L−P),
    K_R=C−1−h_R, K_C=min(P−1,C−1−h_C),
    A=floor((P−1)K_R/2), B=floor((Q−1)K_C/2), Z=lm−lA−mB.
If Z≤0 previous actual whole-cell gate suffices. For Z>0 we prove:
1. L≤u, h−h_C≥1 (hidden remains), K_C=P−1.
2. z_max=ceil(Z/m)≤floor((Q−1)/2).
3. After 3-or-more general cyclic row LL allocation of A whole cells per lowrow, there is integral missing-cell allocation of Z distinct LL cells, z_s (balanced) per lowcol, ≤m−2v−1 per lowrow, ≤l−2u−1 per lowcol, with one donor predecessor lowcol j≠s for each s such that no missing (r,s) shares a missing (r,j). All donor lowcols bijective, choose two distinct actual col-mixed owners of j per missing cell, degree Q−1 enough.
4. Exact regular high target capacity: at mixed highcol l−1−h_R≤(u+1)(Q−1), at mixed highrow m−1−h_C≤(v+1)(P−1); full vertices trivial. These are actual cross repair budgets in companion proof.

No numerical sweep. All parity floor losses explicit.

## 1. If L≥u+1, Z≤0

Suppose L≥u+1. Then t=P−L≥1, α<t/P, β=1−t/P. Since Q−H>QL/P>u, h_R=0. Also h_C≥h, so K_R=C−1=u+v, K_C=u+t. Need A/m+B/l≥1. Let U=u+α,V=v+β. Write doubled floor losses ε_A,ε_B∈{0,1}. Exact excess over 2 in twice ratio is
   [(P−1)(u−β)−ε_A]/(PV)
    +[(Q−1)(t−α)−ε_B]/(QU)−1/P−1/Q.            (1)
For u≥3, first term ≥(u−1−u/P)/(v+1). Second term ≥[(Q−1)(1−1/P)−1]/[Q(u+1/P)] (ratio increasing in t after α<t/P), hence ≥1/P−2/(Qu), because u≤P−2. Suffices Q(u−1−u/P)/(v+1)≥1+2/u. For u≥4, left ≥u−2≥2, right≤1.5. For u3,P≥9, left ≥2−3/P≥5/3. For u3,P≤8, Q≥2C+2−P=2v+10−P≥2(v+1), left≥2(2−3/P)≥14/5>5/3. Thus (1)≥0.

For u1 or2, use direct paired bound B/l≥floor((Q−1)(u+1)/2)/[Q(u+1/P)]. Indeed B(t) grows at least floor((Q−1)/2) per t increment; comparing the ratio denominator u+t/P to t1 shows this increasing lower bound (slope condition floor((Q−1)/2)(u+1/P)≥floor((Q−1)(u+1)/2)/P follows (Q−2)(uP+1)≥(Q−1)(u+1)). Also A/m≥[((P−1)(u+v)−1)]/[2P(v+1)].

u1,P3: L≥2 forces L2,t1. A=v+1,m=3v+2, ratio>1/3. Q≥2C+2−P=2v+3≥9, B/l≥(Q−1)/(Q(1+1/3))≥2/3. P≥4: Q≥P+4≥8, v≥P, B/l≥(1−1/8)/(1+1/4)=7/10, A/m≥3/8−1/40=7/20, sum>1.

u2: B/l≥(3−4/Q)/(2(2+1/P)), A/m≥(P−1)/(2P)+(P−2)/(2P(v+1)).
- P≥6,Q≥10: B/l≥3/5, A/m≥5/12, sum>1.
- P5: v≥4,Q≥2v+3≥11. v4 gives A/m≥.46=23/50, B/l≥(3−4/11)/(22/5)>27/50. v≥5,Q≥13 gives B/l≥175/286>3/5, A/m≥2/5. 
- P4: v≥3,Q≥2v+4. Sum≥3/8+1/[4(v+1)]+2/3−4/[9(v+2)]=25/24−(7v−2)/[36(v+1)(v+2)]>1 since subtracted fraction<7/[36(v+2)]≤7/180<1/24.

Thus all L≥u+1 no deficit. Therefore when Z>0, L≤u, h−h_C=min(h,u+1−L)≥1, and K_C=P−1. In fact if h_C=0, residual hidden dimension h≥2; if h_C≥1 we may use one assigned destination group without extra constraint, see companion proof.

## 2. Universal donor capacity when Z>0

Now L≤u, let U=u+1≤P−1. KR≥v+1, A≥[(P−1)(v+1)−1]/2. B=floor((Q−1)(P−1)/2). Need l(1−A/m)−B≤floor((Q−1)/2). Equivalently twice first term≤2B+2floor((Q−1)/2), RHS≥P(Q−1)−2. Since α<1−β, l≤Q(U−β), and positive numerator N=(P−1)(1−β)−1≥1−2/P>0 (β≤u/P≤(P−2)/P), we have
    2l(1−A/m) ≤ Q(U−β)[(P+1)/P−N/(P(v+β))].      (2)
If U≤P−2, RHS≤Q(P−2)(P+1)/P=PQ−Q(1+2/P)≤PQ−P−2. 
Thus only U=P−1, i.e. u=P−2. Then C=P+v−1, h=v−1≥2 so v≥3, Q≥2C+2−P=P+2v. For P≥5 put
    G=P−(P−1−β)[(P+1)/P−N/(P(v+β))].
Equation (2)≤Q(P−G), need QG≥P+2.
    PG=1+(P+1)β+(P−1−β)[(P−2)−(P−1)β]/(v+β)
      ≥1+(P−2)^2/(v+1)+β[(P+1)−(P−2)(P−1)/(v+1)].
If coefficient of β<0, use β≤(P−2)/P, giving PG≥P−2/P (plus positive last term), G≥1−1/P. Q≥P+6 ⇒QG≥P+5−6/P≥P+2. If coefficient≥0, set d=P−2≥3, x=v+1:
    P Q G ≥ (2x+d)(1+d²/x)=2x+d+2d²+d³/x
       ≥ d+2d²+2sqrt(2d³) ≥ (d+2)(d+4)=P(P+2).
Last inequality equivalent d²−5d−8+2sqrt(2d³)≥0, immediate d≥7 and direct for d3,4,5,6 (squaring negative part: d3 compares216≥196, others even easier). Thus QG≥P+2. This proves donor bound for P≥5.

For P3, u1 and v≥3, L≤1, K_R=v+1,A=v+1,B=Q−1. If L0,m=3v,l≤2Q−1:
    Z/m≤Q(v−2)/(3v)+(v+1)/(3v)≤Q/3+4/9≤(Q−2)/2
since Q≥P+2v≥9. If L1,m=3v+1,l<5Q/3,
    Z/m≤Q(v−3)/(3(3v+1))+1≤Q/9+1≤(Q−2)/2.
For P4,u2 (u1 covered U≤P−2), L≤2,v≥3,Q≥2v+4,B≥(3Q−4)/2. If t=Q−H=1, β<t/Q forces L0, K_R=v+1 and A/m≥(3v+2)/(8v). Then
    Z/m≤3Q/8−3Q/(4v)+11/8+1/(4v).
Difference from (Q−2)/2 (desired upper bound) is at least Q(1/8+3/(4v))−19/8−1/(4v)≥v/4−3/8+11/(4v)>0.
If t≥2,K_R=v+2, A/m≥(3v+5)/(8v+4)=3/8+7/(16v+8). Difference from (Q−2)/2 ≥ Q(1/8+21/(16v+8))−19/8−7/(16v+8)>0 using Q≥2v+4 (first≥v/4+25/8, subtracted≤5/2). Thus all P3/4.
Hence Z/m≤floor((Q−1)/2) all cases; integer z_max same.

## 3. Integral missing-cell and donor assignment, row compatibility

Assume Z>0. Then A<m and B<l. Choose A distinct whole cells per lowrow cyclically across m columns, advancing by A. Available graph (not row-filled) every row degree d=m−A, each col degree d_s∈{floor(ld/m),ceil(ld/m)}. Since ld−mB=Z>0, every d_s≥B. Set z_s=d_s−B, so sum Z, z_s balanced, max z_max≤floor((Q−1)/2). We will leave exactly z_s missing cells per col, then B available cells filled by col-mixed LL allocation. Each col can cover B via exclusive pairs and paired singleton residues of its Q−1 true sources cap P−1.

Partition m physical lowcols arbitrarily into disjoint 2-cycles, and one 3-cycle if m odd. Donor permutation maps each column j to its successor s within its cycle, no fixed point. Need at most one missing cell per (actual lowrow, cycle), so when (r,s) missing, (r,j) for its predecessor donor j cannot be missing. Also degree missing per lowrow≤K=m−2v−1≥0. Use fractional missing assignment on each available edge (row,col s) weight z_s/d_s. Column sums z_s. Each weight≤1/3 since B=floor((Q−1)(P−1)/2)≥2 floor((Q−1)/2)≥2z_s. Thus row-cycle sum≤1 for pair/triple. Row sum≤d(1−B/d_max) where d_max≤ld/m+1. If A≥2v+1, row bound automatic since d≤K. This holds P≥5 from KR≥v+1, A≥floor((P−1)(v+1)/2). Otherwise P3/4 and A≤2v: d≥(P−2)v, including L contribution, so m/d≤P/(P−2)≤3. Consequently d B/d_max ≥ Bm/(l+3). For P3,u1 B=Q−1,l+3≤2Q+2,m≥3v gives ≥v (Q≥5), and 2v+1−A≤v. For P4 B≥(3Q−4)/2,l+3≤3Q+2,m≥4v gives ≥v (Q≥4), and 2v+1−A≤v/2. In all cases row sum≤d−(2v+1−A)=m−2v−1=K.

Convert fractional point to integral maxflow: col nodes supply z_s, edges to specific row-cycle node if corresponding cell available (capacity1 each), row-cycle to its row cap1, row to sink capK. Integer capacities; fractional feasible ⇒ integer feasible (standard augmenting path or integral max-flow). Exactly z_s missing cells per col, row degree≤K, cycle at most1. Also column missing count≤floor((Q−1)/2)≤l−2u−1 since l≥uQ,u≥1,Q≥7. This meets forbidden label set bounds of asymmetric spare proof.

For each destination s, use its unique predecessor donor j in that same cycle. z_s missing rows distinct, none missing in j. Select 2z_s distinct actual col-mixed source owners in lowcol j and partition into pairs for these missing cells; true degree Q−1 enough. Each actual source highrow unique. Each selected owner can use actual A motion to target r because (r,j) not missing. This ensures precise physical parameter separation.

## 4. Regular high target count

At full original highcol Q HH sources, l≤(u+1)Q. At mixed highcol Q−1 HH sources plus one actual lowrow: l−1−h_R = uQ+H−1−max(0,u+H−Q)≤(u+1)(Q−1). At full original highrow P HH sources, m≤(v+1)P; at mixed highrow P−1 HH, m−1−h_C≤(v+1)(P−1) from formula. Thus assign all original nonmixed-high target labels to HH edges at their incident original highrow/col, ≤v+1 col repairs or ≤u+1 row repairs respectively. Each edge both orientations possible, independent source crosses. h_R≤u−1,h_C≤v−1; h_C≤h−1 proven. These are all needed exact count gates.

This arithmetic, with actual companion proof, removes conditional whole-cell upper gate for all stated viable c=C−1,C≥P+2. It does not address C−2 integer corner h≥2 or hidden u≥P−1. No finite format scan.
