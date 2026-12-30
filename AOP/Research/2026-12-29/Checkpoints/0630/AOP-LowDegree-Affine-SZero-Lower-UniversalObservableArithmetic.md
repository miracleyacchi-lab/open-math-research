# ALL viable low-P affine S=0 lower arithmetic, exact whole-cell construction

This removes every slot allocation hypothesis in AOP-LowDegree-Affine-SZero-Lower-ObservableMixedModes-WholeCellFlow.md (the independently reviewed actual theorem): same true W, C≥4, 3≤P≤C,Q≥C+2, P+Q≥2C+2. Exact affine r=Pa−l=Qb−m, l=uQ+H,m=vP+L, u+v=C−1, H,L>0, PH+QL=PQ, 0≤u≤P−2, v≥C+1−P. Thus expected lower room lm(P+Q)/(PQ)>0. All eventual compatible affine widths in this viable subcase are now proved lower, using the previous actual graph+rank, not a numerical scan. The arithmetic is self-contained below. No upper or hidden-capacity case.

Put α=H/Q, β=L/P, α+β=1, 0<α,β<1, U=u+α,V=v+β. Thus l=QU,m=PV, P≤u+v+1=C, Q≥u+v+3 and Q>P. Need mode counts x*,y*≥0, capacities per baseline x_i≤P−1,y_j≤Q−1, extras zero, total ≥
    T=β(P−1)l+α(Q−1)m.
And LL allocation of all actual capacities v/v+1 for row mixed sources, u/u+1 for col mixed sources, exclusive pairs+optional one singleton each. This is exact prior source private-hub capacity and true low-P mixed rank.

## 1. Positive u: explicit integer A,B

Assume u≥1. Let e∈{0,1} be parity of m−v, d=v−e≥0,
    A=(m−d)/2, B=floor(l(m−A)/m).
These are nonnegative integers, A/m+B/l≤1. Put d_B=l−2B, so d_B is smallest integer of parity l with d_B≥−ld/m. Consequently
    −ld/m≤d_B<−ld/m+2, d_B≤1.
Choose *every* baseline lowrow's x_i=x=min(P−1,L+e), baseline lowcol's y_j=y=min(Q−1,u+H−d_B). Others 0. Let ε=x−L∈{0,1}; ε=e except if e=1,L=P−1, then ε=0. Since L,H≥1,u≥1,d_B≤1, all x,y nonnegative. Exact row/col total slots satisfy
    (P−1)v+x ≤2A, (Q−1)u+y≤2B
because 2A=(P−1)v+L+e, 2B=(Q−1)u+u+H−d_B. Therefore prior whole-cell flow condition (3) reduces solely to Qu x+Pv y≥T. All capacities and parity exact.

## 2. Saturated y=Q−1

Directly
    Qu x−β(P−1)l = Q[u(β+ε)−αβ(P−1)],
    Pv(Q−1)−α(Q−1)m = P(Q−1)β(v−α).
If v≥2, v−α≥1 and P(Q−1)≥(P−1)Q (Q≥P). The second term compensates the negative −Qαβ(P−1), leaving positive u part.
If v=1, gates force P=C and u=P−2≥2. The first term ≥Qβ[(P−2)−α(P−1)], nonnegative if L≥2 since β≥2/P. If L=1, this is −Q/P²; second term = (Q−1)/P, greater than Q/P² for Q>P≥4. Hence saturated y always adequate.

## 3. Unsaturated y=u+H−d_B: exact J bound

Elementary substitution, using d_B<−QUd/(PV)+2, yields
    Qu x+Pv y−T
      =Q[u(β+ε)−αβ(2P−1)] + vP(u+α−d_B)+αβP
      > Q J + vP(u+α−2)+αβP,                    (★)
    J=u(β+ε)−αβ(2P−1)+v(u+α)(v−e)/(v+β).
For u≥2 the second term in (★) is nonnegative. We prove J≥0 in all its cases:
- e=0, ε=0: v²/(v+β)≥v−β. Hence J≥uv+α(v−β)−αβ(2P−1)≥uv−(2u+2v+1)/4. For u≥2,v≥1 this is positive (minimum u2,v1 gives 1/4).
- e=1, ε=1,v≥2: v(v−1)/(v+β)≥v−1−β. Hence J≥uv+α(v−1−β)−αβ(2P−1)≥uv−(2u+2v+1)/4>0.
- e=1, ε=1,v=1: directly J=u(β+1)−αβ(2P−1)≥u−(2u+3)/4=(2u−3)/4>0.
- e=1, ε=0,L=P−1,v≥2: α=1/P, αβ(2P−1)<2. Same bound on v(v−1)/(v+β) gives J≥u(v−1)+α(v−1−β)−αβ(2P−1)>u(v−1)−2≥0.
- e=1, ε=0,v=1: P=u+2≥4, L=P−1, α=1/P. Here J=β[(P−2)−(2P−1)/P]=β(P−4+1/P)>0.
Thus all u≥2.

## 4. Unsaturated u=1, v≥3, nonexceptional parity case

Here P≤v+2, Q≥v+4. In (★) the second term is −vPβ. It suffices J≥vβ P/Q. First consider e=0, or e=1 with ε=1, so ε=e. Replacing P by v+2 in the negative term gives lower bound. Multiplying J−vβ by V=v+β, explicit expansion in α yields respectively polynomials
    F0=1−(4v+5)α+(2v²+6v+7)α²−(2v+3)α³,
    F1=2−(5v+6)α+(2v²+6v+7)α²−(2v+3)α³.
Thus V(J−vβ)≥F_e. For both use E=2v²+4v+4 since α≤1, giving quadratic lower bound G0=1−(4v+5)α+Eα² or G1=2−(5v+6)α+Eα².

If α≥1/2, the quadratic vertices at (4v+5)/(2E),(5v+6)/(2E) are ≤1/2, so each lower bound ≥its value there. G0(1/2)=v²/2−v−1/2≥0, G1(1/2)=v(v−3)/2≥0. Hence J≥vβ.

If α<1/2, β>1/2. Completing the square gives G0≥−5/4 and G1≥−3/2: equivalently (4v+5)²≤9E and (5v+6)²≤14E, immediate quadratic inequalities. For v≥4,
    2vβ V/(v+4) ≥v²/(v+4)≥2>3/2.
For v=3 the exact quadratic minima are −153/136,−169/136, while v²/(v+4)=9/7>169/136. Therefore
    V(J−vβ+2vβ/(v+4)) >0,
and J≥vβ(v+2)/(v+4)≥vβ P/Q. This gives positive (★) everywhere in this case.

## 5. Unsaturated u=1, exceptional ε=0 but e=1, v≥3

Then L=P−1, α=1/P. Since e is parity of m−v=v(P−1)+L=(v+1)(P−1), e=1 forces v even and P even. Hence v≥4. Integrality H=Q/P forces Q multiple P, and Q>P⇒Q≥2P. It suffices J≥vβ/2. Here
    J=−β²+v(1+α)(v−1)/(v+β)
      ≥−1+v(v−1)/(v+1)=v−3+2/(v+1).
For v≥6 this exceeds v/2≥vβ/2. For v4, P≥3 even,P≤v+2=6 means only P4,P6. Exact substitution J−vβ/2 =333/304,559/1044 respectively, positive. This proves all exceptional v≥3.

## 6. Unsaturated u=1,v=2

C=4 and P=3 or4. α=(P−L)/P, Q integer multiple P/gcd(P,L), Q≥max(C+2,2C+2−P). All five cases listed with exact J and Z=QJ−vPβ+αβP from (★):
 P L    min Q      J       Z at min Q
 3 1       9       104/63    284/21
 3 2       9       14/9      32/3
 4 1       8       215/144   385/36
 4 2       6       23/20     39/10
 4 3       8       61/176    −109/44
Every J positive. For last case Q multiples4 and Z(16)=13/44>0, so all Q≥16. At Q8 or12 direct exact integer definitions in §1 give:
 Q  H  l   m  A B   Qu x  Pv y   T
 8  2  10 11  5 5    24    24   167/4
12  3  15 11  5 8    36    40   64
Both suffice. This finite arithmetic table covers all u1,v2, no tangent computation. Since v=C−2≥2 when u1, exhaustive.

## 7. Zero u: use actual slot pairing instead of strength (3)

u=0,v=C−1≥3, l=H. Every lowrow extra hub, all its P−1 sources need exactly v LL slots. Baseline lowcols may use LL-mode singleton at each of Q−1 incidences, ordinary-mode residual0; extra L lowcols all residual0. We need choose y*≥T singleton modes, with x*=0, actual LL cells capacities. Previous true mixed gates hold.

At EACH lowrow, group its total a0=(P−1)v slots into whole pairs (exclusive pairs from each source, then pair leftover singletons from distinct sources), at most one leftover singleton. Fill both slots of all L EXTRA lowcol cells first, possible a0≥(P−1)^2≥2(P−1)≥2L. Remaining a'=a0−2L slots choose consecutively on the cyclic list of 2n slots in n=Pv BASELINE lowcols, starting each successive lowrow at preceding ending position; paired slots of each cell adjacent and initial start at cell boundary. Since a'<n, no repeated cell slots within one row. If a' even every start/end boundary aligned, no half cells. If a' odd starts alternate boundary/mid-cell and precisely one half cell each row, matched by sole leftover singleton. Whole cells receive paired source assignments as above; no source more than one singleton.

The aggregate occupied slot totals over baseline cols thus lie in {2b,2b+1,2b+2} with at most one count 2b+1: the traversal begins at boundary zero and ends in a partial consecutive circuit, ending at at most one half cell. Remaining slot capacities s_j=2l minus these counts differ by at most2. Their total is
    Btotal = l[(P+1)v+2L].
At each baseline lowcol choose y_j≤min(Q−1,s_j) singleton source modes. Need sum of these integer maxima ≥T. Direct margins:
    Btotal−T=l[v+β+(Pv+L)/Q]>0,
    n(Q−1)−T=β[P(Q−1)(v−α)−α(P−1)Q]>0.
For second positivity use v≥3 and P(Q−1)≥(P−1)Q.

If Q−1 outside the open interval between min/max s_j, the sum min equals min(Btotal,n(Q−1)), done. Otherwise the two extremes differ by2, are even, Q−1 is their odd midpoint, so Q even and s_j∈{Q−2,Q−1,Q}. The truncation loss from min(Btotal,n(Q−1)) is exactly min(number of Q−2 columns, number of Q columns)≤n/2. In this ambiguous case also 2l≥Q−2, and
    Btotal−T ≥ l v ≥ (Q−2)v/2 ≥ Pv/2=n/2
since Q≥C+2≥P+2. Further
    n(Q−1)−T ≥ β[P(Q−1)(v−1)−(P−1)Q]
      = L[(Q−1)(v−2)+(Q/P−1)].
For v≥4 this is ≥(Q−1)(v−2)≥Pv/2. For v3, C4 and P=3 or4. If P3, Q−1≥5≥1.5P. If P4,Q≥8, Q−1≥7≥6. Remaining P4,Q6 (Q even) integrality H=Q(P−L)/P, 1≤L≤P−1, forces L=2,H=3; using L factor2 in the displayed bound gives at least 2(Q−1)=10≥n/2=6. Thus both margins≥n/2 in every ambiguous case, and total capped capacity≥T.

Allocate integer y*=ceil T among baseline lowcols with cap min(Q−1,s_j), possible by total integer sum≥T. At each such col put chosen y_j singleton modes into available LL slots arbitrarily (if one cell receives two, use two distinct source incidences); each of its Q−1 genuine sources supplies at most one. All row and col assignments actual as required. Extra lowcols need none. Hence prior conditional actual theorem applies.

## 8. Conclusion and dependencies

Sections 1–6 exhaust u>0, section7 u0. Every arithmetic inequality and finite parity case exact, no numerical search conclusion. Thus prior source AOP-LowDegree-Affine-SZero-Lower-ObservableMixedModes-WholeCellFlow.md (root independent PASS, exact cp0573/0582 plus low-P cp0539/0543/0544) proves all viable affine S0 lower for C≥4 low P. Together with earlier strict-S>0 and floor-sum C source gives the corresponding viable lower union. Upper positive-u separate and hidden baseline u>P−2 not claimed.