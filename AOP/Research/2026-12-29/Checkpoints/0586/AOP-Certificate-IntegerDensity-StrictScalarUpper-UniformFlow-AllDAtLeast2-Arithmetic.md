# Strict scalar upper LL-flow arithmetic: uniform capacities, all D≥2 except one small physical endpoint

Consumes independently reviewed generalized strict-upper bidirectional LL flow. Write A=Q−H, B=P−L, t=min(u,D,A), s=min(v,D,B). For u≥1, t_R0=t−1 identically; t_R1=t. Thus BOTH baseline and extra lowrow total capacity are the SAME a=(P−1)(v+t). If u=0 only extras, same formula. Similarly uniform b=(Q−1)(u+s) for every lowcol. Hence rectangle Hall reduces exactly to
   F=l a + m b −2lm≥0
because for 0≤i≤l,0≤j≤m the bilinear function i a+j b−2ij has minimum at a corner of the full rectangle; other three corner values nonnegative. This is one integer inequality, no numerical rank. Let α=H/Q, β=L/P, U=u+α,V=v+β; α+β<1 because D>0. Divide F/(PQ):
   E=U[t−β−(v+t)/P] + V[s−α−(u+s)/Q].
We prove F≥0 in all following cases.

## 1. Interior u,v≥1, D≥2

Set K=u+v+2=C+1≤P,Q. If u=v=1 (then C3), t=s=1, E≥(1+α)(1/2−β)+(1+β)(1/2−α)
 =1−(α+β)/2−2αβ≥1−(α+β)/2−(α+β)^2/2>0. No D gate needed there.

If A=1, then α=1−1/Q, β<1/Q and P>Q (L≥1). Consequently B=P−L>P(1−1/Q)>Q−1≥v+1, so a=(P−1)(v+1)≥m. If v≥2, s≥2 since D≥2 and B large; b≥l individually because (Q−1)(u+2)−(Qu+H)≥Q−u−1>0. If v=1,u≥2, t=s=1, E=U(1−β−2/P)−V u/Q > u(1−3/Q)−u(1+1/Q)/Q =u(1−4/Q−1/Q²)>0 as Q≥u+3≥5. (The u=v1 case already done.) B=1 symmetric.

Now A,B≥2. If u,v≥2, t,s≥2 since D≥2; a/m≥1 and b/l≥1 individually: P(2−β)>P≥v+2, Q(2−α)>Q≥u+2. If u≥2,v=1, take t≥2,s=1, increasing t only improves E because coefficient 1−1/P>0. Then
 E≥U(1+α−3/K)+V(2/K−α)=U(u/K+α)+V(2/K−α),
using β<1−α. If second term nonnegative done. Otherwise V<2−α, so
 E≥(u+α)(u/K+α)+(2−α)(2/K−α)
  =[u²+4+α(u−2)]/K + α(u−2+2α)>0.
Transpose v≥2,u1. This exhausts every interior D≥2.

## 2. Endpoint u=0,v=C−1≥2, D≥2

t0, a=(P−1)v, b=(Q−1)s. Need m b≥H[2m−a]=H[m+v+L], whose right divided m is ≤2H. If s≥2, b≥2(Q−1)≥2H, done. If s1 under v,D≥2 forces B=1 (L=P−1), then α<1/P gives H<Q/P≤Q/3 and 2H≤Q−1 (Q≥4), hence b=Q−1 suffices. Mirror. Also for D1 endpoints if 2H≤Q−1, same argument s1; large H genuinely residual.

## 3. C=2 literal physical core arithmetic

W=(2,3) M6 or (2,2,2) M8, since true ≥2 factors. u+v=1. P,Q≥3; up to transpose P=Q3, P=Q4, P3,Q5. If P=Q3 or4, literal equality P(a−b)=l−m implies P divides H−L (0<H,L<P), hence H=L. D>0 gives H=L1 in both (P4,H2 D0 not upper). For either u0v1 or mirror, F positive (2 for P3; 8 for P4). For P3,Q5, D=15−3H−5L>0 restricts L1,H1/2/3 respectively D7/4/1, or L2,H1 D2. In case u0,v1 the capacity F= m·4+H·2−2Hm with m=3+L. It is nonnegative except L1,H3,D1 (F−2). In case u1,v0, l=5+H,m=L,F=2l+4L−2lL, nonnegative for L1, but L2,H1,D2 gives F−4. Transpose all. Thus all D≥2 C2 cases except the single W222 physical family P3,Q5,H1,L2,u1,v0 (and transpose) covered. No individual tangent rank scan. No claim for D1 negative F interior or endpoints; true residual persists. Previous conditional flow still covers any exact D1 F≥0.
