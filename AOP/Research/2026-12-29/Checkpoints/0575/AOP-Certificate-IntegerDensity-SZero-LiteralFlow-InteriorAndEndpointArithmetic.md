# S=0 capacity-flow feasibility: every interior quotient u,v≥1; additional endpoint ranges

Consumes independently reviewed actual S0 LL-flow lower theorem exactly. Parameters C≥2,P,Q≥C+1, HP+LQ=PQ, l=Qu+H,m=Pv+L, u+v=C−1. Set α=H/Q, β=L/P=1−α, U=u+α,V=v+β; all strictly positive. All proofs below exact rational inequalities, no computational rank scans.

## 1. Full interior u,v≥1

Choose x=ceil(βl), y=ceil(αm). Since l≥Q,m≥P, βl≤l−H=Qu and αm≤m−L=Pv, hence integer mode bounds. Private capacity (P−1)x+(Q−1)y≥T immediate. Total LL capacity margin:
 initial spare B=2lm−(P−1)v l−(Q−1)u m=l(v+L)+m(u+H),
 B−T=l(v+β)+m(u+α) > P+Q
because u,v≥1,l>Q,m>P. Integer rounding extra≤T+P+Q−2, so total flow cut holds.

For row demand a0=(P−1)v,a1=a0+P−1; col demands b0=(Q−1)u,b1=b0+Q−1. Since v≥1, a1<2m; u≥1,b1<2l. Define c0=2l−b0,c1=2l−b1>0, c0>c1. For subset of k rows, maximal demand k a0+min(k,x)(P−1). Available col capacity sum R(k)=(m−y)min(2k,c0)+y min(2k,c1), concave in k. Demand linear on [0,x],[x,l]; hence it is enough to check k=0,x,l (difference concave on each interval). k=0 trivial,k=l total above.

At k=x if 2x≤c1, bound a1<2m. If 2x≥c0, capacity equal total, already sufficient. Otherwise need F=x(2m−a1)−y(2x−c1)≥0. Rounding x≤βl+1 gives
  2x−c1 ≤ (Q−1)(u+1)−2αl+2
          =Q z−(u−1) ≤Q z,
  z=u+1−2αU.
Here z>0. With x≥βl,y≤αm+1 and
  2m−a1=P(v−1+2β)+(v+1),
obtain
 F/Q ≥ P F0 + βU(v+1)−z,
 F0=βU(v−1+2β)−αV z.
Last term βU(v+1)−z≥2βU−z=2U−u−1=u+2α−1≥0. It remains F0>0. Its coefficient in v is
  U(β+2α²)−α(u+1)
   =u(1−2α+2α²)+α²(2α−1)>0
because positive first ≥1/2, negative possible second >−1/4. Set v=1. The resulting F0=2β²U−α(1+β)z is affine increasing in u: coefficient is 2β²−α(1+β)(1−2α)>0. If α≥1/2 clear; otherwise 2β²≥1/2 and α(1+β)(1−2α)≤2α(1−2α)≤1/4. Therefore evaluate u=v=1:
 F0=2[1−3α+3α²−α²β²]
    =2[1−3αβ−(αβ)^2]≥3/8,
using αβ≤1/4. This proves cut at x and all cuts. The independently reviewed actual theorem now yields literal LOWER and all lower ranks at EVERY S0 with u,v≥1 and fixed high P,Q.

## 2. Endpoint u=0, v=C−1≥2, large H

Suppose Q−1≤2H, equivalently α≥(Q−1)/(2Q). Choose x=0,y=ceil(T/(Q−1)). Then col LL-mode b1=Q−1≤2l and b0=0. Mode cap y≤Pv follows
 (Q−1)Pv−T = β[(Q−1)P(v−α)−αQ(P−1)]>0:
 v≥2, α≤1−1/Q, bracket≥(Q−1)[P/Q+1]>0. Total spare B−T=α(P+Q)(v+β)>Q−1 by gate α and v≥2. Rounding y adds< Q−1, so total capacity. All row demands constant (x=0), R(k) concave, hence endpoints 0,l suffice for every cut. Thus actual theorem gives lower closure at this endpoint. Transpose gives v=0,u≥2, P−1≤2L.

For C=2 endpoints note physical core w=3 means W=(2,3),M6 or W=(2,2,2),M8 (or one factor4, excluded true ≥2). P,Q≥3 and S0 requires gcd(P,Q)≥2. Thus M6 only P=Q=3; M8 only P=Q=4 (3,5 coprime). At u=0,v=1 the same mode theorem applies:
- P=Q=3,H=1,L=2, l=1,m=5: x0,y3. T=14/3, private cap6, row demand2, col total6, margin 2lm=10; each b1=2. Constant row demand proves all cuts.
- P=Q=4,H=L=2,l=2,m=6: x0,y4, T12, row total6, col total12, margin2lm=24, b1=3≤4. Same.
Transpose these. Other endpoint S0 parameters not asserted closed:
u=0,v≥2 and 2H<Q−1 (mirror), or C=2,u0,v1 with (P,H)=(3,2),(4,1),(4,3) and transposes.
No upper or low-degree inference.
