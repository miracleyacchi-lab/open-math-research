# Uniform near/far closure with smaller thresholds; exact two-endpoint Schur bound

## Status and scope

SQUARE-H2 only. Mathematical simplification of the retained grouped-collision proof, using its existing geometric pair detector, structured rank chart and normalized triple-overmark results. This is not an independent proof of those geometric inputs or a kernel-certified H2. No official submission, no deletion of existing schedules, no change to RECT-H2. The older proof route remains a backup.

Source pin a93cd2939dc1c575e9b523695df839badb195482. Exact sources:
- Friedland/Research/2026-12-09/even-grouped-closure/PROOF.md (372 arithmetic schedules).
- Friedland/Research/2026-12-09/odd-axis-complete-rank-strata/PROOF.md (508 arithmetic schedules, 11 literal exceptions).
- ResearchVerification/Friedland/SquareH2/EvenFixedAllocation.lean, EvenAnalyticClosure.lean (blob 2f58717da1f026db1be0ff199e3a97a0b7a36f25).
- ResearchVerification/Friedland/SquareH2/OddCountSchedule.lean, OddHeadScheduleIntegration.lean, OddFiniteIntegration.lean (blob b90b993e64a0e78ab2ea4ed2d735140904a74d46).
- ResearchVerification/Friedland/PairIncidenceArithmetic.lean, SquareH2/StructuredClosedBudget.lean, SquareH2/StructuredMinrankCover.lean (blob 5a593236af0be0d10679a1f9822681b2cbe9a94c).
- ResearchVerification/Friedland/TripleLowRankCover.lean (blob 0c3d4fb541ed089451ced929ecc1084ca99903c2).

## A. A single fixed allocation covers a>=32, m>=a, and a>=21, m>=2a

Use dimensions d_i=2 throughout for even a, and d_0=3 followed by 2 for odd a. Let b_i be cumulative first dimensions, r=ceil(am²/(a+2m-2)), L=2m-2, D=a+L, v=m²-r, sigma=rD-am²=rL-av. Then 0<=sigma<D. Set eps=(av) mod 2, so eps<=sigma and sigma=eps mod 2.

For an interior boundary of cumulative dimension b set N_b=floor(bv/L), S_b=bv-N_b L+eps, c_b=eps. Start N_0=S_0=c_0=0; finish N_a=r,S_a=0,c_a=sigma. All interior b have the parity of a, so the S_b are even and in [0,L]. The number of marks in block i is k_i=N_b-N_prev. Every block satisfies the exact transfer identity d_i v-k_i L+S_prev=S_b+c_prev-c_b<=S_b. Total marks=r. The outgoing groups carry exactly S_b; their labels are in the next block. With maximum group size G=4 use size 4 groups for each multiple of 12, with residual carry 0,2,4,6,8,10 packed by (), (2), (2,2), (3), (2,3), (2,2,3). Then B=sum group sizes <= S/3+11/3 <=2m/3+3. With G=5 use size 5 for multiples of 20 and the same residual groups for 0..10, and (4), (2,4), (2,2,4), (3,4) for 12,14,16,18. Then B<=S/4+9/2<=m/2+4. All groups have actual sizes <=G; S=0 uses no outgoing group.

Write f=v/(m-1). For every pair k, including the terminal pair, f-1<k<f+3: interior differences of floors have error <1, and the terminal extra is sigma/L plus the preceding fractional part <3 because a<=m and a/L<=1. For the first triple, k0=floor(3f/2). The ceiling gives
2m²/D-1/(m-1)<f<=2m²/D.
For m>=a>=21, f>2m/3 (since 2m²/(3m-2)-2m/3>4/9), and when m>=2a, f>4m/5 (use D<=(5/2)m-2). For a pair, u=m-k satisfies
(a-2)m/D-3<u<(r-1)/(m-1)<am²/[D(m-1)]=(a-2)m/D+m/(m-1).
In particular u<=a/2 by integrality (the last upper bound is <a/2+1/(m-1)); u>0. At a>=32, u>(a-2)/3-3>=7. At m>=2a and a>=21, u>2(a-2)/5-3>=4.6. For a>=32,m<=5a/4, monotonicity of s/(a-2+2s) gives u<5a(a-2)/(14a-8)+a/(a-1)<=5a/14+1, since 100a/[14(14a-8)]>=25/49>1/(a-1). For a>=32,m<2a, similarly u<2a(a-2)/(5a-2)+a/(a-1)<=2a/5+1, using 16a/[5(5a-2)]>=16/25>1/(a-1).

If m>=2a,a>=21 choose G=4 and H=6 for pairs. Otherwise, in the region a>=32,a<=m<2a choose G=5 and H=8. In the far region k>4m/5-1>2m/3+3 for every pair, and in the near region k>2m/3-1>m/2+4. Hence outgoing groups fit inside the next own labels; all B<=m. Also H<=min(k,2u) and k-H>=2G-1, using the preceding lower bounds on k,u. All pairs have 2<=k<m. For odd a, m<=k0 and 2k0<=3m-2 follow from f>2m/3 and 3(m-f)>=3(a-2)m/D>=a-2.

For a pair let r0=r-B,E=r0-k=r-B-m+u. It is sufficient by the retained scalar and structured minrank gates to prove
E >= (u+G)^2-G,
E >= H(m+u)-3H²/4.
Here H is even. The exact expressions on the left minus the right are
r-B-m-u²-(2G-1)u-G²+G,
r-B-(H+1)m-(H-1)u+3H²/4.
This retains the positive u term in E instead of weakening k<=m. In the near region use r>=am/3+2a/9, since m²/(3m-2)>=m/3+2/9. In the far region use r>=2am/5. Substitute the preceding B and u upper bounds. All coefficients of m being bounded below are positive in the indicated ranges. The resulting lower-bound polynomials, expanded in x=a-A>=0, are:

| Region | A | scalar gate lower bound | structured gate lower bound |
|---|---:|---|---|
| near, m<=5a/4 |32|121*x²/588+3512*x/441+4462/441|x²/3+86*x/9+13/9|
| near, m>=5a/4 |32|77*x²/300+18673*x/1800+7906/225|5*x²/12+4397*x/360+53/45|
| far, m>=2a |21|11*x²/20+244*x/15+1681/20|4*x²/5+473*x/30+23/10|

Every bound is strictly positive. This discharges the pair gates for every block without any search.

For the odd triple, exclude contractions of rank <=H0=2G using the EXISTING stronger 3(r0-m) gate, not the earlier conservative 2(r0-m) gate. Indeed r0>= (2a/5-2/3)m-3 in the far case and r0>=(a/3-1/2)m+2a/9-4 in the near case. Both imply r0>=4m-4, r0>=3m+2, and r0>=k0. For H0=8 the retained D3 bound is 18m-82 (m>=11); 3(r0-m)>=(6a/5-5)m-9>=20.2m-9>18m-82. For H0=10 it is 22m-122 (m>=13); 3(r0-m)>=(a-9/2)m+2a/3-12>22m-122. The required H0<m holds. Thus the normalized overmark head gate and all pair gates are satisfied. The retained grouped-collision geometry gives BoundedSquare at exactly r points and the original grid bound, not a relaxed rank assertion. For odd a this explicitly depends on the retained normalized overmark theorem and its geometric integration.

Hence the two regions in the title are covered uniformly, without finite tables. For even a=32,34,36,38 the 140 near formats formerly using finite schedules are unnecessary; for odd a=33,35,37 the 105 near formats are unnecessary. For odd a=21,23,25 there are respectively 38,46,56 anchors with m>=2a, totaling 140 more previously finite schedules; none is one of the 11 literal exceptions. The union removes 385 of 880 finite arithmetic schedules from the *mathematical dependency* (372->232 even, 508->263 odd); the stored source modules have not been removed. These counts do not measure Lean RAM or full proof size.

## B. Exact constant-size formula for the remaining structured rank gate

The old exactCost quantifies over four natural ranks c,x,y,z with c+x+y+z<=H, c<=k, c=0 if G=1, x,y<=min(k-c,u), z<=min(u-x,u-y). Assume G>=1 and H<=k+u=m, as in the actual pair gate. Put n=k-c, t=x+y+z, w=x+y. The old integer Schur chart cost is
(2G-1)c+2cu+R(n,u,x,y,z),
where R=nw+2ut-t²+w(t-w)+xy.

For fixed c,t, set w*=min(t,2n). Feasibility implies t<=min(n+u,2u), since x+z<=u,y<=n and (x+z)+(y+z)<=2u. For a given w, xy<=floor(w²/4). The residual cost is at most 2ut-t²+(n+t)w-ceil(3w²/4). This is maximal at w*: for real w<=w*, the unrounded expression increases because n+t-3w*/2>=0. Flooring preserves order. This value is achievable by x=floor(w*/2), y=ceil(w*/2), z=t-w*: if w*=t then z=0 and x,y<=min(n,u); if w*=2n<t then x=y=n and z<=u-n. Thus the exact maximum of R is
L(n,u,t)=t(n+2u)-ceil(3t²/4) if t<=2n,
and L(n,u,t)=2(n+u)t-t²-n² if t>=2n.
Both pieces are increasing (nondecreasing) up to t<=min(n+u,2u); they agree at t=2n. Indeed the first derivative n+2u-3t/2>=0 for t<=min(2n,2u), the second 2(n+u-t)>=0. Thus for fixed c choose t_c=min(H-c,2u), which also satisfies t_c<=n+u since H<=k+u.

Define F(c)=(2G-1)c+2cu+L(k-c,u,t_c). For G=1 the only allowed c is zero. For G>1 set l=max(0,H-2u), r=min(k,H). Since H<=k+u, 0<=l<=r and H-2u<=2k-H. On c<=H-2u, F(c)=(2G-1)c+2uk+u² increases with c. On H-2u<=c<=2k-H, F(c) is the floor of the convex quadratic
H(k+2u)-3H²/4 + (2G-1-k+H/2)c+c²/4.
On c>=max(H-2u,2k-H), F(c)=(2G-1)c+2(k+u)H-H²-k² increases with c. The formulas agree at the breakpoints (after flooring). The convex middle part takes its maximum at one of its interval endpoints; any endpoint at 2k-H within the interval is dominated by the increasing last part at r. Any c below l is dominated by l. If H-2u<0 or 2k-H<0, the corresponding empty portions are simply omitted. Therefore
max exactCost expression = F(0) if G=1,
                            max(F(l),F(r)) if G>1.
This equality is for the precise finite chart-cost bound in the existing proof, not an assertion that the actual geometric locus has exactly this dimension. It replaces four nested rank quantifiers by at most two direct formula evaluations, with no additional hypothesis beyond H<=m and G>=1 already required.

## C. Verification and implementation status

Independent Python exact integer regression executed in the working container:
- 105,456 tuples (k,u in 0..25, G in 1..6, H in 0..k+u) matched the old optimized-z enumeration.
- 7,986 tuples (k,u in 0..10, same G,H ranges) matched full four-rank enumeration including every z.
- 20,964 distinct (a,m) in a=21..120, m from a (a>=32) or 2a (a<32) to 4a passed all new fixed group/mark gates.
- All 385 specifically replaced finite formats passed the exact fixed allocation checks (140 far odd, 105 near odd, 140 near even). This is regression, not the reason the unbounded statements hold.

The reference Python script is supplied. ClosedSchurCore.lean contains isolated arithmetic source candidates for the generalized residual bound and two-endpoint convex comparison; UniformBounds.lean contains the six analytic polynomial inequalities. These candidates have not been Lean-compiled. Remaining implementation: wire the exact closed bound into exactCost (prove the saturation and endpoint case split), integrate uniform even/odd fixed allocation and normalized overmark, then verify exact H2 under the official rules. No added axiom, no claimed official submission.