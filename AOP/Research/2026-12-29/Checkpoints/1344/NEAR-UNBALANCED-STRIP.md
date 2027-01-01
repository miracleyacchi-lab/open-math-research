# Broad near-unbalanced strip for two binary factors: both actual critical ranks
2027-01-02 JST. Exact new general family, covers all gaps g from unbalanced boundary up to order sqrt b, not just isolated aspect surfaces. Consumes actual m-owner/m−1-axis mixed block theorem (ordinary labels intrinsic relabeling) and H2 finite-epsilon completion. Peer review pending.

Theorem: integers g>=1, write g=4u+j, u>=0, 0<=j<=3; assume b>=50(u+2)^2. Set c=3b-1-g. Then every secant of vector format (2,2,b,c) has expected dimension.

Affine tangent width S=b+c+1=4b-g, ambient N=4bc. Compute
 N/S = c + 3g/4 - g(g+4)/(4(4b-g)).
By b>=50(u+2)^2, 0<g(g+4)/(4(4b-g))<1/4 (since g(g+4)<4b-g). Thus actual lower R_-=3b-u-2 and upper R_+=3b-u-1 (none perfect). Let δ_-=R_--c=3u+j-1>=0 and δ_+=R_+-c=3u+j. For lower/upper respectively split into source populations b+a,b+e with a+e=R-2b; all chosen a,e nonnegative <b, and b+a,b+e<=min(c,2b) by the stated large b. Directional target quotient row r=b-e, last K=c-b-e, source population t=b+a, each source augmented owner has s=a+1. Always t-K=R-c=δ. Let H=r-a=b-a-e. Mixed block theorem achieves min(ms,(m-1)r) for any 2<=m<=r if H>=2; ordinary intrinsic relabeling ensures no global coordinate/star owner-count restriction. Singleton independent if s<=r. For H=1 ordinary singleton fills quotient row (s=r) by earlier group theorem.

## Actual lower (all j)
Use balanced split a=floor((b-u-2)/2), e=ceil, or reverse. Thus H=u+2, s=r-u-1, and
 r <= (b+u+3)/2,
 t >= (3b-u-3)/2.
Choose integer m=ceil(r/(u+1)); m>=2, m<=r, and ms<=(m-1)r. Assign δ_- mixed blocks each m owners over m-1 literal last axes, every remaining source owner singleton. All used if δ_- m<=t; verify below. Total axes t-δ_-=K. Actual per-block independence and same unrestricted physical rank-open intersection yield simultaneous full augmented independence. Independent actual source last lifts because all K axes used, t<=c. Repeat reverse. Then full split kernel consists exactly of actual own-core kernels and literal cross derivative injective; finite Schur proves lower.

Arithmetic: δ_-<=3u+2, m<=(b+u+3)/(2(u+1))+1=(b+3u+5)/(2(u+1)). Suffices
 (3u+2)(b+3u+5) <= (3b-u-3)(u+1).
Difference RHS-LHS = b - [(3u+2)(3u+5)+(u+3)(u+1)] = b-(10u^2+25u+13)>0 by b>=50(u+2)^2.

## Upper, u=0
H=1 so s=r, each source owner singleton fills actual row quotient. t-K=δ_+>=1. Use K owner labels singly, assign remaining source labels arbitrarily to existing last axes; independent actual last lifts. Both directions full augmented span.

## Upper, u>=1 and j>=1
Use balanced split a=floor((b-u-1)/2), e=ceil, or reverse. H=u+1>=2, s=r-u, r>=(b+u)/2. Choose m=floor(r/u)>=2, m<=r, so ms>=(m-1)r. In each directional target partition K last axes into groups of m-1 and possible last smaller l>=1, give m owners per full group and l+1 owners per smaller group. Each block is full rank because j' s >= (j'-1)r for any 2<=j'<=m. Need at most K+ceil(K/(m-1)) owners. Bound m-1 >= (b-3u)/(2u) and K<=t<=3b/2, so
 K/(m-1) <= 3bu/(b-3u) = 3u+9u^2/(b-3u) <= 3u+1
by b>=50(u+2)^2. Thus ceil<=3u+1<=δ_+=t-K. Assign unused owner labels arbitrary existing axes; independent source last lifts. Both directions full augmented rank.

## Upper, u>=1,j=0 (exact integer split, no rounding gap)
Choose target row dimensions r1+r2=b+u+1. Write b+u+1=u M+v0,0<=v0<u. Set r_lo=u floor(M/2), r_hi=u ceil(M/2)+v0. Then r_lo<=r_hi, their difference D either v0 or u+v0, thus D<=2u-1. Define a=b-r_lo, e=b-r_hi (or swapped), so a+e=b-u-1 as required. Both row dimensions are positive and <b and source populations valid under large b; difference from center <=u. In direction with row r, put m=floor(r/u), v=r-u m. As above H=u+1, s=r-u, choose maximal full mixed groups m−1 axes and possibly smaller final group. Need K<=δ_+(m-1)=3u(m-1)=3r-3v-3u. Here K=b+r−1−4u. Equivalent
 b<=2r+u+1−3v.
For r_lo, v=0 and RHS-b=2u+2-D>=3. For r_hi,v=v0 and RHS-b=2u+2+D-3v0>=2u+2-2v0>0. Therefore exact gate in both directions! Same assignment and complete actual augmented span.

In every upper case, use actual derivative images of core kernels to span full true split cokernel regardless extra split relations. Finite Schur yields upper full ambient rank. Subset/append ordinary owner blocks and Terracini give all ranks.

This covers **all** g>=1 with b>=50(floor(g/4)+2)^2, a broad strip approaching unbalanced boundary from below including variable growing g up to sqrt b. Complements earlier near-square strip d=c-b small. The true central aspect region between strips still open, no universal AOP claim or Lean. Dependencies in same directory MIXED-LAST-COMMON-INTERSECTION.md SHA b92e4443ccb62cc033503d64f4115b91c107e1ba73b9761510bcb57d0a7b43f7, OWNER-RELABEL-INTRINSIC.md SHA dec883bd441f2b5f2a5401a18f16c3cff3279b40dfa910986e1030ddf23b7480, MIXED-LAST-UNBOUNDED-BLOCK.md SHA ddcc70261697d64c406495d4a52344854f0f69ad39b2b9e41d190afa61334c5c, MIXED-H2-ODD-FINITE-EPS.md SHA f71e49582d5796f006e92619c4485503a3d740b458d1655227104eeb9e5d9cce.
