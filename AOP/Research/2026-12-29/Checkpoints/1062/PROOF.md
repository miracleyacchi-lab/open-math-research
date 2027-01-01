# Perfect binary block central full set is lattice-convex: at most two isolated high types

2027-01-01 JST. Arithmetic simplification of exact ALL-binary perfect local full classification source d351d71db0fd8f3085f391536888eb3471963b7595aecdf1169b43e922cbb6c8, using actual CP0883 exact rank branches. Preserves complete exact supported perfect allocation (not generic rank necessity). No nonperfect 3D normality or tensor computations.

Let global chosen primary C split into true binary blocks as prior proof, core dims a,b>=2, n=t+w, H=ab−n>0,G=a+b−2. One binary block has own counts s,x,y nonnegative, s<=t (then split-axis aux U=n−s>=0), row/col owner m=s+y,p=s+x, and true raw perfect
    Gs+a x+b y=2H, equivalently a p+b m−2s=2H.
Call *central* block if m<=a,p<=b. Let T be the set of CENTRAL integer triples satisfying perfect load whose actual binary marked rank is full, exactly classified in previous source: all central m,p !=1 full; singleton full conditions; few-owner cases. Then
    conv(T)∩Z³=T.
So the union of central full branches can safely be treated as ONE integer hull in the true affine rank2 lattice. Previous proof correctly separated all categories; this stronger property specific to CENTRAL perfect set eliminates unnecessary category multiplicities. High pure points not included (convexifying both can create defective points, as noted below).

## Proof that no central defective integer triple lies in the hull

All convex combinations preserve original central linear bounds, nonnegative s,x,y, s<=t, and affine perfect load. So any integer point in this hull not in T would have to be central actual-defective according to exact source. We exclude every such case. Convex decomposition uses only positive weights on actual full T points.

1. Singleton m=1,p>=2 with s=0: defective iff a p<b. Then 2H=a p+b<2b. Any hypothetical convex combination averaging s=0 uses only s=0 points (nonnegative s). At these points m>=2 impossible because b m>=2b>2H, p>=0. At m=1 and s=0 plane fixes UNIQUE p, precisely defective singleton, unavailable in T. Thus only m=0 could contribute, impossible average m=1. 

2. Singleton m=1,p>=2 with s=1: defective iff a p<b+2(a−1), equivalent 2H=a p+b−2<2(a+b−2)=2G, i.e. H<G. Hypothetical convex combination has y=m−s=0, hence every contributing point has y=0 by nonnegativity. Plane Gs+a x=2H on that face implies s>=2 impossible because 2G>2H. Thus all contributing s<=1. Averaging s=1 forces s=1 throughout; then m=s=1, and x fixed uniquely by plane, same defective point unavailable. 

Symmetric singleton p=1,m>=2 cases identical exchanging physical a,b and x,y.

3. Few-owner defect s=1,m=p=1: x=y=0 forces every contributor x=y=0, then perfect plane Gs=2H fixes s uniquely (G>0), so no distinct contributor and defective point unavailable.

4. Few-owner defect s=0,m=1,p=0: nonnegative p and s force every contributor p=s=0, plane b m=2H fixes unique m, same defect. Symmetric m=0,p=1.

5. Few-owner defect s=0,m=p=1,a!=b: again all contributing s=0, plane a p+b m=a+b. A point with m=1 here uniquely p=1, defective unavailable. To average m=1 across integer points, need both m=0 and m>=2. At m=0 integer p=(a+b)/a requires a|b. At m>=2 and p>=0 require 2b<=a+b hence b<=a. Together a|b and b<=a force a=b, contradict defect. Thus no such convex combination.

No other CENTRAL defects by actual formula. Hence every integer point in central-full hull is truly full. Empty set trivial. This proof uses only exact local perfect branches; not a general convex rank locus assertion.

## Exact aggregate consumer simpler than previous 11 categories

Let Q=conv(T) for central full block types, viewed in primitive affine plane coords (basis from earlier perfect affine lattice theorem). Construct Q by union of exact CENTRAL category endpoints per s as preceding all-branch proof (at most finitely many linear intervals per s). By lemma Q∩affine integer lattice exactly true central full T, so 2D lattice normality applies ONCE to Q, no need separate singleton categories.

Actual HIGH-owner full perfect types outside central:
- m>a: full only p=0 (hence s=x=0), m=2H/b fixed by load, and m∈[a+1,2a−2] or m=2a. If integer and condition holds, one actual pure type (0,0,m); else absent.
- p>b: symmetric one actual type (0,p,0) with p=2H/a and valid high ranges.
Both cannot high in one block by raw perfect. Thus at most TWO special points total. They are not hulling with central points because such convexification may create false full candidates: e.g. a=b=4,H=12, pure high m6,p0,s0 full and central m4,p2,s0 full, midpoint m5,p1,s0 actual defective (s+x/y notation equivalent).

For M actual binary blocks needed (after possible unit-slot choice), choose nonnegative integer multiplicities h_1,h_2 of any available special high points, force0 if absent, k=M−h_1−h_2>=0. Subtract their literal count triples from required aggregate z. If k=0 require residual zero; if k>0 require nonempty central Q and residual aggregate belongs to k Q (common affine translate, exact integer coords after subtracting k p0). By 2D IDP, this iff k actual central full block types sum to residual. Thus entire actual binary perfect supported allocation reduces to **only two bounded integer multiplicity variables** with scaled central hull membership linear inequalities; no 11-category ILP needed. In many cases H<=ab/2 means both high types impossible, so immediate central-hull membership only. Odd c optional exact unit slot pure A/B or singleton ordinary unchanged. This precisely preserves ALL true binary perfect-supported certificates, and original true parent generic full only if this supported witness passes (could hold otherwise via different method). Inverse t>0, all aux divisible t gives ordinary all ranks as established. No general AOP or nonperfect claim, no duplicate rank computation.

