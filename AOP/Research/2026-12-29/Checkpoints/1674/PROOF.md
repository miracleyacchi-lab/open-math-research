# Actual nonperfect near-rational direct q-slab theorem, arbitrary q and minimum

2027-01-02 JST. Mathematical proof, pending independent audit. This uses actual marked slot ranks, not an assumed arbitrary generic marked oracle. No tensor-rank computations or finite scans. Distinct from the perfect nonuniform-row/parity transport results.

## 1. Direct q-slab near-rational lemma

Let actual dimensions be (d,A,B,C), d,A,B,C>=2. Put P=dAB, G=d+A+B-3, S=G+C. Let q>=2 divide C and assume C/q>=2. Suppose p is a positive integer and 0<|Delta|<=1 where Delta=P-S p/q, with p>=2. The true expected critical real rank is r*=CP/S=Cp/q+C Delta/S. Because C<S, this lies strictly within one of the intervals adjacent to the integer z=Cp/q. 

If Delta>0, n_L=z, n_U=z+1. Decompose the same actual last factor into C/q distinct coordinate q-subspaces. At the lower endpoint put p ordinary owners in each slab; at upper put p+1 in one slab and p in all others. If Delta<0, n_L=z-1, n_U=z; lower has one p-1 and others p, upper all p. Counts always sum to their intended n and actual auxiliary counts n-t are nonnegative by C/q>=2, p>=2.

At rank n and a slab with t owners the true local problem is (q,d,A,B;t ordinary,u=n-t auxiliary along q), with each auxiliary being the actual projection of a foreign ordinary owner onto the radial d,A,B product. Indeed the foreign owner's last-axis tangent arm spans q times its fixed actual product in this slab, all other foreign arms project to zero. The full parent span is the direct sum of these local spans. Its local raw signed room is
  qP-[t(q+G)+q(n-t)] = q(P-n)-Gt.
For Delta>0 the lower uniform rooms are q Delta>0; at upper the regular rooms q(Delta-1)<=0, and the exceptional room q(Delta-1)-G<0. For Delta<0 upper uniform rooms q Delta<0; at lower regular rooms q(Delta+1)>=0 and the exceptional room q(Delta+1)+G>0.
If each actual local marked type occurring at the two endpoints has expected affine rank, all lower rooms are nonnegative and all upper rooms nonpositive. Those local rank conditions hold simultaneously: for any particular slab the true local generic data are its independent own q-direction labels and the independent actual d,A,B factors of ALL ordinary owners, including foreign ones. The corresponding nonempty rank-open pulls back under a surjective coordinate projection of the original irreducible parameter chart. The finite intersection of these opens is nonempty for each endpoint separately. Summing the local ranks gives n_L S and CP respectively. Deleting ordinary owners from a linearly independent full lower tangent span proves every smaller rank independent, and adding owners to an upper full span proves every larger rank full. Thus every ordinary rank has expected affine rank.

## 2. A family with arbitrary local denominator q and unbounded actual minimum

Take arbitrary integers q>=2, l>=2, d=q l^2 and N>=2d with N=2 (mod q). Put A=B=N and C=(q l-2)N-d+4. Then C divisible by q, C>=3N/2+4>=N, C/q>=2, d<=N, hence actual sorted format (d,N,N,C). We have
  P=d N^2, G=d+2N-3, S=G+C=q l N+1,
  p=q l N-1, Delta=P-S p/q=1/q.
In particular p>=2, and r* is strictly nonintegral. Section 1 applies after checking its two local owner counts p,p+1. 

Use the actual four-factor one-d marked oracle in PROOF SHA eaac49b73077945d23341d76b84d73b48d101f43c979b2af0a975e719cbee4dd and its arbitrary-q extension ARBITRARY-Q-ADDENDUM SHA 2b5b3cef8627dcbf1d370e3e8adc9dde18e0fca2ce79eb480cb52045607e7ed8 §3. Precisely, D=q+2N-3, g=gcd(D,q), m=q/g, L=q; if
  L+m-1<=t/d<= U-m+1,
  U=min(N,N-2q+1,floor((qN^2-t)/D)),
and g=1 then each actual (q,d,N,N;t,u) rank is expected for ALL u. This is proved by actual d-singleton physical splitting, integer residue allocations and the actual (q,N,N;v,all-u) dual-cluster strip theorem, not by arbitrary generic normal spaces. 
Here D=1 (mod q), so g=1,m=q. For t=p,p+1 the average z_t=t/d lies in [N/l-1/d,N/l], hence >=2q l-1/d>=2q-1. Since N(1-1/l)>=N/2>=q l^2>=4q, both N and N-2q+1 are at least z_t+q-1.
For the raw cap it suffices to use the larger t=p+1 and W=qN(N-l)/(q+2N-3). If q>=3, D<=3N, so W>=q(N-l)/3>=N-l. This bound is integral and N-l>=N/l+q-1 since N(1-1/l)>=q l^2 and q l^2-l>=q-1. If q=2 then W=N-(2l-1)N/(2N-1)>=N-2l+1. This bound is integral and N-2l+1>=N/l+1 since N>=4l^2 and N(1-1/l)>=2l. Consequently floor W>=z_t+q-1 in both cases. All literal local guards hold.
The lower uniform slabs have room +1. Upper regular slabs have room 1-q<=0 and the exceptional slab 1-q-G<0. By §1 every ordinary rank of (d,N,N,C) is expected, for all these arbitrary integers. Unlike the perfect families, this is genuinely nonperfect. No whole prescribed-format assertion follows.

## 3. Additional fixed-minimum-9 nonperfect family at room Delta=1

For every integer a>=3 take actual sorted dimensions d=9, A=B=3a+1, C=12a. Then q=2, P=9(3a+1)^2, S=18a+8, p=9a+2 and Delta=P-S p/2=1. Thus r*=z+C/S, z=6ap, nonintegral. Use the original exact one-d q2 oracle (same SHA above), whose upper cap omits B-2q+1 because true binary local CP0883 is available for all v<=min(A,B). D=6a+1 is odd; t=p,p+1 have z_t=a+2/9,a+1/3 respectively, lower bound 3, and U>=min(A,3a-1)=3a-1 (the exact raw numerator for t=p+1 is 18a^2+3a-1=3a D-1). Hence z_t<=U-1. Every actual binary slab t type has all-u expected rank. The lower rooms are +2, upper regular 0 and exceptional -G, so §1 applies. This family and §2 are direct actual all-rank theorems; neither assumes an unproved maximal-rank mixing for conflicting signs.

Dependencies exact source custody as above; independent audit pending. No AOP whole or Lean claim.
