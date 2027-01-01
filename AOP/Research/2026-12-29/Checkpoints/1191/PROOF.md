# Actual ordinary nonperfect low-density ranks by exact Farey same-sign slabs

2027-01-01 JST. Exact conditional consumer at each literal critical rank, plus explicit all-ranks NONPERFECT ordinary families with arbitrary minimum and reduced denominator. Uses actual low-density marked all-u theorem, no raw-only mixed transfer. No finite tensor seeds or enumeration, no universal AOP / Lean claim. Independent review requested.

Dependency exact arbitrary h>j low-density coefficient base source /tmp/aop-arbitrary-gale-all-low-density-perfect-mixed-base-20270101.XFMasz/PROOF.md SHA 309326324ca118625a752a998aa16e1d66592c838dfd0c0f5b9aa4532d1c3a92 and true arbitrary nonperfect vector strip extension /tmp/aop-vector-gale-product-polynomial-nonperfect-strip-extension-20270101.Ap7rO3/PROOF.md SHA 5e7b45df65c3aae54f757f43e45905f74e42547c3b4f7d1da2f9dacdf0649845. For every h>j>=1,h>=2, actual marked (h,A,B;t=h+j;u,0,0) expected rank for ALL u whenever A>=h+j,B>=k0 h-(h+j)+2 (or swapped), k0=2+ceil(2(j-1)/(h-j)). No L divisibility required after nonperfect extension. This exact all-u hypothesis, not only perfect rank, is essential for present consumer.

## 1. Literal rank, slope interval and unimodular decomposition

Let ordinary vector widths A,B,C>=2 (C distinguished split axis, A,B remaining core), L=A+B-2. Fix one literal ordinary count r>=1. Put
   rho=(r-C)/C, delta=(AB-r-L)/L.
Assume 0<rho<1 and 0<delta<1, low density with corresponding headroom. Global raw conormal room
   R=ABC-r(L+C) = CL(delta-rho).
For lower target R>=0 require rho<=delta; upper R<=0 require rho>=delta. At perfect both same.

Choose an integer Farey order Q>=1. Let a1/b1<=rho<=a2/b2 be consecutive fractions in Farey order Q (reduced fractions between0 and1, denom<=Q), or if rho itself is one such fraction use only it. For consecutive fractions determinant a2 b1-a1 b2=1. Elementary proof of adjacency determinant: start order1 0/1,1/1, if an interval has det1 its inverse integer coordinates for any strictly intermediate reduced a/b are positive integers, so b>=b1+b2, equality only mediant. On increasing order Q by1 the only intervals with new denominator Q+1 have sum exactly Q+1 and insert their mediant; all new adjacencies remain determinant1. Induction establishes adjacency theorem for every order. No finite scan of tensor shapes.

Hence exact nonnegative integer decomposition of the TWO-vector (C,r-C):
   (C,r-C)=n1 (b1,a1)+n2 (b2,a2),
   n1=a2 C-b2 (r-C), n2=b1 (r-C)-a1 C.
If rho exact Farey frac a/b, gcd(a,b)=1 gives C multiple b and r-C multiple a with same factor, use n=C/b. If n_i=0 ignore its fraction entirely. Thus split actual C factor into n_i width-b_i slabs, each owning t_i=b_i+a_i ordinary points. Total widths C, total populations r, no rounding leftovers. For each slab, literal exterior owners provide exactly u_i=r-t_i true full radial fibers along that slab axis over their pure A×B core pairs. Each u_i>=0 as total r. Local raw slot count t_i(b_i+L)+b_i(r-t_i)=b_i r+t_i L, ambient b_i AB, raw room
   b_i(AB-r)-t_i L = L(b_i delta - a_i).
So same sign criterion is exactly:
- lower: EVERY used fraction a_i/b_i <= delta;
- upper: EVERY used fraction a_i/b_i >= delta.
No heuristic sign balancing.

## 2. Local actual rank requirements (including endpoint defect)

For an interior used fraction 0<a_i<b_i, h=b_i>=2,j=a_i, require the exact marked theorem's core bounds, one fixed orientation or its swap:
   A>=b_i+a_i,
   B>=k_i b_i-(b_i+a_i)+2,
   k_i=2+ceil(2(a_i-1)/(b_i-a_i)).
These give true local rank min(raw,ambient) at the ACTUAL u_i=r-t_i. 
For endpoint 0/1, b=1,t=1, matrix tangent at one ordinary pure core has dimension L+1, plus r-1 actual pure radial labels, exact generic rank min(AB,r+L): generic projected pure marks span quotient (nonempty open). Thus local expected rank exact. Under delta>0 this endpoint can only be lower with used positive count, not upper same-sign.
For endpoint 1/1, b=1,t=2, matrix tangent sum at two generic ordinary pure cores has rank 2(A+B-2)=2L, not raw 2(L+1): defect2 from two overlapping cross cells (GL send independent actual row/col marks to first two coordinate pairs). Appending r-2 projected genuine pure radial labels gives exact rank min(AB,r+2L-2). Thus used endpoint1 upper actually full iff AB-r<=2L-2, equivalently delta<=1-2/L. Under delta<1 lower same-sign cannot use endpoint1. This endpoint restriction mandatory, not inferred from raw count.

If all used local exact conditions and same signs hold, actual parent rank attains desired lower independence or upper ambient. To see physical compatibility, place each of r actual first split-axis labels in its own slab, with arbitrary allowed first vector and freely varying common A,B core pairs. First-axis tangent terms over every core radial decompose across all slabs; each ordinary owner's core arms lie in its own slab. Thus total supported parent tangent span is the direct sum of exact above marked spans (no artificial columns). For each slab its marked rank-open pulls back nonempty to common supported parameter space: all its own first vectors and all own/exterior core pair labels freely independent parameter indices. Other first vectors arbitrary nonzero in their slabs. Common parameter space irreducible, finite open intersection nonempty. Hence actual desired parent witness with same physical labels for every slab. Generic rank agrees by universal min(N,rS) upper. Failure of this consumer, including Farey slope failure, is NOT a tensor defect or failure of other strategies; mixed objective remains true geometry. 
At r-=floor(ABC/(L+C)), desired lower independent; at r+=ceil(...), upper full. Test literal r independently, both gives all ranks by true remove/append; if equal test full square once.

## 3. Explicit all-rank ordinary nonperfect family (arbitrary reduced denominator)

Let central true density
   ell*=AB/(L+C)=1+a/b,    0<a<b, gcd(a,b)=1, b>=2.
Then ideal r*= C ell*. If r* not integer, write fraction f=r*-floor(r*) in (0,1). At lower literal r_-, 
   rho_- = a/b - f/C, delta_- = a/b + f/L;
at upper r_+,
   rho_+ = a/b + (1-f)/C, delta_+ = a/b - (1-f)/L.
Indeed AB-r*=ell* L. For perfect f=0,r+=r_- and both rho,delta=a/b. Thus central rational is inside both correct-sign slope intervals. Farey order b includes exact a/b. Its immediate predecessor a0/b0 and successor a2/b2 have denominators <b and numerators <=a: determinant equation a b0-a0 b=1 or a2 b-a b2=1, both imply <=a since b0,b2<=b-1 and a>=1. Their gaps to central are 1/(b b0),1/(b b2).
Assume
   A>=b+a,
   B>=max interior threshold N_i=k_i b_i-(b_i+a_i)+2 for central+both neighbors,
   C>=b², L>=2b.
Then r_± have 0<rho,delta<1 (shifts <1/C and <1/L, central at least1/b from either endpoint). Also |rho-a/b|<1/C<=1/b²<both neighbor gaps, so lower Farey bracket is predecessor+central and upper central+successor (or exact central in perfect case). All their interiors satisfy local A bound by numerator/denom inequalities and B bound as assumed. Endpoint0 lower exact, endpoint1 upper local full because delta_+<=a/b<=1-1/b<=1-2/L. (Strict inequality not required.) Same-sign criterion immediate since central between rho,delta in each direction. Thus both literal critical ranks actual exact, all-rank ordinary expected.

Coarse symbolic B>=2b² suffices every interior threshold among those fractions: each 0<a_i<b_i, k_i<=2+2(a_i-1)=2a_i<=2b_i-2 (also a_i=1 gives k_i=2), hence N_i<=(2b_i-3)b_i-a_i+2<=2b². Example for EVERY b>=3, every coprime 1<=a<b, every integer B>=2b² set
   A=b+a, C=(b-1)B-(b+a)+2.
Then A<=B<=C (b>=3 and B large), C>=b², L=A+B-2>=2b, exact S=L+C=bB, ell*=AB/S=(b+a)/b. Thus ALL ordinary ranks expected by actual proof. NO requirement b|C; truly nonperfect whenever C not multiple b (since r*=C(b+a)/b and gcd(b+a,b)=1), equivalently B+a-2 not divisible b. Infinite such B in each b,a family. Arbitrary minimum A and unbounded reduced denominator b, not only fixed perfect families. No external novelty relative to any inherited proof asserted. If b=2 same proof still applies to some unordered widths with conditions checked, but explicit sorted family stated only b>=3.

General dispatcher §§1–2 only needs exact used fractions and local core constraints, may use much smaller B or other densities than §3 sufficient family; not claimed exhaustive. No tensor finite computations. Remaining true ordinary mixed signs outside same-sign Farey routes: actual interslab transfer needed, not assumed. Independent audit requested of exact integer Farey decomposition, endpoint2 actual full condition, common slab parameter opens, true literal rank use and central rational family.
