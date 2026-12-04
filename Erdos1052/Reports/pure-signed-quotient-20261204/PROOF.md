# Erdős 1052 — forced second Mersenne leaf and five exact parents in a zero-charge signed quotient

2026-12-04 JST. M: elementary mathematical proofs. C: executed BigInt arithmetic regressions. O: original H2 remains OPEN. No assumed upper bound on a,e,X, number of roots, leaves or other vertices, or maximum label. This work controls the residual of the five-bearing signed half, not yet the escaping charge-bearing roots of the five-free half.

## 1. Exact setting and inherited inputs

Assume the exact FiveSupport balance
    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where a,e>=1 and P is a finite set of distinct ordinary primes other than 2,5. Use unique ordinary supply and its complete disjoint source forests. Put h_p=v2(p+1), w_p=v5(p+1), F(A)=prod_(p in A)(p+1)/p. In the odd-e branch, 3 is an isolated five-source vertex, all other ordinary labels are 1 mod3, F(D2)<3/2, a=2s for odd s, 5 does not divide s, and v5(2^a+1)=1. These facts are rederived in the immediately preceding [signed-charge-cores proof](../signed-charge-cores-20261204/PROOF.md), blob 401c64b533396744af226521780a36efbc7d22c3. For original H2, e>=41 implies a>=14; inherited theorem C of [global-followup](../../Research/undated/global-followup/erdos1052_global_followup_proof.md), blob 44ede3b6859dab5d38731eff84aac547d54fc6b7, forces 103 and its unique child13. Hence 13 cannot divide the binary source, and 3 does not divide s. That theorem's certificate was previously rechecked in first-high-frontier. It is an inherited premise, not a newly executed certificate in this session.

For any odd d|s put A_d^eps=2^d+eps*2^((d+1)/2)+1, chi(d)=(-1)^((d^2-1)/8), B_d=A_d^(-chi(d)), C_d=A_d^chi(d). Here B_d is five-free and C_d contains exactly one five. The earlier signed transport and unique supply prove B_d|B_t and C_d|C_t for d|t|s. Moreover each d|s is 1 or3 mod8, since B_d is a product of primes 1 mod3. The actual ordinary roots of each signed factor or quotient have disjoint complete descendant trees when the root sets are disjoint.

For a genuine quotient Q=C_t/C_d, d|t|s and t>d, take S(Q) to be the complete ordinary descendants of its roots. Its direct five valuation is zero. Call it pure if W(Q)=sum_(p in S(Q))w_p=0. This implies every vertex is pure, not merely its roots. The previous signed-charge-cores theorem proves, for a pure quotient with d>=7,
    d=1 mod8, h=(d+1)/2 is an odd prime,
    L=2^h-1 is an actual prime leaf in S(Q).
It also proves H(Q)=sum_S h_p=t-d. Its exact abundance is
    F(S(Q)) = f_d^+ / f_t^eps,
where f_d^+=1+x+x^2/2, x=2^(1-h), and f_t^eps=1+eps*y+y^2/2, y=2^(-(t-1)/2)<=x^3/2, since t>=3d. In particular
    F(S(Q)) >= G(x):=(1+x+x^2/2)/(1+x^3/2+x^6/8).        (1)
These earlier facts are used, not counted as new. For this report the main theorem only additionally needs 3 not dividing d and 5 not dividing d, which hold in odd-e H2. Since h is prime >3, d=2h-1 and 3 does not divide d, h=1 mod3. Together with h=1 mod4 this gives h=1 mod12, h>=13, so 0<x<=1/4096.

Start ledger blob 1c1bd7324c2f76769c1f471536ab71d0a9f0c297. Consulted the actual preceding signed-charge-cores proof, earlier charged-core, paired-packet-growth, aggregate-affine, joint-budgets/STRICT_GROWTH and MANY_LARGE_SUPPLIERS, entropy-packet, support-antichain, and the global-followup Theorem C. Reviewed relevant originals, not every historical file or a full new audit of all earlier computations. In particular STRICT_GROWTH's second-label argument for an ordinary full-source odd-multiple plateau is a related earlier result, but it does not give the opposite signed-factor collision or the forced first five parents below. No literature-wide priority claim. Public #1052 search result still marks the problem open; direct page access was blocked, so no claim of a newly completed literature review. No external analytic theorem is invoked below.

## 2. Exact path bound with a first interruption of multiplier two

Starting at the inherited actual leaf L, follow its unique ordinary ancestors in S(Q). It must end at a root of Q. Let j>=0 be the length in edges of the initial maximal segment of multiplier exactly 2. Its labels are
    p_i=1+2^i(L-1)=2^(h+i)-2^(i+1)+1, 0<=i<=j.
All these are actual primes. The finite path product through p_j is
    prod_(i=0)^j (1+1/p_i) = (L+1)2^j/p_j.              (2)
At each pure vertex h_p is odd: p and all its children are 1 mod3, so p+1=2^h_p prod children is 2 mod3. If the next ancestor exists but is not the multiplier-2 extension, its actual full cofactor relative to p_j is >=8. Indeed a unary parent with h_p>1 has h_p>=3, and a branching parent has at least one further ordinary prime child>=7, giving cofactor>=14. No bound on number of other children is needed.

On any ascending path whose first label is r, the whole path product is at most (r+1)/(r-1), because a parent u>=2r-1 gives (1+1/r)*(u+1)/(u-1)<=(r+1)/(r-1), and the estimate iterates. Thus if a continuation after p_j exists, it starts at r>=8p_j-1 and has product <=8p_j/(8p_j-2). The same bound covers termination. Together with (2), the full L path product is at most
    (L+1)2^j/(p_j-1/4)
      = 1/[1-x+(3/8)x*2^(-j)].                        (3)
At termination the finite product alone is smaller. This is valid for a genuine branching forest: choose the child belonging to the L path at every vertex on that path, choose an arbitrary one child at every other internal vertex, and keep the selected edges. Unique ordinary parentage makes these disjoint paths covering all vertices, each starting at a distinct true leaf. In particular no leaf contribution is counted twice. Every other leaf has label 2^u-1 where u is a distinct odd prime, and by the inherited estimate F<1/(1-x), u>=h. Since the leaf labels are distinct and L is already present, every other u>=h+2. Its own path product is at most 1/(1-2^(1-u)). For any collection of other leaves with sum 2^(1-u)<=z<1, the combined path product is <=1/(1-z), by the finite complement-product inequality prod(1-z_i)>=1-sum z_i.

## 3. Force three consecutive parents, then five, and h=1 mod60

Since h=1 mod3, h+2 is a composite multiple of3. Hence all other leaf exponents u>=h+4, and their total geometric path cost satisfies
    sum 2^(1-u) <= sum_(i>=0)2^(1-(h+4+2i)) = x/12.
Suppose j<=2. By (3) and the other paths,
    F(S(Q)) <= 1/[(1-x+3x/32)(1-x/12)]
             <= 1/(1-x+x/96).
But the last expression is strictly less than G(x) for x<=1/4096. For clarity, for delta=1/96 or1/384,
    (1+x+x^2/2)(1-x+delta*x) -(1+x^3/2+x^6/8)
      = delta*x+(delta-1/2)x^2+(delta/2-1)x^3-x^6/8
      >= delta*x-x^2/2-x^3-x^6/8
      > delta*x-x^2>0.
Here x<=1/4096<delta and x^2/2+x^3+x^6/8<x^2. This contradicts (1). Therefore j>=3: the first three multiplier-2 parents all exist, are prime, and are supplied inside S(Q).

The labels p_1=2^(h+1)-3 and p_3=2^(h+3)-15 are greater than11. Since 2^8=3 mod11 and 2^2=4 mod11, h=7 mod10 would make p_1 divisible by11, and h=9 mod10 would make p_3 divisible by11. Both are impossible. Also h=3 mod10 makes 5 divide d=2h-1, and h=5 mod10 contradicts primality of h>5. The only remaining odd residue is h=1 mod10. Together with h=1 mod12, this gives
    **h=1 mod60, d=1 mod120.**                          (4)

Now h+4 is a composite multiple of5 as well, so every other leaf exponent u>=h+6, and the geometric total is <=x/48. If j<=4, (3) gives
    F(S(Q)) <= 1/[(1-x+3x/128)(1-x/48)]
             <= 1/(1-x+x/384)<G(x),
by the same calculation. Hence
    **j>=5.**                                          (5)
Every one of p_0=L,p_1,...,p_5 is an actual prime in S(Q), with five mandatory exact unary parent edges. This is a universal consequence for pure quotients in the stated branch; no guessed maximal length or primality assumption on unconstructed labels is used. At the earlier stage we require only that actual leaves have prime exponents, not that any candidate h has been established to give a real solution.

## 4. Opposite signed-factor collision forces a second leaf in an explicit interval

The initial multiplier-2 segment cannot reach index h-1:
    p_(h-1)=2^(2h-1)-2^h+1=B_d.
If B_d is composite this label cannot be an ordinary prime vertex. If B_d is prime it is an actual binary root in the opposite signed half B_s, since B_d|B_s. Its presence in S(Q), a subset of the C_s forest, would violate unique supply and disjointness. Hence in either case j<=h-2. (This is the key use of both actual signed halves, rather than the generic bound on a pure prime path.)

Putting j<=h-2 into (3) gives the full L-path cap
    F(L-path) <= 1/(1-x+3x^2/4).
Assume no second leaf exponent u<=2h-1. The only next possible odd exponent is 2h+1, but it is a composite multiple of3 because h=1 mod3. Thus every other u>=2h+3, giving the geometric total
    sum 2^(1-u) <= x^2/12.
Consequently
    F(S(Q)) <= 1/[(1-x+3x^2/4)(1-x^2/12)]
             <= 1/(1-x+2x^2/3) < G(x).
The middle inequality follows by expansion, since the denominator product equals 1-x+2x^2/3+x^3/12-x^4/16. For the strict last inequality compute
    (1+x+x^2/2)(1-x+2x^2/3) -(1+x^3/2+x^6/8)
       = x^2/6 - x^3/3 + x^4/3 - x^6/8 > 0
for 0<x<=1/4096. This contradicts (1).

Thus there is another actual Mersenne prime leaf L'=2^u-1 in S(Q) with
    **h+6 <= u <= 2h-1=d.**                           (6)
Its exponent is an odd prime. Together with (5), S(Q) has at least seven vertices: the six forced vertices of the initial path and a distinct second leaf. Moreover H(Q)=t-d>=h+u+5>=d+12, hence t>=2d+12. In particular a pure quotient cannot be an entire one-leaf chain. This strengthens the previous single forced leaf criterion. It is not an absolute bound on d, t, number of other leaves, or all labels.

## 5. Consequences for the residual core, including an absolute missing multiplicity cap for prime powers

In the previous signed-charge-cores proof, the set R_C of ordinary roots of C_s whose complete descendant trees have positive ordinary five-charge is nonempty. It defines
    d_C=lcm_(p in R_C) ord_p(2)/4, d_C>=7, d_C|s.
If d_C<s, that theorem proves s=d_C q^k with one odd prime q and k>=1. Every consecutive quotient C_(d_C q^(i+1))/C_(d_C q^i), 0<=i<k, is pure. Apply (4)--(6) to each denominator d_i=d_C q^i. Necessarily
    d_C=1 mod120,
    k>=2 implies q=1 mod120,
    every layer has five mandatory unary parent edges and two Mersenne leaves
        2^h_i-1, 2^u_i-1,  h_i=(d_i+1)/2, h_i+6<=u_i<=d_i.
The intervals [h_i,d_i] are disjoint: h_(i+1)=(q d_i+1)/2>d_i for q>=3. The actual forests of the consecutive quotients are also disjoint by source squarefreeness, not merely by these intervals. Therefore the residual contains at least 2k distinct actual Mersenne prime leaves and 5k distinct prescribed unary parents. This does not bound k when all other parameters are unrestricted.

There is a simple new absolute cap in the prime-power branch. If s=q^n and d_C=q^r<s, then r>=1, k=n-r. In each pure layer,
    (q^(r+i)+1)/2 is prime, 0<=i<k.
If v=r+i has an odd divisor ell>1, let b=q^(v/ell)>=3. The integer (b^ell+1)/2 has proper factor (b+1)/2>1 by the odd-power factorization. The complementary alternating sum is an integer >1 (since b^ell+1>b+1). This contradicts primality. Thus every r+i is a power of two. Consecutive powers of two occur only at 1,2, so
    **k<=2; if k=2 then r=1 and n=3.**
Equivalently if n>=4, the core is either the full q^n, or d_C=q^(n-1) with n-1 a power of two. No assumption on q or n was used, and the missing-multiplicity bound 2 is absolute in this prime-power branch. When q is not 1 mod120, the preceding congruence actually forces k<=1 (indeed d_C=1 mod120 still required). In the k=2 case q=1 mod120 is necessary.

More generally write d_C=q^r u, gcd(q,u)=1, with u>=1. If u is an ell-th power for any odd prime ell, every r+i must avoid residue 0 modulo ell, because otherwise d_i is itself a nontrivial ell-th power and (d_i+1)/2 is composite by the same factorization. Therefore k<=ell-1. This is an exact structural implication, not an assumption that every u is such a power. For u=1 it follows in particular from ell=3, consistent with the sharper consecutive-powers statement. All these results depend on the existence of a pure residual, not on an unproved global upper bound on some unrelated complexity.

## 6. Verification and limitations

Executed audit.mjs twice in the JavaScript runtime with exact BigInt arithmetic; outputs agreed. Archived actual output verification.json. Tests: 1470 normalized quotient lower comparisons; 245 comparisons each for the first-three, first-five and second-leaf strict gaps; 33075 finite telescoping/stopping controls; 98490 non-2 continuation envelope controls; 300 exact modulo11/60 residue cases; 657 odd-power factorization controls; 12 power-of-two interval controls; 1708 general perfect-power interval controls. The checks overlap and include synthetic integer paths and arbitrary h, not actual H2 solutions. The universal inequalities are proved symbolically above; no primality acceptance or finite-computation extrapolation is used. Reproduce node audit.mjs. Executed/readback code blob 9419d098b90a858f1645b5f99704506605857156 and actual output blob 0ce73bdbc0e35e3f2079485e6788b45518f0ebf2. No Lean kernel or axiom audit was performed for the new theorem. No official submission, assignment change or old-repository write.

Original H2 and Erdős 1052 remain OPEN. In particular this does not bound the order of a charge-bearing root of B_s, or rule out unbounded s prime (where both halves already have full core). It does not exclude an arbitrary family with a genuinely large d_C and q, nor the even-e cases. This is a strengthening of the exact residual-core classification using actual opposite-source disjointness. Further research must address the charge-bearing roots themselves rather than assuming d_C, q, X or some forest complexity is bounded.
