# Erdős 1052 — primitive signed packet charges and uniqueness of the pure exceptions

2026-12-04 JST. M: elementary paper proof. C: executed arithmetic regressions. O: original H2 remains OPEN. No assumed uniform bound on a,e,X, ordinary labels, leaves, roots, or heights. The new result uses distinct *actual source roots* and their disjoint descendant sets, rather than only the unsplit cyclotomic factors. It gives a bound on the number of zero-charge signed primitive packets with a specified repeated part or least exponent prime. It does not give a uniform bound on the order of a charge-bearing root.

## 1. Exact domain and provenance

Assume the original H2 with odd e, in particular e>=41, and the exact balance
    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
with P a finite set of distinct ordinary primes other than 2,5. Ordinary supply is unique, the two complete ordinary descendant forests D2,D5 are disjoint, and ordinary children decrease in size. Write h_p=v2(p+1), w_p=v5(p+1), F(S)=prod_(p in S)(p+1)/p, X=v5(2^a+1)+sum_D2 w. The preceding proofs establish a=2s with s odd, 5 not dividing s, v5(2^a+1)=1, and 3 isolated in D5. Thus F(D2)<3/2; all ordinary binary vertices are 1 mod6.

For every d|s define chi(d)=(-1)^((d^2-1)/8), B_d=2^d-chi(d)2^((d+1)/2)+1, C_d=2^d+chi(d)2^((d+1)/2)+1. The former is five-free, the latter contains exactly one factor5, their product is 2^(2d)+1, and B_1=1,C_1=5. The signed-charge-cores proof establishes signed transport and root membership: for p an ordinary root in a given signed half, ord_p(2)=4d_p, with d_p|s; it divides the corresponding signed factor at d iff d_p|d. In particular every divisor d|s is 1 or3 mod8. The original H2's inherited forced core gives the actual parent locks 103->13->7 (arrows from larger parent to smaller child). It excludes 3|s. It also excludes 11|s because prime2113 divides 2^22+1 and supplies7, repeating the actual supply from13. If 17|s then prime137 divides 2^34+1 and supplies3; if 19|s then prime229 divides 2^38+1, supplying23 which supplies3. All four source divisibility and prime/path checks were executed. The only primes <41 in the permitted classes 1,3 mod8 are 3,11,17,19. Hence **each prime divisor of s is >=41**. This is a convenient inherited-and-reverified finite exclusion, not the main new result.

Starting ledger blob 4359c558e4143118c654ff1d6c3b4ca85a914378. Read the immediately preceding [pure-signed-quotient](../pure-signed-quotient-20261204/PROOF.md) (9887df8a8455c6e593ddae68e870a50975a150c7), [signed-charge-cores](../signed-charge-cores-20261204/PROOF.md) (401c64b533396744af226521780a36efbc7d22c3), [squarefree-signed](../squarefree-signed-20261204/README.md) (7d0e81998eb2d861edd3992290012457a60d8e5c), [paired-packet-growth](../../Research/2026-12-01/paired-packet-growth/README.md), [divisor-chain-cap](../../Research/2026-12-02/divisor-chain-cap/README.md), [transfer-no-carry](../../Research/2026-12-02/transfer-no-carry/README.md) (0d282b43e36760f3a9ed07332f35d3676772b620), aggregate-affine and MANY_LARGE_SUPPLIERS, and compared the relevant ledger entries. The prior [global-followup Theorem C](../../Research/undated/global-followup/erdos1052_global_followup_proof.md) (44ede3b6859dab5d38731eff84aac547d54fc6b7) supplies the parent locks; the full prior certificate was not newly executed this turn. Previous proofs of signed transport, generic packet costs, pure quotient forced leaves and the local gap around 5/4 are inherited. No claim of rechecking every archive or of literature-wide priority. The new argument controls pure exceptions in both signed primitive halves and couples small-charge packet types. No external analytic theorem is used. The public problem search index still marks #1052 open; direct page access was blocked.

## 2. Primitive signed packets and their normalized ratios

For each d>1 dividing s define
    Q_B(d)=prod_(v|d) B_v^mu(d/v),
    Q_C(d)=prod_(v|d) C_v^mu(d/v).
By exact root membership and ordinary supply, Q_B(d) and Q_C(d) are the products of those actual ordinary roots in their respective signed halves having exact order4d. In particular they are positive odd integers, coprime to5; for C the direct-five valuations cancel by sum mu=0. Different pairs (side,d) have disjoint ordinary root sets and disjoint complete forests. Their product at fixed d is Phi_(4d)(2). Across all d>1 they account for the whole binary source except its one direct factor5. There are no ordinary roots of order4, since 2^2+1=5.

For a packet Q let W=sum_(p in S(Q)) w_p, H=sum h_p and F=F(S(Q)). Exact cancellation gives QF=2^H5^W, 1<=F<3/2. With D=phi(d), f=Q/2^D, U=fF=2^(H-D)5^W. Pure means W=0, so every vertex is pure, not just the roots. Each pure leaf is a Mersenne prime 2^h-1 with h an odd prime >=3. For any upward path from a leaf l its product is <=(l+1)/(l-1), by telescoping using next parent>=2l-1. Select one child at each internal vertex to partition the whole forest into upward paths, allowing a prescribed leaf path to be selected first. Thus if leaf exponents u have sum 2^(1-u)<=z<1, the product of those paths is <=1/(1-z). Distinct leaves have distinct exponents by ordinary supply.

Put R=rad(d), m=d/R, epsilon=mu(R), and x_v=2^(-(v-1)/2). The normalized base factors are f_B(v)=B_v/2^v=1-chi(v)x_v+x_v^2/2 and f_C(v)=1+chi(v)x_v+x_v^2/2. The Mobius formula gives, for either side,
    f=prod_(u|R) f_side(m u)^mu(R/u).                   (1)
The powers of2 cancel in this normalization because sum v*mu(d/v)=phi(d). For v>=3,
    1-x_v < f_side(v) < 1/(1-x_v).
The same bracket holds for its reciprocal. For a collection of such factors or reciprocals with sum of x_v at most z<1, its product lies in [1-z,1/(1-z)], by the finite complement-product inequality. We use this estimate with no bound on the cardinality of R.

## 3. Non-squarefree d: at most one pure packet for every repeated part m

Take m>1, so m>=41 and x=x_m<=1/8. Separate the u=1 term in (1):
    f = g E,     g=(1+sigma*x+x^2/2)^epsilon,
where sigma is the corresponding sign at m. For u>1 dividing R, u>=7 and x_(mu)=x^u*2^(-(u-1)/2)<=x^u. Hence sum of all their x_(mu) <= x^7/(1-x^2)<x^5. Thus
    1-x^5 <= E <= 1/(1-x^5).
The four possibilities for g show
    1-x < f < 4/3,     f>1 if sigma*epsilon=+1.
Here each possible g>=1-x+x^2/3, each g<1/(1-x), and when sigma*epsilon=+1, g>=1+x-x^2. Multiplying by the extremal bounds for E proves the claims for x<=1/8. The packet is nonempty since Q=2^D f>1 (D>=1). If W=0, U=fF is a power of2 in (7/8,2), so U=1. Therefore sigma*epsilon=-1. For both negative leading possibilities,
    F=1/f >= G(x):=(1+x+x^2/2)/(1+x^3/2+x^6/8),
    F<1/(1-x).                                        (2)
Indeed if g=(1+x+x^2/2)^-1, then F>=(1-x^5)(1+x+x^2/2). If g=1-x+x^2/2, use its product with 1+x+x^2/2 equal to 1+x^4/4, to get F>=(1-x^5)(1+x+x^2/2)/(1+x^4/4). Both bounds imply (2), since (1-x^5)(1+x^3/2+x^6/8)>1+x^4/4 for x<=1/8. This last inequality follows by expansion, or by bounding the difference below by x^3/2-x^4/4-2x^5>0.

As G(x)>1/(1-2x/3), the prior forced-leaf mechanism applies. Let h=(m+1)/2. Each leaf exponent is at least h by F<1/(1-x). If no leaf has exponent h, the total of 2^(1-u) for distinct odd u>=h+1 is at most 2x/3, which contradicts (2). Hence the pure packet contains the actual Mersenne prime L=2^h-1, and h is an odd prime. This gives m=1 mod8 (the only allowed odd divisor classes of s are 1,3 mod8), h=1 mod4. Because 3 does not divide m=2h-1 and h>3 is prime, h=1 mod3. Thus h=1 mod12 and x<=1/4096.

The previous pure-signed-quotient proof in Sections 2--4 uses only the following ingredients: (i) the exact bounds (2); (ii) pure 3-free descendant rows, so a non-2 continuation after a unary multiplier-2 path has cofactor>=8; (iii) m, h as above and 5 not dividing m; (iv) exclusion from the same forest of B_m if B_m is prime. All four hold here. In particular (iv) follows because B_m|B_s, m is a PROPER divisor of d, and any ordinary prime factor of B_m has order dividing4m, not exact4d. Its complete forest is disjoint from S(Q), even if Q is on the B side.

For clarity the path estimate used there, for the initial run of j multiplier-2 edges from L, is F(L-path)<=1/[1-x+(3/8)x*2^-j]. The other leaves have odd exponents >=h+4 because h+2 is composite divisible3, so their geometric tail cost is <=x/12. If j<=2 the total is <=1/(1-x+x/96)<G(x), impossible. Thus p_1=2^(h+1)-3 and p_3=2^(h+3)-15 are primes; reduction mod11 excludes h=7,9 mod10, while h=3 mod10 is excluded by 5 not dividing m, and h=5 mod10 by primality. Hence h=1 mod60, m=1 mod120. Since h+4 is composite divisible5, the other tail cost is now <=x/48; j<=4 gives F<=1/(1-x+x/384)<G(x). Thus at least five multiplier-2 edges are present. On the other hand j<h-1 because p_(h-1)=B_m, whether composite or an actual root of a different packet. The main path cap becomes 1/(1-x+3x^2/4); if every other leaf exponent exceeds 2h-1 then 2h+1 is composite and the other tail cost is <=x^2/12. This would give F<=1/(1-x+2x^2/3)<G(x), contradiction. These are precisely the prior proved rational comparisons, with no assumption that the pure forest is a signed quotient.

Consequently a pure non-squarefree signed primitive packet forces h=1 mod60, m=1 mod120, the first five multiplier-2 parents of L, and a second Mersenne prime leaf of exponent in [h+6,2h-1]. Most importantly, the same m fixes the same actual leaf L. All signed primitive packets in the actual balance are disjoint. Hence **among BOTH signed sides and ALL d with fixed m>1 there is at most ONE pure packet**, independent of their number and size.

Define
    Z(s)=#{m>1 : m|s/rad(s), m=1 mod120,
                     (m+1)/2 and 2^((m+1)/2)-1 are both prime}.
This finite number is defined from the actual exponent, not an assumed bound. Then the total number of pure packets with non-squarefree d is at most Z(s), and Z(s)<=tau(s/rad(s))-1.

## 4. Squarefree d: at most one pure B packet for a given least exponent prime

Now m=1 and d>1 is squarefree. Denote its least prime divisor by q, and put h0=(q+1)/2, x=2^(1-h0)<=2^-20, epsilon=mu(d). On the B side, f=2^(-epsilon) E where E is the product of terms for v|d,v>1 in (1). Separate its v=q term g=(1-chi(q)x+x^2/2)^(-epsilon). All later divisor values lie in the residue classes1,3 mod8 and exceed q. Their x_v sum is at most c*x, where
    c=3/5 when q=1 mod8, c=1/5 when q=3 mod8.
Indeed the ratios x_(q+2)/x_q=1/2 and x_(q+8)/x_q=1/16 give geometric series (1/2+1/16)/(1-1/16)=3/5 for q=1; for q=3 the first increments6,8 give (1/8+1/16)/(1-1/16)=1/5. These sums include ALL possible later integers, not just the actual divisors. Write E=g E_tail with E_tail in [1-cx,1/(1-cx)].

For W=0, the exact normalized ratio gives EF an integral power of2. The bounds E in [(1-x)(1-cx),1/((1-x)(1-cx))] and 1<=F<3/2 show 1/2<EF<2. Hence EF=1. The positive leading g>=1+x-x^2 would give E>1, impossible; the leading sign must be negative. With g<=1-x+x^2, its upper envelope yields
    E <= 1-x/3 if q=1 mod8,
    E <= 1-3x/4 if q=3 mod8.
These follow by multiplying by 1-cx; for the first inequality it suffices x<=1/12, for the second x<=1/17. The common lower bound on E gives 1/E<1+2x for x<=2^-20. Thus
    1+x/3 < F < 1+2x (q=1 mod8),
    1+3x/4 < F < 1+2x (q=3 mod8).                       (3)

Every leaf exponent u is odd prime and u>=h0-1, because u<=h0-2 would make its own abundance >=1/(1-2x)>F. When q=1 mod8, h0 is odd. If there were no leaf at either h0 or h0+2, all other exponents would start at h0+4, with total path cost parameter <=x/12; then F<=1/(1-x/12)<1+x/3, contradiction. As q!=3, precisely one of h0,h0+2 is 0 mod3, composite because both exceed3. Hence the OTHER exponent is forced. When q=3 mod8, h0 is even. If no leaf exponent h0-1, all leaf exponents start at h0+1, giving cost parameter <=2x/3, and F<=1/(1-2x/3)<1+3x/4, again contradiction. In this case h0-1 is the uniquely forced exponent (and if it is composite the packet cannot be pure). Thus the least exponent prime q fixes a unique required actual Mersenne leaf:
    h0       if q=1 mod8 and q=1 mod3,
    h0+2     if q=1 mod8 and q=2 mod3,
    h0-1     if q=3 mod8.
The last possibility requires q=2 mod3. The sign condition also requires epsilon=-1 in the first two cases, and epsilon=+1 in the third. By unique ordinary supply there can be AT MOST ONE pure squarefree B packet having this least prime q. The single-prime packet Q_B(q)=B_q is already known charged by the strict signed quotient theorem (q>=41). Consequently among squarefree B packets the number of pure ones is at most r-1, where r=omega(s), because only a composite squarefree divisor can be pure, and its least prime cannot be the largest prime of s. No uniform bound on r or q was assumed.

## 5. All squarefree C packets charged; coupled small-charge restrictions

For m=1 on the C side, f=(5/2)^epsilon E with E the product of all v>1 terms. Since v>=41, sum x_v over all possible such odd v is <=2^-19. Use the weaker delta=2^-18, so E lies in [1-delta,1/(1-delta)]. We first rederive the needed *pure forest gap around 5/4*, in the actual H2 context. Set
    L0=2147483648/1718013133, H0=16384/13107,
    V=3072/3071.
A pure binary packet cannot have F in [L0,H0]. Its leaf exponents are odd primes; apart from 3,5,7, they are at least13 because 2^11-1=2047 is composite (3,5,7 here are exponents). The path product over exponent>=13 is <=V by geometric sum. If ordinary label13 is absent, the 7 path has continuation, if any, at least223: unary candidates13 and55 absent or composite, and any branch has another child>=19. Other leaf labels31 and127 and high leaves give upper bound (8/7)(224/222)(16/15)(64/63)V < L0. If label13 is present, its actual parent103 also belongs to this packet (13 is not an actual source root). The mandatory 13->7 edge is retained. Presence of31 gives F>=(16/13)(32/31)>H0. Presence of127 gives F>=(128/103)(128/127)>H0. If neither31 nor127 occurs, the path above103 continues at >=823 if it continues (unary2 gives205 composite, larger pure unary multiplier>=8, or branching cofactor>=14). All other leaf paths are high, hence F<=(128/103)(824/822)V<L0. All four strict rational comparisons are tested anew. This is a simplified use of the old transfer-no-carry pure 5/4 gap, with the actual mandatory parent lock.

If epsilon=+1, then 2<U<4 because f=(5/2)E and 1<=F<3/2, so W=0 is impossible. If epsilon=-1, then f=(2/5)E and
    (2/5)(1-delta) <= U < (3/5)/(1-delta).
For W=0 the only possible dyadic power is U=1/2, giving F=(5/4)/E. This lies strictly in [L0,H0], impossible by the pure gap. Thus EVERY nonbase squarefree C packet is charged.

The exact dyadic lattice calculation for W=0..5 in the epsilon=-1 range permits only W=0,z=-1 (already excluded), or W=3,z=-8, where U=2^z 5^W. This is an exhaustive finite integer comparison for those small W; no assumption that all charges <=5 is made. Thus **odd-cardinality squarefree C packets have W=3 or W>=6**. If W=3, F>= (625/512)(1-delta). Three such disjoint packets would give product>3/2, so there are at most two of them.

For epsilon=+1 the interval [ (5/2)(1-delta), (15/4)/(1-delta) ) permits for W<=4 only W=1,z=-1 or W=2,z=-3. If the least prime q=3 mod8, then the leading term in E is the reciprocal of the negative-sign f_C(q), and the same c=1/5 tail bound in Section4 gives E>1. Therefore W=1 is impossible for that class: its possible U=5/2 would be smaller than f. Such even-cardinality packets have W=2 or W>=5. Any even-cardinality packet with W=2 (regardless of q) has F>=(5/4)(1-delta). Two of these give product>3/2, and one of them together with one odd-cardinality W=3 packet also gives product>3/2. These are strict integer inequalities checked in extra_audit.mjs. Thus the two small-charge types cannot coexist, and W=2 even packets occur at most once.

## 6. Combined charge bound and root count

Let r=omega(s)>=1, T=tau(s), O=2^(r-1). There are O squarefree divisors with an odd number of primes and O-1 nonempty even-cardinality ones. Write the distinct prime factors in increasing order q_1<...<q_r. Let
    E3(s)=sum_(1<=i<r, q_i=3 mod8) 2^(r-i-1).
This counts precisely the nonempty even-cardinality squarefree divisors whose least prime is 3 mod8. For fixed least index i, choose any odd subset of the remaining r-i primes, of which there are 2^(r-i-1). This count was independently enumerated for every assignment of the residue classes with r<=8.

By Section4 the squarefree B costs sum to >=2^r-r. For the C costs, let n3 count odd-cardinality W=3 packets and n2 count W=2 among the even-cardinality E3 class. We have n3<=min(2,O), n2<=1, and n3*n2=0 by the cross-product restriction. If r=1 then n2=0; otherwise n3+n2<=2. Hence C squarefree total is at least
    6O-3n3 + (O-1) +4 E3(s)-3n2
      >= 3O+3 max(O-2,0)+(O-1)+4 E3(s).
There are T-2^r non-squarefree divisors. Section3 gives their two-sided charge total at least 2(T-2^r)-Z(s). Finally the binary source contributes its direct factor5, one unit. Summing the genuinely disjoint packets proves
    **X >= 2 tau(s)+2^r-r-Z(s)+3 max(2^(r-1)-2,0)+4 E3(s).**    (4)

Each positive packet has at least one distinct actual ordinary root whose complete tree has positive five-charge. The number of such roots in the two halves together is therefore at least
    **2 tau(s)-r-1-Z(s).**                                    (5)
Indeed at least 2^r-r from squarefree B, 2^r-1 from squarefree C, and 2(T-2^r)-Z(s) from non-squarefree packets. This is a lower bound on actual charged roots, not on an unrestricted count of possible candidate roots.

For squarefree s, Z=0,T=2^r, so
    X >= 3*2^r-r+3 max(2^(r-1)-2,0)+4 E3(s).
For s=q^n, n>=2, the only possible nontrivial repeated parts are m=q^j for 1<=j<n. Primality of (q^j+1)/2 forces j a power of2 by the odd-power factorization used in the preceding pure-signed-quotient report. Hence Z(s)<=1+floor(log2(n-1)), giving
    X >= 2n+2-floor(log2(n-1)).
When n=1 the bound is X>=5, weaker than prior low-transfer exclusions. These bounds refine the two-sided charge counts but do not dominate all earlier bounds for large divisor counts (some previous estimates have stronger asymptotic logarithmic growth). In particular no assertion that X is bounded, or that a prime exponent q with fixed X is bounded, is made.

## 7. Executed checks and limitations

Executed audit.mjs twice via the JavaScript runtime, using exact BigInt/rational arithmetic for the inequalities. The small power-of-two count comparison also uses Math.log2 on integers <=9999 as a finite regression only. Counts: 4 explicit small-source witnesses, 145 signed primitive factor identities, 290 normalized formula checks, 1904 repeated-part envelope endpoints, 3536 squarefree sign endpoints, 442 squarefree leaf-gap and 442 geometric-tail checks, 4 pure quarter gap comparisons, 12 small-charge lattice rows, 1 triple-abundance product check, 348 divisor partition/count controls, 10000 power-count controls. Some test indices are synthetic and do not satisfy H2. They are not examples of exact balances. The first extra audit had a zero-based index off-by-one in the E3 count; corrected to 2^(r-i-2) for zero-based i, then ran extra_audit.mjs twice and obtained identical output. That code checks 3 exact abundance-product comparisons, 2022 joint small-charge controls and 510 independent residue-assignment subset counts.

Reproduce node audit.mjs and node extra_audit.mjs; compare output with verification.json and extra_verification.json. All four files were archived and read back byte-exact. audit.mjs blob1761de73cc1af620947f4cadbc4fc65a76b4ee29, verification.json blobe5955fc010241ff4d9e5559ab06309cf6a72963d, extra_audit.mjs blobf4dbf5e90fc9119c4e870320f83373b23c0b624f, extra_verification.json blob2795132d1a0821891d032c75f9f54c3d3a9f0c18. The universal theorem is the symbolic argument above, not induction from tests. Local lean/lake were checked with command -v and absent; no new Lean proof or kernel/axiom acceptance. No official submission, role change or old-repository operation.

Original H2 and Erdős #1052 remain open. The new theorem localizes all but tightly constrained pure exceptions, but charge-bearing packets can still have arbitrarily large order in the present proof. In particular s a single large prime (one ordinary primitive order in each signed side) remains unresolved. A uniform upper bound on a,e,X or q has not been established. The even-e branches remain outside the argument. Further work must address actual source-root orders with positive charge and cannot infer a global bound from these lower costs.
