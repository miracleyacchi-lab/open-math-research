# Erdős 1052 — effective caps from selected one-leaf packets; half-charge-one exclusion

2026-12-02 JST. M=mathematical proof, C=exact executed certificate, O=open. Original H2 remains open. The start index blob 9f2b67a992aa5ffe9f874c499fa78db58c0702fc and ledger 712acf203d3d0911fb9752bed7880e770dab355e were retrieved. Latest subsequent read hit HTTP 429. The prior locally preserved forced-parent report and rational-ray report were read. No previous kernel audit has been recounted. The local `half_one` certificates were already present; this run replayed them byte-identically and checked the complete paper connection. No claim of newness for the earlier computations themselves. Original target b4cacd7f1dd8fc29de375938c713eb77fdb3a623, parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8.

## 1. Exact balance and terminology

Use positive a,e and the established exact H2 balance

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1) 5^e prod_P p,

where P comprises distinct ordinary primes (odd primes other than 5). Each ordinary prime has exactly one supplier, and the two complete downward forests D2,D5 are disjoint. For each vertex p write p+1=2^h 5^t prod(children), h>=1,t>=0. Let F(S)=prod_(p in S)(1+1/p). In particular F(P)<2. A factor Q of a source determines a complete packet forest rooted at the ordinary prime factors of Q, with W=v5(Q)+sum t, H=sum h, and Q F=2^H 5^W (binary source, Q odd). Distinct factors with disjoint ordinary supports have disjoint packet forests. A packet with at most one leaf is empty or is a single complete unary path; in the latter case every vertex above the leaf has precisely one child. No statement here asserts that all original H2 packets have this form.

## 2. Half-charge-one class: an absolute cap independent of the other half (M/C)

Let a=4m+2, s=2m+1, and A_±=2^s±2^(m+1)+1. They are odd, coprime, and multiply to 2^a+1. Their charge/height sums are W_±,H_±. Suppose W=1 for one of these halves. If m>=11, put x=2^-m<=1/2048. The half ratio satisfies

    U = F*(1±x+x²/2) = 2^(H-s)*5,   1<=F<2.

Since 1-1/2048<U<2*(1+1/2048+1/(2*2048²)), the only possible value is 5/4. Thus F is in the closed interval [L,Hmax], L=(5/4)/(1+1/2048+1/(2*2048²))=2097152/1678541, Hmax=(5/4)/(1-1/2048)=2560/2047. In particular 3 cannot be in this half since Hmax<4/3. The entire ordinary forest of the half is therefore 3-free (every label is 1 mod3). Its t budget is at most 1.

The exact finite prefix and infinite-tail certificate is as follows. For B=10000 enumerate each ordinary prime p<=B and its complete downward closure by factoring p+1. Discard ordinary repeated child factors, unavailable children, intersecting child closures and over-budget closures. In a finite complete downward forest, each maximal component of its prefix is such a closure; two closures intersect if and only if their leaf sets intersect. Thus disjoint-leaf packings enumerate a superset of every possible true prefix. For any high parent q above a low prefix root the whole high path product is at most (q+1)/(q-1)<=(B+2)/B, since successive labels satisfy q_next>=2q-1. Every other high vertex lies above a high leaf p=2^h5^t-1. For a 3-free leaf, h+t is odd. The chain contribution is <=1/(1-2/(p+1)). Bound their combined factor by 1/(1-S), where S is the sum of 2/(p+1) over all high smooth-leaf shapes, even composite shapes. For t=0,1 and first eligible h, the exact geometric sum is 8/(3*2^h*5^t); if the prefix already uses t=1, omit t=1 from the tail. This gives a rigorous all-size envelope, not an assumed bound on prime labels. In the global unrestricted envelope sum over all t>=0 (two parity geometric tails). Overlapping ancestor paths are counted at most more than needed, which is safe for an upper bound.

`audit.py` and `verify.py` implement the earlier locally present prefix certificate by independent trial-division / SPF factorizations, explicit sets / masks, different packing recurrences and independent tail summations. Both replayed exactly in this run. For the half there are six rows: no7, has103, has13_no79, no19 (13 and79 also absent), no31 (13 and79 also absent), and pure (t budget0). Every row has zero hits. For every prefix below 5/4, its upper envelope is <L; every prefix above 5/4 has value >Hmax. Equality to 5/4 is impossible for an odd-denominator prefix. Therefore the actual half contains7, does not contain103, and, if 79 absent, does not contain13. If 13 and79 absent, both 19 and31 are present. The pure row also shows source charge v5(A)=1 is impossible under W=1, since this would leave zero vertex t budget.

Complete all e parity cases, assuming e>=41 and 8 not dividing e:
* e odd: 3 is a true five-source root, and no exceptional prime beta=2 mod3 can occur (it would supply3 again). If 103 were present in P its forced chain 103->13->7 would place it in the W=1 half, contradiction. The global odd_no103 row, with 3 fixed parentless, proves F(P)<2/[(1+2^-46)(1+5^-41)], contrary to exact balance for m>=11.
* e=2 mod4: the fixed five-source tree 13->7 forces7 outside the half, contradiction.
* e=4 mod8: the fixed five-source tree 313->157->79 puts79 outside the half. Hence 13 absent from the half, and it is absent from P since it would supply7 in that half. Similarly 19,31 in the half imply 37 and61 absent from P, by their forced children and the strict comparisons F({7,19,31,37})>Hmax and F({7,19,31,61})>Hmax. Apply the global b4_absence rows with 13,37,61 forbidden. If beta=11 occurs, the row including beta uses its complete closure and the unique supply of3. Otherwise, if an exceptional prime beta>=17 occurs, remove beta AND all its ancestors up to its source root, not beta alone. The remaining forest is downward closed, has no exceptional vertex, and 3 is parentless. The removed path contributes <=(beta+1)/(beta-1)<=9/8. Neither the path nor its removal affects the disjoint fixed 313 component. If no beta occurs, the same envelope with 3 added as an isolated leaf is still an overestimate, even if 3 is absent. The b4_absence_noexception envelope multiplied by 9/8 and the beta11 envelope are both below 2/[(1+2^-46)(1+5^-41)]. Contradiction.

Thus W=1 for either half implies m<11 and a<=42. In original H2, the previous X>=21 result (transfer20_b4 report, used as a prior input) and Y=floor(log2(5^X))<=a imply a>=48, so this class is empty. The other half charge is unrestricted. The existing 8128 half-packing checks and 24576 global packing states were replayed, not claimed newly discovered. The argument does not remove the case both W>=2.

## 3. Small charges two and three on a 3-free half (M/C)

For W=2 or3 and m>=11, the same interval argument forces U=T_W=5^W/2^floor(log2(5^W)), respectively25/16 and125/64. On an arbitrary 3-free forest with sum t<=W, the same finite prefix packing at B=10000 and all-size tails (sum over t=0..W) prove uniform upper bounds strictly below T_W/(1+1/2048+1/(2*2048²)). No forbidden source primes are needed. `small_budget.py` uses an independent iterative leaf-set/charge packing DP to verify `gap23.solve`'s root upper bound exactly; 278 and610 independent DP states, versus 46 and71 primary states. Hence any such half with W=2 or3 and a>=46 must contain3. In the odd-e branch 3 belongs to D5, so by the prior positive no-carry result both half charges must be >=4 in original H2. For even e, at most one half can have charge 2 or3, since only one vertex3 is available. The other half is unrestricted. The exploratory `gap23_10000.json` records survivors when 3 is allowed; no proof of their exclusion is claimed. These are structural exclusions, not an absolute cap on general H2.

## 4. A pure one-leaf prime-power packet with repeated exponent is impossible (M)

Write a=b*u, b a power of 2 (including 1), u odd. For each odd prime q^j exactly dividing u, let M=b*q^(j-1), x=2^M and

    Q_q = (x^q+1)/(x+1) = x^(q-1)-x^(q-2)+...-x+1.

This is the cyclotomic packet Phi_(2*b*q^j)(2), a factor of 2^a+1; the identity is valid even if it has a factor5. If W=0 and its forest has at most one leaf, Q_q>1 is 5-free and must itself be a prime root of a pure unary chain. For any odd n>=3 let S_n=(Q_n-1)/x, where Q_n=(x^n+1)/(x+1). S_n is odd and S_n+1=x Q_(n-2). Along the forced downward chain from Q_n=1+x S_n, the next M-1 steps repeatedly halve the even successor: labels 1+2^i S_n, i=M,M-1,...,1. The last label's successor is 2^(M+1)Q_(n-2), so the chain then reaches Q_(n-2) (unless n=3, when it stops). Thus it reaches the whole Q_3 block, and all integers

    1+2^i(x-1), 1<=i<=M,

must be ordinary primes. If j>=2 then M>=3b. Pick ANY prime r dividing 2^b+1. Since b is a power of2, ord_r(2)=2b, and 2^M=-1 modulo r because q^(j-1) is odd. The label with i=2b-1 is divisible by r and greater than r (it is >=2x-1>2^b+1). This is impossible. The argument includes r=5 and b=1; it does not assume r is an ordinary root or that a Fermat number is prime. Consequently a pure selected packet with j>=2 cannot have at most one leaf. If additionally q=3 and b>=8, its pure H=2M and its ratio F=(1+2^-M)/(1+2^-3M)<1+2^-M<4/3 force each leaf exponent h>=M+1 (3-free, odd h). Hence there can be only one leaf. For j>=2 it is impossible by the same collision. The squarefree j=1 case follows from the preceding forced-parent report for k>=3. This latter corollary is an optional reuse of that report; it is not necessary for the cap below.

## 5. Effective bound for selected one-leaf packets, without bounding X, e, or the largest prime (M)

Fix a nonnegative integer W0. Assume ONLY the base packet Q_1=2^b+1 and, for every q^j exactly dividing u, the maximal prime-power packet Q_q just defined have at most one leaf and W<=W0. The other cyclotomic packets have no restrictions on charge, leaves, vertex count, depth, or size. Total X is NOT assumed bounded. The base and selected packets are disjoint in ordinary support by the exact balance (only 5 may be shared at the source). We prove that a has a computable uniform upper bound depending only on W0.

### Separation lemma (previous rational-ray theorem, here specialized to a single complete path)

For any nonnegative budget W and rational target T>1 of even reduced denominator, there is a computable positive rational delta(W,T) such that every empty or one-leaf ordinary prime forest of total vertex t<=W has |F-T|>=delta(W,T). At a path prefix of ratio f!=T put d=|T-f|/2. If f>T, stop. Otherwise any extension whose final ratio has distance <d must have first new label p<=1+4f/(T-f), by the telescoping chain bound (p+1)/(p-1). The possible extensions within this finite range are exact primes of the form 2^h5^t-1 at the empty prefix, or 2^h5^t p_last-1 otherwise. The finitely branching search terminates: an infinite branch would have f increasing to T, and would eventually have t=0 at every step. Write p_i=2^h_i p_(i-1)-1, B_i=sum h_i. Its limiting ratio is a rational finite-prefix factor times p0/(p0-S), S=sum 2^-B_i. If this is rational then the binary word with ones at B_i is eventually periodic. A whole period gives a fixed affine map x->2^k x-c, a permutation modulo any starting odd prime on the periodic tail. Starting at that prime, a later strictly larger label is divisible by it, contradiction. By König's lemma the search tree is finite. The minimum of all positive d is the required separation; omitted continuations and stopping prefixes are covered by their node d. This is the prior rational-ray argument (rational_ray_20261202 report, its M1/M2). The new code specializes it to full paths and computes different rational targets. No assumed finite cutoff on the actual paths is used. No new Lean acceptance is claimed.

### Bound b

For the base packet put R=1+2^-b, U=RF=2^(H-b)5^W. Since e>=41 and 8 does not divide e, D5 contains the fixed tree for e odd,2 mod4 or4 mod8, so F(D5)>=320/313. Thus F(base)<313/160. If b>=8 then 1<U<2, so W>=1 and U=T_W=5^W/2^floor(log2(5^W)). Hence |F-T_W|<2*2^-b. Apply the finite collection of separations for 1<=W<=W0. This gives a computable bound B0(W0) on b (round down to a power of2), with b<8 if W0=0. No upper bound on the other packets used.

### Bound M, then each maximal prime power

For a selected Q_q put R=(1+2^(-Mq))/(1+2^-M), U=RF=2^(H-M(q-1))*5^W. Then 1/(1+2^-M)<U<2. If W=0, Section 4 forces j=1, so M=b is already bounded. If W>=1 and U<1, then U<=T_W/2; thus 2^-M>1-T_W/2, bounding M. Otherwise U=T_W, and |F-T_W|<2*2^-M, bounding M by separation again. Together these yield a computable finite M0(W0).

For each remaining M<=M0, 0<=W<=W0, enumerate the finitely many U=5^W/2^z with z>=0 and 1/(1+2^-M)<U<2. Put V=U*(1+2^-M)>1; its denominator in lowest terms is even, since its numerator is odd and its denominator is 2^(z+M). Also V<3. The exact equation now reads

    F=V/(1+2^(-Mq)),  |F-V|<3*2^(-Mq).

Hence the separation delta(W,V) bounds Mq=b*q^j uniformly by some N0(W0). This bounds the largest odd prime factor and its multiplicity without assuming either of their bounds or a bound on their number. Since every maximal q^j<=N0, u divides lcm(1,...,N0). We conclude

    a <= B0(W0)*lcm(1,...,N0(W0)).

All selected-packet assumptions are essential to this established proof. Neither the uniform one-leaf property nor a fixed local W0 is known for all original H2 solutions. The theorem is a genuine uniform a cap for this subclass, not a claim of a proof of unrestricted H2.

## 6. Exact evaluated caps and complete W0<=3 subclass exclusion (C)

`packet_path_cap.py` and `verify_packet_path.py` implement the separation searches independently: DFS enumerating smooth multipliers versus BFS scanning odd candidate labels and factoring the quotient. They agree on all 98 certificate rows over W0=0,1,2,3 (45 distinct (W,target) pairs; 212 nodes,167 edges across the 45 rows, maximum examined label bound2203). No arbitrary label or depth cutoff was used. The computed conservative caps are:

| W0 | B0 | M0 | N0 | B0*lcm(1,...,N0) |
|---:|---:|---:|---:|---:|
| 0 | 4 | 4 | 9 | 10080 |
| 1 | 8 | 9 | 16 | 5765760 |
| 2 | 8 | 9 | 16 | 5765760 |
| 3 | 8 | 9 | 16 | 5765760 |

For W0<=3, use stronger simultaneous condition b*q^j<=16 for each odd q^j. Original H2 excludes b=4,8 via its dyadic filters, so b=1 or2. Enumerate all u made from the allowable maximal prime powers. Use prior X>=21 => a>=48, and original a mod6,10,14 restrictions; only a=70 and210 survive. In both cases 14|a and a/14 odd, hence 2^14+1=5*29*113 divides 2^a+1. Both 29 and113 are primes, and both p+1 contain3; this violates unique ordinary supply. Thus the original H2 subclass with selected one-leaf packets and W0<=3 is completely empty, not just an additional finite exponent sieve. Derive the bound before enumerating the final finite residual. The remaining exact H2 solutions, if any, must violate the selected-path assumption or the local charge-three cap. This alone does not settle general finiteness.

## 7. Reproduction, limitations and sources

Python 3.10+ stdlib only. Run `bash RUN.sh`. Exact reports verification.json, independent.json, small_budget.json, packet_path_cap.json, packet_path_independent.json. SHA256SUMS generated from the saved proof and executed sources/logs. Earlier `half_one` outputs reproduced byte-for-byte; small-budget and path calculations independently verified. `gap23_10000.json` is explicitly exploratory, not a closure certificate for charge2/3 when 3 present. Lean/lake absent, no new kernel acceptance or axiom audit. No official assignment, submission, lease, beat/note changes. Original H2 remains open, in particular arbitrary multi-leaf selected packets with unbounded charge. No literature-wide priority claim.

Sources: exact target/parent and shared ledger; previous rational-ray theorem in `rational_ray_20261202/README.md`, especially M1/M2; earlier transfer20_b4 report for X>=21; forced-parent report (optional corollary only). External literature context: [Erdős #1052](https://www.erdosproblems.com/1052) (open global problem); S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf (chain method only). A December 1, 2026 reported near-squarefree result concerns principally square/cube cases and does not establish this H2: https://vibemathlab.com/news/erdos-problem-1052-unitary-perfect-cube-case-lean-2026-12. Its reported formal checks were not independently built here and are not proof inputs.
