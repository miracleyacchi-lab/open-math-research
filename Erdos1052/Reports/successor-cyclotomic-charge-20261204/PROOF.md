# Erdős 1052 — cyclotomic packets of a genuine signed root's successor

2026-12-04 JST. M: paper proofs. C: executed exact arithmetic checks. O: original H2 remains OPEN. No bound on a,e,X, number of ordinary vertices, root-tree depth, branching, or ordinary prime size is assumed. The new theorem treats the exact alternative in which the five-free signed half B_s is itself prime; it is not an assertion that this alternative covers all H2 solutions.

## 1. Domain, prior work and exact successor

Assume original H2 with odd e>=41 and the exact balance
    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where P consists of distinct ordinary primes outside {2,5}. Ordinary supply is unique, so different actual ordinary roots have disjoint complete descendant forests. Write h_p=v2(p+1), w_p=v5(p+1), F(S)=prod_(p in S)(1+1/p). For the binary-source forest D2, the inherited conclusions give a=2s, s odd, gcd(s,15)=1, F(D2)<3/2, all ordinary binary labels1 mod3, v5(2^a+1)=1 and X=1+sum_D2 w. The isolated vertex 3 belongs to the five source. Define the actual signed factors, for every d|s,
    chi(d)=(-1)^((d^2-1)/8),
    B_d=2^d-chi(d)2^((d+1)/2)+1,
    C_d=2^d+chi(d)2^((d+1)/2)+1.
B_d is five-free and C_d contains exactly one five. Prior signed transport gives B_d|B_s and C_d|C_s. Every divisor of s is 1 or3 mod8. The prior mandatory-core certificates exclude exponent primes3,5,11,17,19, so s>=41. The exact mandatory parent locks used here are parent(7)=13, parent(13)=103, parent(31)=61; in the 1951 alternative only, parent(73)=1459. These are inherited proven inputs, not new certificate executions of their original proofs.

Starting ledger blob 488c1bc9048ede7855d9953ca3a5efa67e140bab. Exact H2 unchanged (../../Research/legacy/phase9/target_H2.txt, b4cacd7f1dd8fc29de375938c713eb77fdb3a623). Reviewed latest ledger including the concurrent signed-leaf-gap proof entry, order-affine-dispersion (fc24a123d01134f8473623c91871e302bcf83c6c), primitive-signed-charge (d0d4802d39aef422569d100cdcaa851713fbc28a), squarefree-signed (7d0e81998eb2d861edd3992290012457a60d8e5c), charged-core (9c55874aa837df777686af5d631773e6876d428d), aggregate-affine (11483b3c730edad534ae9e5ec48d38e15d2c4cc5), support-cuts/PATH_PLATEAUS (ab66c9229bf1c9bb258f9c2d812a2ed1119ae129), MULTIRAY_BARRIER_AND_ENDPOINT_FINITENESS (9e4f688fb97c588041e47895909d3de1155d86fd), global-followup proof/verifier (44ede3b6859dab5d38731eff84aac547d54fc6b7 / 2d69926ddf36c2fe471e7ea3e2943d8b133c159a), and first-high-frontier verifier excerpt. The previous transfer-no-carry and pure-Mersenne-leaf machinery is reused, not counted as new. The new domain of application is the actual SUCCESSOR of a prime signed root, with 3-power and 2-power levels separated from the remaining exponent. No exhaustive historical reproof or literature-priority assertion. Public problem status confirmed from search results for https://www.erdosproblems.com/1052 and the Formal Conjectures theorem; still open. No external analytic theorem is needed below.

Suppose B_s is prime. It is then an actual binary root, and s must itself be prime: if s composite, a proper prime divisor q>=41 gives 1<B_q<B_s and B_q|B_s, contradiction. This is a genuine alternative, not an assumed bound on root count. Put m=(s-1)/2, sigma=-chi(s). The exact successor formula is
    B_s+1=2Q(m), Q(j)=2^(2j)+sigma*2^j+1.           (1)
If s=3 mod8, sigma=+1, m odd (m=1 mod4). If s=1 mod8, sigma=-1, 4|m. Write m=2^r3^k u, gcd(u,6)=1, n=2^r3^k. In the plus case r=0 and k>=1: if k=0, Q(m) is divisible by7 (ord_7(2)=3), repeating the mandatory supply of7 by13, since B_s>13. Hence n>=3 in the plus case, and n>=4 in the minus case. In either case Q(m) is odd and coprime to 3 and5, by its polynomial values at the relevant parity mod3 and absence of order3 or6 in the group mod5. It is squarefree by exact ordinary supply. In particular B_s itself has h=1,w=0. Let W_B=sum w over its complete tree, including B_s itself.

## 2. Genuine third-level packets

For every d|u put
    A_d=prod_(v|d) Q(nv)^mu(d/v).
Here mu is the Mobius function, and Q uses the fixed sign of (1). All Q(nv) divide Q(m), since u/v is odd and coprime to3. This can also be proved from the following order criterion. Every prime p|Q(m) has
    ord_p(2)=3^(k+1)*d_p                 (plus, r=0),
    ord_p(2)=2^(r+1)*3^(k+1)*d_p         (minus),
for some d_p|u. For plus, the order divides3m but not m; for minus, 2^m has exact order6 mod p, so the 2-adic order part is r+1 and the 3-adic part k+1. The exclusion of p=3 makes these exact statements (the factors 2^m-1 or 2^m+1 cannot share p with Q). For any v|u, p divides Q(nv) iff d_p|v. Squarefreeness of Q(m) means each such occurrence is once. Mobius inversion therefore makes A_d exactly the product of the genuine ordinary children of B_s with d_p=d. The complete trees of the primes in these factors are disjoint within the SINGLE actual solution. This is not simply a formal factorization of integers with unrestricted repeated primes. All A_d are positive odd and their product is Q(m).

Let S_d be the entire ordinary forest below the primes of A_d, H_d=sum_S h, W_d=sum_S w, F_d=F(S_d). Exact cancellation yields
    A_d F_d=2^H_d 5^W_d,    1<=F_d<3/2,
    W_B=sum_(d|u) W_d.                                   (2)
With D_d=2n phi(d) define f_d=A_d/2^D_d. For R=rad(d), c=d/R, b=nc, epsilon=mu(R), x=2^(-b)<=1/8, use the exact normalized Mobius identity
    f_d=prod_(j|R) (1+sigma*x^j+x^(2j))^mu(R/j).
This follows since sum_(v|d) v mu(d/v)=phi(d), and the nonzero terms have v=cj. Note that epsilon is mu(rad(d)), NOT mu(d) when d has square factors.

Separate the j=1 factor g=(1+sigma*x+x^2)^epsilon. Each other j is an odd integer >=5 (prime factors of u are >=5), and 1-y<1+sigma*y+y^2<1/(1-y) for 0<y<=1/8. The same holds for its reciprocal. The rest E=f_d/g therefore satisfies
    1-S<=E<=1/(1-S), S=x^5/(1-x^2)<x^3/2.
This is the finite complement-product inequality applied to the sum over ALL odd integers j>=5, not a cap on omega(u).

For either leading sign,
    1-x<f_d<4/3.                                      (3)
If sigma*epsilon=+1, then g>=1+x-x^2 and g<=1/(1-x), so g(1-S)>1 for x<=1/8. If sigma*epsilon=-1, then g is either 1-x+x^2 or (1+x+x^2)^-1=(1-x)/(1-x^3). In both cases 1-x+x^3/2<=g<=1-x+x^2<1, so g(1-S)>1-x. Moreover
    f_d <= (1-x+x^2)/(1-S) < 1-2x/3                  (4)
in this negative-leading case: x/3-x^2 >=5x/24 > S for x<=1/8. The common upper bound (3) follows from f_d<=1/((1-x)(1-S))<4/3. Since D_d>=6, (3) also proves A_d>1, so each packet is nonempty.

## 3. All packets are charged in the plus branch; a pure-exception count in the minus branch

If W_d=0, then by (2) the number f_d F_d is a power of2 in (7/8,2), hence equals1. Positive leading sign is impossible because f_d>1 and F_d>=1. For negative leading sign, (3),(4) give
    1/(1-2x/3)< F_d <1/(1-x).                          (5)
Every vertex of S_d is pure, so all its terminal leaves are Mersenne primes ell=2^h-1, h an odd prime (h>=3 because 3 is outside D2). Every such h>b because its own abundance factor 1/(1-2^-h)<=F_d. Distinct leaves have distinct h. Partition the forest into upward paths by choosing one child at every internal vertex; each path starts at a distinct true leaf. If its successive labels are p,p', then p'-1>=2(p-1), and telescoping bounds its abundance by (ell+1)/(ell-1)=1/(1-2^(1-h)). Hence the product of all paths is at most 1/(1-sum_leaves 2^(1-h)) whenever the sum<1.

In the plus branch b is odd, so all h>=b+2. Summing over ALL odd integers h>=b+2 gives sum<=2x/3, contrary to (5). This proves **W_d>=1 for every d|u in the plus branch**, including d=1, and
    **W_B>=tau(u)**.                                  (6)

In the minus branch b is even; the same argument if h=b+1 is absent (all other odd h>=b+3) gives sum<=x/3, again impossible. Thus a pure packet forces the actual Mersenne prime leaf 2^(b+1)-1, with b+1 prime. Its leading sign must be negative, so epsilon=+1, i.e. omega(d) is even. Every packet with odd omega(d) is charged. Two pure packets with the same c=d/rad(d) have the same forced leaf, and are disjoint by (2); impossible.

The base d=1 is charged even in the minus branch. Otherwise H_1=2n and (5) gives every pure leaf height>n, so two such leaves would exceed the entire dyadic budget. There is at least one leaf, hence the complete forest is one unary prime chain and its sole root Q(n)=2^(2n)-2^n+1 is prime. Successive unary parents read downwards are
    q_j=2^(n-j)(2^n-1)+1, 0<=j<=n-1.
Indeed v2(q_j+1)=1 for j<=n-2 and q_j+1 has no five part since 4|n. In a pure unary forest, this forces its sole child q_(j+1). For n=2^r3^k (r>=2) we have 5 not dividing n. If n>=10, 2^n-1 is a nonzero residue mod11 since ord_11(2)=10, and one of 2^i (1<=i<=10) equals -(2^n-1)^-1 mod11. The corresponding q_(n-i)>11 is divisible by11, contradiction. For n=4,8 the same witnesses are respectively i=3,4; directly checked. Thus W_1>=1, with no bound on r,k.

Define Z_-(n,u) to count those c|u/rad(u) for which there exists d>1 dividing u with d/rad(d)=c and omega(d) even, and both nc+1 and 2^(nc+1)-1 are prime. The preceding argument proves
    **W_B>=tau(u)-Z_-(n,u)**, Z_-<=tau(u/rad(u)).
Moreover W_1 and each packet at d=q^j>1 (omega(d)=1) are charged, giving
    **W_B>=1+Omega(u)**.                              (7)
For squarefree u, Z_-<=1; if u is a prime power or u=1 then Z_-=0. These statements control all d with arbitrary multiplicity, not just squarefree u.

There is also strict positive cost along ANY proper divisor step of the genuine successor subsources. For n*v | n*t with v|t|u and t>v, the normalized quotient is (1+sigma*y+y^2)/(1+sigma*x+x^2), x=2^(-nv), y=x^(t/v)<=x^5. For minus sign this ratio is >1 and <4/3, so zero charge would give a power of2 in(1,2), contradiction. For plus it is in(1-x,1-2x/3), because (1-2x/3)(1+x+x^2)>=1+x/3>1+2x^5. A zero-charge quotient then satisfies (5) and has b=nv odd, impossible by the same Mersenne tail. Consequently charge strictly increases at every such step. This proves (7) also directly via a prime-factor chain; not an assumption of prime quotients.

In original odd-e H2, the prior transfer-no-carry theorem proves W_C>=4 for the other signed half, including its direct five contribution, so W_B<=X-4. Thus B_s prime implies
    X>=4+tau(u) in the plus branch,
    X>=4+max(1+Omega(u),tau(u)-Z_-(n,u)) in the minus branch.
For ANY actual H2 solution, violation of the appropriate necessary condition implies B_s is composite. This newly links the binary transfer to the divisor structure of (s-1)/2, even when s is a single prime. It does not bound the powers 2^r3^k, the primes dividing u, or X itself. If one does not use the prior W_C>=4 input, the proved W_B inequalities themselves give the weaker X>=1+W_B.

## 4. Actual successor collision certificates, valid for arbitrary u

Independently of the cost estimates, each Q(n) divides Q(m) for EVERY odd u coprime to3. A prime divisor p of Q(n) must be a child of B_s in the actual solution. Thus a single certified path to an already supplied ordinary prime, or an ordinary square factor of a successor, excludes the entire valuation class (r,k), with no size restriction on m or u. Use arrows below from actual parent to child (decreasing labels).

Plus sign, r=0:
- k=0: 7 divides Q(1), parent(7)=13 not B_s.
- k=2: 262657 ->11 ->3.
- k=3: 2593 ->1297 ->11 ->3.
- k=1 in the 1951 alternative only: 73 divides Q(3), parent(73)=1459 not B_s.
Hence s=3 mod8 and B_s prime implies k not in {0,2,3}; in the 1951 alternative k>=4. In the 487 alternative k=1 is not excluded here.

Minus sign, r>=2: the following pairs (r,k) have exact witnesses:
(2,0) 241+1 divisible by 11^2;
(2,1) 433 ->7, clashes with13;
(2,2) 33975937 ->31, clashes with61;
(2,3) 1297 ->11 ->3;
(2,4) 26232337 ->11 ->3;
(3,0) 97+1 divisible by7^2;
(3,1) 577+1 divisible by17^2;
(3,3) 10369 ->17 ->3;
(4,0) 193 ->97 with 7^2|98;
(4,1) 1153 ->577 with 17^2|578;
(5,1) 3457 ->7, clashes with13;
(6,0) 769 ->7, clashes with13;
(6,1) 17047297 ->2287 ->11 ->3;
(7,1) 18433 ->13, clashes with103.
Every initial p divides the exact Q(n) by integer modular comparison; every listed label and ordinary square prime checked by complete trial division, and all indicated divisibilities checked. Since 3 is already sourced by 5^e+1, reaching3 is impossible. Actual B_s>=2^41-2^21+1>1459, so it cannot be the old locked parent in any row. These are certificates for complete infinite residue/valuation classes, NOT merely an enumeration of small s. No claim that all other classes are impossible.

## 5. Verification, unsuccessful auxiliary approach, and remaining work

Ran audit.mjs twice in the JavaScript runtime; outputs identical. The first draft of the regression used mu(d) instead of mu(rad(d)) to decide the leading sign in the actual-normalization check, correctly failed on a repeated divisor, and was fixed before the retained two runs. The mathematical formula uses mu(rad(d)) throughout. Actual exact counts: 1904 normalization envelope endpoints, 1428 divisor quotient intervals, 243 full successor packet partitions, 567 primitive normalization checks, 48 base unary modular witnesses, 18 actual source-obstruction rows, 21 path divisibilities and 44 trial-prime checks, 667 divisor-count controls. Some indices in the arithmetic regression are synthetic; the tests are not an enumeration of actual H2 solutions or a proof by extrapolation. Saved [audit.mjs](audit.mjs) blob 26e49dd051c51088d434b00a0212c55bac04dad3, [verification.json](verification.json) blob ee9d39e8ed86123ed9cf1183d71fb47e56141e69, both exact readback. Reproduce with node audit.mjs. No floating-point comparisons in these tests.

An additional exploratory exact prefix optimization was actually run in the local Python container at B=10^5 and 10^6, with D=2B, using exact descendant closures, leaf-mask DP, mandatory parent locks, rational log upper weights and an unrestricted upward-path tail. It attempted to obtain NEW absolute parent caps for the mandatory primes. At B=10^6 the upper log-envelope on scale10^18 was 407241685758740132 (487 branch) and 405588997950201462 (1951 branch), above required lower values 405465108107709634 and 405465108108164381 respectively. Only previously known parent locks were recovered; no additional mandatory labels or parent bound were established. That auxiliary approach is NOT used in the new theorem. Local exploratory script/results are not separately uploaded here, and no completed global-prefix exclusion is claimed.

Local command-v lean returned no executable. No new Lean kernel verification, axiom audit, official checker acceptance, formal submission, assignment or old-repository change. The original H2 and Erdős #1052 remain OPEN. The new theorem proves exact constraints for the actual single-root B_s alternative; for composite B_s, the successor of the product B_s is not the successor of an ordinary prime, and the argument cannot be applied. In particular large prime s with B_s composite, large 2^r3^k u in the surviving prime-B_s alternative, and unbounded X, even-e branches all remain. No uniform a/e/X/q upper bound is established. Further work must handle the genuinely multi-root alternative, and bound the remaining successor orders or obtain an all-size contradiction, not assume that B_s is always prime or that the remaining complexity is bounded.
