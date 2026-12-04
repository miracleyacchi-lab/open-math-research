# Erdős 1052 — the five-free signed half determines the entire binary exponent; residual core of the five-bearing half

2026-12-04 JST. M: elementary paper proof; C: executed exact integer arithmetic controls; O: original H2 remains OPEN. No assumed upper bound on a,e,X, leaves, exceptional vertices, prime sizes, or the number of source roots. The main new results are exact constraints on two halves of the actual binary source, rather than bounds obtained by inserting unproved structural parameters.

## 1. Domain and provenance

Assume the exact FiveSupport balance
    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,                 (E)
with positive a,e and a finite set P of distinct ordinary primes other than 2,5. Ordinary valuations give complete downward closure and unique incoming supply, including both source integers. Ordinary roots are their ordinary prime divisors. Edges from an ordinary parent to ordinary children strictly decrease labels. Thus distinct actual ordinary roots have disjoint complete descendant trees. Let D2,D5 be the two full forests, h_p=v2(p+1), w_p=v5(p+1), F(S)=prod_(p in S)(p+1)/p, X=v5(2^a+1)+sum_D2 w_p, Y=sum_D5 h_p. Exact cancellation gives
    (1+2^-a)F(D2)=5^X/2^Y=T,    (1+5^-e)F(D5)=2/T,
    1<T<2, Y=floor(log2(5^X)), X<=e, sum_D2 h=a-Y, e=X+sum_D5 w.
We restrict to odd e. Then 3 is an isolated source leaf of D5 and every other ordinary vertex is 1 mod3. Consequently F(D2)<3/2. Odd a duplicates the incoming 3, and 4|a makes the 5-free source 2^a+1=2 mod3 although every ordinary root is 1 mod3. Therefore a=2s with odd s. If 5|s, 41 divides 2^a+1 and its successor supplies 3 again. Hence 5 does not divide s and v5(2^a+1)=1 (ord_25(2)=20).
For original H2 e>=41 we have s>=7: at s=1 or3 the binary closure has X=1 (respectively empty or {7,13}), hence Y=2, D5={3}, e=1. The value s=5 is excluded. The new proofs in Sections 2–5 in fact apply to every odd-e E balance with s>=7, not just H2.

Starting ledger blob 4db77c5123cff8bccbf46e3b21a38e7bad14b2c6. Consulted current [support-antichain](../support-antichain-20261204/PROOF.md) (8e9af005b6cfb4d0af46c1373075769100280f10), [transfer-spacing](../transfer-spacing-20261204/PROOF.md), [entropy-packet](../entropy-packet-20261204/PROOF.md), archived [multiple rays](../../Research/legacy/phase9/prior_notes/multiple_rays.md), [multiray barrier](../../Research/2026-12-01/resume/task1/MULTIRAY_BARRIER_AND_ENDPOINT_FINITENESS.md), [charged-core](../../Research/2026-12-02/charged-core/README.md), [signed divisor-chain-cap](../../Research/2026-12-02/divisor-chain-cap/README.md) (0f6d385ab24cdeae99ad3e9ad63dabec7de78088), [matched-transfer](../../Research/2026-12-02/matched-transfer/README.md) (f500e493a276cef3441bc69f39aac1b54ca1457a), [primitive-radical-gap](../primitive-radical-gap-20261204/PROOF.md), [all-packet-cut](../all-packet-cut-20261204/PROOF.md), [transfer-no-carry](../../Research/2026-12-02/transfer-no-carry/README.md), and joint-budgets/STRICT_GROWTH. Earlier charged-core concerns the ENTIRE binary source; earlier signed divisor chain proves positivity for at least one of two quotients and supplies a Mersenne-leaf criterion for a zero-charge quotient. The present result locates the full exponent core in ONE specific signed half, and classifies the omitted part in the other by forcing a collision between two disjoint quotient forests. The inherited arithmetic is rederived below; no literature-wide novelty or exhaustive line-by-line reproof of the entire archive is asserted. Public original problem https://www.erdosproblems.com/1052 was checked and still lists it open. Exact original H2 unchanged, ../../Research/legacy/phase9/target_H2.txt. No external analytic theorem is needed in the new arguments.

## 2. Genuine signed factors and divisor intersections

For odd d|s put A_d^eps=2^d+eps*2^((d+1)/2)+1, eps=+1 or -1. They are positive odd, coprime, and their product is 2^(2d)+1. Define the completely multiplicative sign on odd integers
    chi(k)=(-1)^((k^2-1)/8).
The signed divisibility is A_d^eps | A_(dk)^(eps chi(k)) for odd k. Indeed modulo A_d^eps write x=2^d,y=2^((d+1)/2); x^2=-1, x+eps*y+1=0. Reduction of x^k+eps chi(k)y x^((k-1)/2)+1 for the four odd residues mod8 gives either x+eps*y+1 or -x-eps*y*x+1, both zero. Since A_1^+=5, the 5-bearing factor is C_d=A_d^chi(d), the 5-free factor B_d=A_d^(-chi(d)), with v5(C_d)=1 throughout d|s. Divisor transports preserve B and C separately. In particular B_1=1,C_1=5,B_3=13,C_3=5.

Every B_d divides B_s and is 5-free, and all its ordinary prime factors must be 1 mod3. Thus B_d=1 mod3. Calculating B_d mod3 from its sign and the parity of (d+1)/2 gives
    **EVERY d|s is 1 or 3 mod8.**                            (1)
In particular the sign of B_d is minus for d=1 mod8, plus for d=3 mod8; C_d has the opposite sign.

Each ordinary p|B_s C_s has ord_p(2)=4d_p for an odd d_p|s. For any d|s, p divides 2^(2d)+1 exactly when d_p|d. Since B_d|B_s, C_d|C_s and the latter are coprime, membership in the matching signed factor is equivalent to d_p|d. All ordinary factors are squarefree because they divide the genuine source. Consequently, for d,t|s and g=gcd(d,t),
    gcd(B_d,B_t)=B_g, gcd(C_d,C_t)=C_g.                    (2)
This follows from the order criterion for every ordinary prime, and v5(C_d)=1. Crucially, these are assertions inside a single actual balance, not hypothetical independent prime forests from unrelated solutions. Distinct root prime sets of signed quotients have disjoint complete descendants.

For any genuine signed factor or signed quotient Q, denote by S(Q) the full ordinary descendants of its ordinary prime divisors and W(Q)=v5(Q)+sum_(p in S(Q))w_p. If Q is a quotient of two C factors, v5(Q)=0; for a B factor it is always zero. In either case exact cancellation gives
    Q F(S(Q))=2^H 5^W,  H=sum_S h_p,
with 1<=F(S(Q))<3/2. Charges add over disjoint root factors, retaining direct v5 contributions separately.

## 3. A local zero-charge quotient forces a specific leaf

Let d|t|s, d>=7, t>d, and use either Q=B_t/B_d or Q=C_t/C_d. Suppose W(Q)=0. Set x=2^(-(d-1)/2)<=1/8, y=2^(-(t-1)/2)<=x^3/2. With f_d^eps=A_d^eps/2^d=1+eps*x+x^2/2, the normalized quotient is R=Q/2^(t-d)=f_t^(eps_t)/f_d^(eps_d). Direct rational inequalities give
    1-x < R < 1/(1-x).
For the lower bound, (1-x)f_d^+=1-x^2/2-x^3/2<1-y<=f_t^eps. For the upper bound, (1-x)f_t^+<1-x+x^2/2=f_d^-, using y+y^2/2<=x^3/2+x^6/8<x^2/2. Thus U=R F(S(Q))=2^(H-(t-d)) belongs to (7/8,12/7); necessarily U=1 and H=t-d. If eps_d=-1, then f_t^eps>f_d^- because y<=x^3/2<x-x^2/2, so R>1 and U>1, contradiction. Hence eps_d=+1.

For that sign the pure forest product F=f_d^+/f_t^eps satisfies
    1/(1-2x/3) < F < 1/(1-x).                           (3)
The upper bound follows from the lower bound on R. For the lower, (1-2x/3) f_d^+ - f_t^+ >= x/3-x^2/6-5x^3/6-x^6/8>0 when 0<x<=1/8.

All leaves of the quotient forest have label 2^h-1; since their labels are primes >5 and 1 mod3, h is an odd prime >=3. A leaf factor 1/(1-2^-h) is <=F, so (3) implies h>(d-1)/2. Partition the entire forest into disjoint upward paths by selecting one child at each internal vertex. Every path starts at a distinct actual leaf ell, and its product is <=(ell+1)/(ell-1) because the next label is >=2ell-1 and the bound telescopes. This does not require the tree to be unary or bounded in size. If the leaf at h=(d+1)/2 is absent, all leaves have distinct odd exponents h>=(d+3)/2. Hence sum_leaf 2^(1-h)<=2x/3 by a geometric series over odd exponents. Their path-product bound gives F<=1/(1-2x/3), contradiction. We obtain
    **W(Q)=0 implies the denominator half is A_d^+, and the true leaf
       L_d=2^((d+1)/2)-1 occurs in S(Q) and is prime.**    (4)
In particular (d+1)/2 is an odd prime, d=1 mod4, and by (1), d=1 mod8.
This Mersenne-leaf criterion is inherited from the signed divisor-chain work; the following uses it across independently nested/dividing actual signed factors.

## 4. Strict charge growth of the five-free half, and its exact exponent core

**Theorem A.** For every d|t|s with t>=7, d<t, the quotient B_t/B_d has positive five-charge.

For d>=7, a hypothetical zero-charge quotient forces the denominator B_d to be A_d^+ by (4), hence d=3 mod8 by (1). But (4) requires d=1 mod8. This contradiction is independent of X, e, and all forest sizes.

For d=3, B_d=13 and its full tree {13,7} is pure, of product16/13. In the actual forest, the quotient trees of B_t/13 are disjoint from this tree, so their product is <(3/2)/(16/13)=39/32. Since t>=9 and f_3^+=13/8, the normalized quotient R is in (1/2,2/3): f_t^eps lies between 15/16 and 1+1/16+1/512. With W=0, RF would be a power of 2 strictly between1/2 and1. Impossible.

For d=1, B_d=1. We need W(B_t)>0 for every t>=7, t|s. If W(B_t)=0 and B_t=A_t^+, its normalized product U=f_t^+ F belongs to (1,2), impossible for a power of 2. If B_t=A_t^-, its U is a power of 2 in (7/8,3/2), hence U=1,H=t. Put m=(t-1)/2. F=1/f_t^- gives every pure leaf h>=m+1, because 2^-h<=1-f_t^-<2^-m. Since 2(m+1)>t, there is precisely one leaf and the entire nonempty forest is one unary chain. Its root B_t must itself be prime. This is impossible by the following rederivation of the archived minus-half arithmetic. By (1) the minus B_t means t=1 mod8, m=0 mod4 and m>=4. Put z=2^m. The first odd successor part is q_0=z^2-z+1, and q_j=2^(m-j)(z-1)+1 for 0<=j<m are odd, 1 mod5, with q_j+1=2 q_(j+1) whenever j+1<m. A pure unary prime chain requires all these q_j prime. If 5|m, put u=2^(m/5); u^2-u+1 is a proper factor of u^10-u^5+1=q_0, because u^3=-1 modulo that divisor. Otherwise m mod20=4,8,12,16 gives respectively j=1,4,5,4 with 11|q_j>11 (reduce modulo11 using 2^10=1); all such j<m. Thus no pure unary chain exists. This completes Theorem A, including the d=1 and3 cases. The only small-index exception is B_3 itself, which is pure and not within t>=7.

Let R_B be the set of ordinary prime factors p of B_s whose complete descendant tree (including p) has positive sum of w. Define d_B=lcm_{p in R_B} d_p with d_p=ord_p(2)/4. Empty lcm means1. W(B_s)>0 shows R_B nonempty, and d_B|s. By the exact order membership criterion in Section 2, all the positively charged root trees in B_s belong to B_(d_B), so W(B_s/B_(d_B))=0. If d_B<s, Theorem A is contradicted. Therefore the new one-half core identity is
    **s = lcm_{p in R_B} (ord_p(2)/4).**                 (5)
No upper bound on any of these quantities was assumed. For each q^j||s there is an actual charged root p in the FIVE-FREE half with q^j|ord_p(2)/4. This is stronger than the prior whole-source charged-root core. In particular if s itself is prime, the five-free half contains a charge-bearing root of order4s and hence p>=4s+1.

## 5. The five-bearing half: only a single missing exponent prime is possible

We first ensure that the other half has at least one ordinary charged root, without a new unproved hypothesis. W(C_s)>1 for s>=7 in odd-e E. Here is a recheck of the earlier W_c=1 exclusion in transfer-no-carry, not a new claimed result. If W(C_s)=1, all its ordinary rows are pure and f_s F(S(C_s))=5*2^z. For s>=7, f_s in (7/8,145/128], F<3/2, so the ratio must equal5/4. Write m=(s-1)/2. For m>=16, the required F belongs to [2147483648/1718013133, 16384/13107]. Pure leaves are 7,31,127 or have odd exponent>=13: h=11 gives 2047 composite, and smaller odd composite exponents give composite Mersenne labels. The high-leaf path product is <=V=3072/3071 (geometric series). The following exhaustive cases give exact bounds outside the required interval:
- 13 absent: the 7 path, if present, has continuation first vertex>=223 (unary h=1 would give13, h=3 gives55, h>=5 gives>=223; branching other child>=19). Thus upper (8/7)(224/222)(16/15)(64/63)V.
- 13 and31 present: lower (16/13)(32/31).
- 13,103,127 present: lower (128/103)(128/127).
- 13,103 present,31 and127 absent: upper (128/103)(824/822)V, since the next ancestor of103 is >=823 by unary/composite or other high-leaf branching.
- 13 present,31 and103 absent: upper (16/13)(1664/1662)(128/127)(3302/3300)V. The first ancestor above13 is >=1663 (unary candidates25,103,415 unavailable; a branch's other child>=127); above127 it is >=3301 (unary253,1015 composite; a branch cannot use7 already consumed by13 and its other child>=13). Overcounting absent leaf127 is safe.
The forced unary links13->7 and103->13 follow from their factorizations. All five strict rational comparisons were executed again. The finitely many remaining m=3..15 satisfying (1) and 5 not dividing s were exactly factored: s=9,11,17,19,27. Only s=11 has a locally admissible C_s closure (W=3); the others violate ordinary supply or the 3-free condition. Thus W(C_s)>1 across the stated domain. This old fact is reverified here solely as an input to the new core argument.

Let R_C be the ordinary prime factors p of C_s whose complete trees have positive ordinary w, and d_C=lcm_{p in R_C} d_p. It is nonempty because the direct factor5 accounts for exactly one unit and W(C_s)>1. Neither C_1 nor C_3 has ordinary roots, hence d_C>=7. As before all charge-bearing root trees belong to C_(d_C). For any t|s divisible by d_C, the new quotient C_t/C_(d_C) has no direct 5 and zero ordinary five-charge. More generally C_t/C_d has W=0 whenever d_C|d|t|s.

If d_C=s we are finished. Suppose d_C<s, put k=s/d_C>1. By (4) at d=d_C,t=s, d_C=1 mod8 and L_(d_C) is a Mersenne prime. For EVERY intermediate proper divisor d of s divisible by d_C, (4) likewise gives d=1 mod8 and a true Mersenne prime leaf L_d in C_s/C_d.

Suppose k has distinct prime factors q,r. Consider C_(d_C q)/C_(d_C) and C_(d_C r)/C_(d_C). Both have zero ordinary five-charge, so by (4) both complete forests contain exactly the required label L_(d_C) (we need only its presence, not uniqueness of all leaves). But gcd(d_C q,d_C r)=d_C, and (2) says the two quotients have disjoint ordinary source roots. Unique ordinary supply within the SINGLE full solution makes their descendant forests disjoint. This is a contradiction.

We have proved the new exact alternative:
    **Either d_C=s, or s=d_C q^k for one odd prime q and an integer k>=1,
       d_C=1 mod8.**                                      (6)
For every j=0,...,k-1,
    h_j=(d_C q^j+1)/2 is an odd prime, and
    2^(h_j)-1 is a true prime leaf of C_(d_C q^(j+1))/C_(d_C q^j).   (7)
These are distinct disjoint quotient forests. If k>=2, the intermediate d_C q is proper, so q=1 mod8. If q=3 mod8 then k=1. Thus the other half can omit only one exponent-prime power, and only with the indicated simultaneous Mersenne-prime conditions.

There is also a bound on the missing multiplicity in terms of d_C alone, with no bound on q assumed. Put h_0=(d_C+1)/2 (prime). If q!=h_0, let o=ord_(h_0)(q)<=h_0-1. If k>o then j=o is among (7) and h_o>h_0 is divisible by h_0, contradicting its primality. Hence k<=o<=h_0-1. If q=h_0 and k>=2, h_1=(d_C q+1)/2 is prime and q!=h_1. Apply the same argument starting at j=1 to get k<=1+ord_(h_1)(q)<=h_1. The k=1 case is trivial. In particular in every nontrivial residual case,
    **k <= (d_C(d_C+1)+2)/4.**                           (8)
This explicit bound concerns the omitted multiplicity relative to the actual core, not an assumed universal core cap. If s is an odd prime (>=7), d_C>=7 and d_C|s imply d_C=s. Thus BOTH signed halves independently determine that exponent and each has a positive-charge ordinary root with exact order4s. No fixed e or fixed X hypothesis was needed for (5)–(8).

## 6. Consequences and actual remaining gap

For every q^j||s, take the successive signed quotients B_(q^i)/B_(q^(i-1)) for i=1,...,j. Theorem A charges every one positively except possibly the first q=3 layer B_3. All these ordinary root sets are disjoint across distinct prime powers (Section 2), and so are their descendant forests. Therefore W(B_s)>=Omega(s)-1, and W(B_s)>=Omega(s) if 3 does not divide s. This is a side-specific budget independent of the size of C_s. In original odd-e H2, prior independently certified mandatory edge 103->13 excludes 3|s (it would directly source13). The earlier mandatory core also yields a>=38, hence m>=9; at that scale f_s F<25/16 and >125/128, so W(C_s)=2 or3 is impossible for a number 5^W 2^z. Along with W(C_s)>1 this recovers the prior W(C_s)>=4. Using these prior proved H2 inputs gives
    Omega(s)<=W(B_s)<=X-4.
We do not count the earlier multiplicity and charge results as new, only their localization to this one signed half.

At a fixed transfer X the number |R_B| is at most W(B_s), since each selected root tree contributes at least one ordinary five-unit. From (5), product_(p in R_B) d_p>=s, so some d_p>=s^(1/|R_B|), and p>=4d_p+1. Consequently for original odd-e H2,
    max_(p in R_B) p >= 4 s^(1/(X-4))+1.
Here X>=5 by the positive charges on both halves. If X stays bounded while s escapes, at least one charge-bearing root in the FIVE-FREE half escapes, with a quantified order constraint. This refines the previous all-source core reduction; it does not show that such roots are uniformly bounded. No assumption on the number of pure vertices in their descendant trees has been inserted.

The original H2 and #1052 remain OPEN. The 5-free half's charge-bearing root order is the exact remaining target: it suffices to bound those half-orders uniformly, but the present proof gives no such bound. Both fixed-X families with escaping charged root labels and unbounded-X families remain. In the charged half one omitted prime q in (6) can still grow arbitrarily large as far as the current proof goes. Neither an upper bound on all exponents nor termination of the infinite search is claimed.

## 7. Executed verification and sources

Executed audit.mjs using exact BigInt in the JavaScript runtime and archived its actual output verification.json. It checks 185 signed source products,1248 divisor transports,5400 signed gcd identities,378 large-quotient interval checks,189 positive-base forced-leaf inequalities,66 special d=3 checks,250 archived pure-minus arithmetic cases,5 rational pure-charged-half gap comparisons,5 exact small charged closures (one locally admissible, at s=11,W=3),67 direct prime-order membership checks,22000 divisor-intersection controls,135 exponent-order obstructions. The arithmetic controls overlap and do not enumerate all possible H2 solutions. Actual output and code read back exactly: audit.mjs blob a7560332df803f1f0588f3e330ceaa5bb135290a, verification.json blob a609839b7bae0887ea077261caad2aa49e0080ed. Reproduce node audit.mjs. No new Lean kernel check or axiom audit performed; no claim of official proof acceptance or assignment change. No old-repository writes. Public problem status checked through the original problem page, not a claim of literature-wide priority.
