# Erdős 1052 — binary support inclusion without exponent divisibility

2026-12-02 JST. M = mathematical proof, C = exact arithmetic regressions, O = open. **The original H2 unconditional upper bound is not proved.** We extend the earlier odd-divisibility comparison to a different setting: the ordinary binary prime supports can be nested even when the binary exponents are incomparable for divisibility. No assertion of historical novelty beyond the material actually consulted.

At the start of this turn, retrieval of the research index returned HTTP 429, so the latest concurrent ledger/index could not be checked. No further GitHub API calls or writes after that error. The previous local intermediate-cut report was read in full, all eight recorded SHA256SUMS entries were checked, and `bash RUN.sh` reproduced its two independent arithmetic certificates. The charged-core and matched-transfer reports were also consulted. The target remains the original H2, pinned source blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`, upstream parent `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`, as previously recorded. No new claim about the official PR state, no assignment, lease, beat/note or official submission change. Prior gap/odd-divisibility/smooth-family theorems are not counted as new results.

## 1. Exact setup

Consider actual solutions in the original H2, with positive exponents a,e, ordinary primes P (primes other than 2 and 5), each distinct, and exact balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1) 5^e prod_(p in P)p.

Unique ordinary supply follows by comparing prime valuations. Denote by D2(a) the complete downward closure of the ordinary prime factors of 2^a+1, using the ordinary prime factors of p+1 as children of p. Denote the corresponding five-source closure by D5(e). These are disjoint finite forests; edges go from larger to smaller primes, and each vertex is supplied exactly once. Write F(S)=prod_(p in S)(1+1/p), h(p)=v2(p+1), t(p)=v5(p+1), H(S)=sum_S h, T(S)=sum_S t, w(a)=v5(2^a+1). With X=w(a)+T(D2(a)), Y=H(D5(e)), exact cancellation gives

    (1+2^(-a)) F(D2(a)) = 5^X/2^Y,
    (1+5^(-e)) F(D5(e)) = 2^(Y+1)/5^X,
    1<5^X/2^Y<2, H(D2(a))=a-Y.

Thus equal X implies equal Y. The results about chains below assume a>=6, which suffices for every divergent sequence, and includes the original H2 by the previous X>=21 bound. The proof itself does not need that stronger lower bound. All pairs in this report refer to genuine solutions, not arbitrary scalar packets.

## 2. A sub-doubling inclusion forces a single chain (new M)

Suppose two actual solutions have the same X, D1=D2(a1) properly contained in D2=D2(a2), a1>=6 and a1<a2<2*a1. Put

    A=2^a1, u=a2-a1, S=D2\D1,
    B=gcd(2^a1+1,2^a2+1), wi=w(ai).

By equal transfer and exact cancellation,

    H(S)=u, T(S)=w1-w2>=0,
    F(S)=(1+2^(-a1))/(1+2^(-a2))<1+1/A.

Every new vertex p in S satisfies p>A, since its individual factor is at most F(S). D1 is downward closed, so no old vertex can have a new child. An old root that is not a root in the second forest must be supplied by a new vertex; its old children remain unchanged. The roots common to the two actual sources are exactly their common ordinary prime divisors. With the source 5-power included, their product is B, since ordinary supply is squarefree and w2<=w1.

For each p in S let m_p be the product of its old ordinary children, and M_p=5^t(p)*m_p. These child sets are disjoint and cover precisely the old roots which ceased to be source roots. Consequently

    prod_(p in S) M_p = (A+1)/B,
    p+1=2^h(p) M_p prod_(q child of p in S) q.

A leaf of the induced forest on S has p+1=2^h(p)*M_p>A. If there are L such leaves, their product is greater than A^L, but at most 2^u*(A+1)/B. Because u<a1, this is at most A*(A+1)/2<A^2. Thus L=1. The induced nonempty forest is one tree with exactly one leaf, hence a chain. Its unique root is a genuine root of the second binary source. Every other root in the second source is common. Therefore

    p_new=(2^a2+1)/B

is an ordinary prime. This uses the actual ordinary prime supply and the exact integer transfer budget, not just a bound on the two products F(Di).

### Auxiliary prime quotient and residue facts (M)

For positive g<N, g|N, N/g odd, if (2^N+1)/(2^g+1) is prime, then

    N=b*q^j, g=b*q^(j-1), b=2^v2(N), q an odd prime, j>=1.

Indeed a proper nontrivial divisor of N/g would factor the quotient. Write N/g=q prime, g=b*q^s*v with v odd and coprime to q. The cyclotomic quotient is prod_(d|v) Phi_(2b*q^(s+1)*d)(2), and every factor exceeds 1 (each primitive root zeta of index >=2 has |2-zeta|>1). Hence v=1. The standard gcd identity for 2^m+1 and 2^n+1 is 2^gcd(m,n)+1 if the dyadic valuations of m,n agree, and 1 otherwise; this follows by applying the Euclidean algorithm to the exponents (or the multiplicative order of 2 modulo each common prime power).

For odd n>=5, an ordinary prime p=(2^n+1)/3 in an actual forest is impossible if 3 is already supplied elsewhere, e.g. at the source or by another vertex. In fact h(p)=2 and t(p)=0 by reduction modulo 8 and 5. Its ordinary children cannot include 3, nor any q=2 mod3 (which would supply 3 a second time). All are 1 mod3; hence p+1=4*prod(children)=1 mod3, so p=0 mod3, contradicting p>3 prime. The same reasoning rules out any such prime even if it has no ordinary children. The Mersenne number 2^k-1 for k>=3 is not a proper odd prime power: if 2^k=q^j+1 with j even, reduce modulo 8, and if j>1 odd, the factor (q^j+1)/(q+1) is an odd integer >1.

## 3. Complete necessary classification for a close pair (new M)

### Different dyadic valuations

Then B=1. The unique new source root is 2^a2+1 prime, so a2=2^k. If S has one vertex, it has h=1 (because a2 is even and >=8). Thus u=1, a1=2^k-1, and this is the sole possible cross-dyadic form. It is a necessary form, not an assertion of existence of such solutions.

If the chain has at least two vertices, its root p has a new ordinary child p'>A. Since h(p)=1, we have

    2^(a2-1)+1=M_p*p', M_p | (2^a1+1).

If a1 is even, gcd(2^a1+1,2^(a2-1)+1)=1, so M_p=1, making p'=2^(a2-1)+1 composite (the exponent is odd and >1). If a1 is odd, 2^a1+1 has the proper factor 3, so no prime greater than A divides it. Thus p' is coprime to 2^a1+1 and M_p equals the full gcd, 2^g+1 for g=gcd(a1,a2-1). Apply the prime quotient lemma to the odd exponent a2-1=2^k-1. The Mersenne nonpower fact implies that a2-1 is itself an odd prime and g=1. Hence p'=(2^(a2-1)+1)/3. But 3 is already supplied by p+1, since a2 is even and p=2^a2+1=2 mod3. The auxiliary residue obstruction contradicts the existence of p'. Therefore any close cross-dyadic pair has exactly one added vertex and necessarily a1=2^k-1, a2=2^k, with 2^(2^k)+1 prime.

### Same dyadic valuation

Put b=2^v2(a1)=2^v2(a2) and g=gcd(a1,a2). Then B=2^g+1, and the prime quotient lemma yields

    a2=b*q^j, g=b*q^(j-1), a1=g*t,
    q odd prime, t odd, q/2<t<q, gcd(t,q)=1.

In particular q>=5. This is a necessary form for ALL close same-dyadic nested-support pairs, not an assumption that a1 divides a2. If the odd part of a2 has two distinct prime factors, this close inclusion is impossible.

## 4. Prime-to-prime extensions force consecutive odd prime exponents (new M)

Suppose a close same-dyadic pair has a1=b*r, a2=b*q with distinct odd primes 7<=r<q<2*r, and both cyclotomic quotients

    P_r=(2^(b*r)+1)/(2^b+1), P_q=(2^(b*q)+1)/(2^b+1)

are ordinary primes. The second primality was already proved by the close inclusion; the first holds in the sequence application below. The valuations w1,w2 agree: for b=1 both zero; for b=2 both one by (4^r+1)=5*r mod25 and r,q!=5; for b>=4 both zero. Thus T(S)=0, and M_p=1 for every new vertex except the unique attachment of the old root P_r, where M_p=P_r. (All other old roots are common.) This attachment must be at the leaf of the new chain. Otherwise the new leaf p0 has p0=2^h-1>A, requiring h>a1, contrary to H(S)=u<a1.

Write the new chain starting at its leaf as p_i=2^h_i*p_(i-1)-1, p_(-1)=P_r, 0<=i<s. With u=sum h_i=b*(q-r), its final vertex is P_q. Expand this recurrence and substitute the exact cyclotomic source identities to obtain

    sum_(i=0..s-1) 2^(h_(i+1)+...+h_(s-1)) = (2^u-1)/(2^b+1).

The suffix exponents are strictly decreasing and end at 0. Writing q-r=2m and x=2^b, the right-hand side equals

    (x-1)*(1+x^2+...+x^(2m-2)).

Its binary digits are exactly b ones in each of the m blocks, with b zero positions between blocks. Uniqueness of binary expansion forces the new multipliers h_i, in increasing vertex order, to be m repetitions of (b+1, 1,...,1) (b-1 copies of 1). Each block acts as p -> x^2*p-(x-1), which maps P_l exactly to P_(l+2) for odd l. All block endpoints are ordinary primes. But for a composite odd l>1, P_l is composite (a proper odd divisor gives a proper cyclotomic quotient factor). Consequently every odd integer r,r+2,...,q must be prime. Three consecutive odd integers >=7 include a multiple of 3, so q=r+2 is necessary.

This argument establishes a prime-based obstruction independent of prime size or the number of vertices of the two original forests. In particular it does not assume a fixed number of added vertices. It does NOT assert that an actual twin-prime extension can exist.

## 5. New finite-length theorem for non-divisibility support chains (M)

For fixed X, consider any chain of actual solutions with a_i>=6, each binary ordinary support properly included in the next, and each exponent satisfying a_i<a_(i+1)<2*a_i. The e_i may vary; Y is fixed by X. Then the chain has at most FOUR elements. With a common odd binary exponent parity (b=1), it has at most TWO.

If dyadic valuations are constant, each element after the first has odd part a prime power. Consecutive prime powers of the same prime cannot have ratio in (1,2); consecutive different primes force their gcd to be b and the next odd part to be a prime (not a higher power). Therefore from the third element onward the odd parts are strictly increasing primes >=7 and their quotients P_r are prime, by Section 3. Sections 3–4 then force any successive such odd parts to differ by exactly 2. Three such elements are impossible modulo 3. Hence there are at most four elements. If b=1, the third element's odd exponent is prime and the required P_r=(2^r+1)/3 prime is impossible by the residue obstruction (3 is a source root), giving at most two.

If a chain has a dyadic change, that edge must be the single-vertex Fermat form in Section 3, from odd a=2^k-1 to even 2^k. It cannot be followed by a close edge: in the same dyadic class the next larger exponent is at least 3*2^k, and any different-class edge would need an odd starting exponent. Nor can it be preceded by a close edge: the previous dyadic class would have to be odd, and Section 3 would make 2^k-1 a prime power. The nonpower fact makes it prime, so the required quotient (2^(2^k-1)+1)/3 would be an ordinary prime despite 3 already supplied at the source, impossible. A chain with a cross-dyadic edge thus consists of just that edge.

No divisibility assumption on successive exponents was used in the theorem. It rules out all infinite fixed-transfer nested-support sub-doubling sequences, including incomparable exponents. It does NOT rule out large jumps, or general sequences whose ordinary support sets fail to be nested. In particular it is not an unconditional upper bound for a.

## 6. An effective gap bound for arbitrary common-support cuts (new M)

This separate lemma imposes no inclusion relation between two source exponents or their prime supports. For any actual solution, let C be any proper downward-closed subset of D2(a), S=D2(a)\C, r=|S|>=1. Put d=Y+H(C). Cancelling ordinary factors within C gives

    F(C)=2^H(C)*5^T(C)/R_C,
    R_C=product of the vertices having no parent in C,
    A_C=(5^X/2^Y)/F(C)=5^(X-T(C))*R_C/2^d.

Since T(C)<=X, the numerator is a positive odd integer, so the reduced denominator is exactly 2^d. Moreover F(S)=A_C/(1+2^(-a)). Order S increasingly as p_1,...,p_r, set P_j=prod_(i<=j)p_i, f_j=prod_(i<=j)(1+1/p_i) (empty products 1). The strictly positive gap obeys

    A_C-f_j >= 1/(2^d P_j).

For j<r, the elementary product inequality 1-prod(1-z_i)<=sum z_i, F(S)<2, and p_(j+1)<=2^a+1 give

    A_C-f_j = F(S)*2^(-a) + (F(S)-f_j)
              < (2r+3)/p_(j+1).

Put K=(2r+3)*2^d. Hence p_(j+1)<K P_j, P_(j+1)<K P_j^2, and P_r<K^(2^r-1). At j=r the exact gap is F(S)*2^(-a)<2^(1-a). Therefore

    a < 1+2^r d+(2^r-1)log2(2r+3).

This also applies to ANY pair of actual solutions at equal X and a2>a1 by taking C=D2(a1) intersect D2(a2) in the second solution. That intersection is downward closed, d=Y+H(C)<=a1, and S=D2(a2)\D2(a1) is nonempty because F(D2(a)) strictly increases with a at fixed X. We obtain the explicit comparison

    a2 < 1+2^r*a1+(2^r-1)log2(2r+3), r=|D2(a2)\D2(a1)|.

The sharper d-form does not involve the sizes of any removed primes. This bounds the larger exponent for any fixed first solution and fixed number of new vertices; it does not bound that number uniformly. No Matveev constant or unproved irrationality theorem is used. The theorem also gives finite-prefix completion bounds when the h-budget of the retained common support is known. This is not a claim of a uniform bound on all new-vertex counts.

## 7. Verification, unsuccessful route and scope

Executed `audit.py`, `verify.py`, and byte-identical replay with Python standard library. The primary checks include 36,864 gcd identities, 396 cyclotomic prime-quotient classifications (284 explicit multi-packet proper factorizations), 8,127 Mersenne nonpower integer-root controls, 1,428 binary-block controls with 168,402 computed chain vertices and 4,459 composite intermediate exponent factor certificates. Five locally valid small binary source closures (a=2,6,10,18,22) were used to test 61 downward-closed cuts and 203 exact gap inequalities; one equal-X pair (2,6) appears, not sub-doubling. There is NO close pair among those small local controls and no new actual H2 solution. The independent script uses a separate Möbius cyclotomic computation, extracts the h pattern from the quotient's binary expansion, separately checks proper composite-exponent factors, reconstructs ordinary supply for the cut tests and checks 510 odd quotient residues. Counts are arithmetic regressions, not a proof of primality of arbitrary large numbers or a numerical proof of the universal theorem. The latter is the elementary proof above. Lean/lake unavailable: no new kernel acceptance or axiom audit.

An exploratory Wall-extension search using a finite low-prime prefix and an all-size tail bound did not close that case. Its exploratory pruning used floats and it retained many relaxed candidates. No rigorous exclusion, survivor count, or unconditional bound is claimed from it. We do not confuse a failed relaxation with existence of actual solutions.

Outstanding: fixed-X divergent sequences need not have nested prime supports, and nested sequences may make jumps >=2. Unbounded X and large new roots in both sources remain unexcluded. The present result is not a solution of the original H2 and does not change any existing problem status. The objective remains a contradiction for every divergent exact solution sequence, not a finite search over exponents.

References: original pinned H2 https://github.com/lefttosolve2/open-math-agents/blob/a281424dd2b3c2298ce896065a48a01f50f853e5/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean ; previous local reports `packet_limit_20261202`, `charged_core_20261202`, `matched_transfer_20261202`, `intermediate_cut_20261202`. New proofs above use elementary exact arithmetic, not the external linear-form estimate from intermediate_cut. Current simultaneous-research novelty could not be verified because of the 429 response. Pending append blocks supplied; remote publication not performed.
