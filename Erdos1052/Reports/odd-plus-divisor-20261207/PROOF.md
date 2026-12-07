# Odd plus-divisor obstruction and exact prime-source descent

2026-12-07 JST. New elementary derivation; no uniform a bound, no complete H2 proof. Baseline main 15bb2db62836d455dceee775395aa6a207a3cafe, ledger d0205800b17f5875de5d01f2df786cb369f36eb9. Target H2 unchanged, exact saved declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985. Read current ledger and relevant prior reports; not an archive-wide reproof or worldwide priority audit.

## 1. Local odd-source lemma

An ordinary prime excludes 2 and 5. A positive odd integer is ordinary-admissible if all its ordinary prime factors and all ordinary factors of every recursively included p+1 have total supply exactly one per ordinary label. Repetition at a source, in a row, or between rows violates admissibility. This yields a finite complete forest by strict descent. A factor of an admissible source is admissible, with its intrinsic full descendant forest, by uniqueness of ordinary supply.

Let n>=3 be odd and suppose Q_n=2^n+1 is ordinary-admissible. Since Q_n is 5-free and divisible by 3, its factor 3 occurs exactly once and is already supplied at the source. Every other ordinary vertex is 1 mod3: a label 2 mod3 would supply another 3 in its successor. Write a complete row q+1=2^h 5^w J, with J the product of all ordinary children. For q!=3, no child can be3 and all children are1 mod3. Hence h+w is odd.

For every ordinary source root q other than3, 2^n=-1 mod q. The Legendre symbols satisfy (2/q)=(-1/q) since n is odd. The supplementary laws give q=1 or3 mod8. If q=3 mod8, h=2 so w is odd and positive. If q=1 mod8, h=1 so w is even. The product of the nonbase roots equals Q_n/3=3 mod8. Therefore the number of nonbase roots which are3 mod8 is odd, and at least one root is directly charged (w>0). This is a short independent derivation of the nonbase direct-charge fact, related to direct-root-charge-20261207.

There cannot be just one nonbase root: it would be q=(2^n+1)/3, which has q=3 mod8 but q+1=4(2^(n-2)+1)/3, a 5-free integer. Contradiction. Thus there are at least two nonbase roots. If n=1 mod4 and there are exactly two nonbase roots, precisely one is3 mod8 and has positive odd w. The product Q_n/3=1 mod5 then forces the other also to be4 mod5, so it too is directly charged, with positive EVEN w. Thus at least three nonbase roots are forced only when there is at most one directly charged root. This distinction is essential: 1 mod8 gives even w, not necessarily zero.

Also Q_n/3=1 mod3 implies n=1 mod6 by the powers of2 modulo9. The divisors n=3,5,7 cannot occur as odd-quotient divisors: Q_3=9 repeats3; Q_5=33 has11 supplying3 again; Q_7=129 has43->11->3 duplicating the source3. Consequently 3,5,7 do not divide an admissible odd n. Applying the n mod6 rule to each divisor d>1 of n also implies every prime divisor of n is1 mod6. These local exclusions may be inherited from earlier reports; they are proved here for use in the descent.

If n is prime, every nonbase source prime q has order 2n modulo q (the only smaller possible even order is2, giving q=3). Thus every nonbase source prime is at least 2n+1. For a chosen directly charged q, the complementary source factor is at least 3(2n+1), or at least 3(2n+1)^2 if there are at least three nonbase roots (in particular if n=1 mod4 and at most one root is directly charged).

If n is composite, take its smallest prime divisor d. Then Q_d divides Q_n because n/d is odd, is admissible, and has a directly charged nonbase root q_d<=Q_d/3. Different prime divisors d select distinct nonbase roots since gcd(Q_d,Q_f)=3 for distinct odd primes d,f, by the elementary gcd identity for plus powers. In particular Q_n/q_d >=3 Q_n/Q_d. The quotient Q_n/Q_d >2^(n-d-1), and d<=n/3 with n>=9. The inequality 2^(2n/3-1)>2n+1 holds at n=9 and thereafter: its left/right ratio is increasing (or compare every successive integer), so Q_n/Q_d>2n+1. We will use the stronger unrounded quotient.

## 2. An unconditional bound on plus-power divisors of rows by the actual numerator

For an arbitrary genuine complete unique-supply forest F, define the five-variable excess from the actual row polynomials P_p(Z,U)=Z^h U^w prod_child P_q-1, at (2,5). For each root r, write k_r=5 P_{r,U}(2,5)-W(T_r)r. This is a nonnegative integer. The previous derivative-denominator theorem proves k_r/r<39/100 and that k_r>0 exactly for a charged tree. Thus the reduced fraction for the whole forest is epsilon=N/D, D=prod_(charged roots) r, N=sum k_r D/r.

For a vertex v of tree T_r, define the affine path coefficients r=A_v v-B_v by multiplying the exact upward row multipliers (parent+1)/child. A_v is their product, and B_v>=0. At the root A_r=1,B_r=0. The path abundance is A_v(v+1)/r by telescoping. Expanding the derivative recurrence gives the exact identity k_r=sum_(w_v>0) w_v(A_v+B_v); this is also recorded in signed-numerator-cores-20261207.

Suppose an ordinary vertex p in T_r has Q_n=2^n+1 dividing p+1, n>=3 odd. Since Q_n is 5-free, every prime factor of Q_n is an ordinary child and has multiplicity one. Their full descendant forest is admissible, since p supplies all its roots and any ordinary factor repetition would violate unique supply. Put M=(p+1)/Q_n; it is a positive even integer. Apply section 1 to these children. For a directly charged child q of p, A_q=A_p (p+1)/q, B_q=B_p+A_p. Therefore k_r >= A_p((p+1)/q+1). No cancellation can reduce this contribution in N, since D/r is a positive integer.

Consequently for n prime,
N >= (D/r) A_p [3M(2n+1)+1],
If n=1 mod4, either there are at least three nonbase roots and the squared bound holds, or there are exactly two and both are charged, with weights at least1 and2. Summing both path terms gives N >= (D/r) A_p [9M(2n+1)+3]. This latter bound also follows from the squared bound in the three-or-more case. It is not valid to assert the squared bound without the root-count premise.
For n composite, with d least prime divisor,
N >= (D/r) A_p [3M(2^n+1)/(2^d+1)+1].
In both cases M>=2 and A_p,D/r>=1, so
N >= 12n+7.
The composite bound is exponential in n-d, with d<=sqrt(n). One may also sum the separate q_d contributions over all distinct prime divisors of n. These results hold even without the full two-source equation. They bound the exponent of every odd plus-power dividing an ordinary row directly by the actual numerator; the row need not be at a source root. They do not assert that a general row must contain such a factor.

## 3. Exact prime-source descent, preserving every H2 filter

Let exact E hold, with a>=4 and 2^a+1 itself prime p. Necessarily a is a power of2 (otherwise an odd quotient factorization of the plus power is proper). p is the sole binary root and p+1=2(2^(a-1)+1). The binary forest below p is precisely the intrinsic ordinary forest of 2^(a-1)+1. In section 2 set n=a-1, M=2, A_p=1 and D=p (the tree has a charged child by section 1). Thus
N>=12a-5.
If a-1 is composite, d=min prime divisor of a-1, then
N >= 6(2^(a-1)+1)/(2^d+1)+1 > 3*2^(a-1-d)+1.
This is valid on the full prime-source branch without a bound on N.

There is also a direct descent that does not use derivative estimates. Write the original number as L=2^a5^e p prod_(q in P except p)q. Set L'=L/(2p). Since p occurs with exponent one and 2^a+1=p,
sigma*(L)=p(p+1)(5^e+1)prod_(q!=p)(q+1)
=2p sigma*(L').
Together L=2p L' and sigma*(L)=2L this gives sigma*(L')=2L'. The new exponents are a'=a-1 and e'=e. Every other odd prime retains exponent one and the repeated odd prime5 retains its exponent. Because a' is odd, section 1 shows a'=1 mod6 and 5,7 do not divide a'. These are exactly the four odd binary residue exclusions of H2; its dyadic exclusions are automatic for odd a'. The e-side premises are identical. Thus descent stays inside literal H2. If e is odd, source 5^e+1 would supply3 again (p+1 already supplies3); hence this branch has even e. For a=2^t, local odd admissibility also forces t odd and 3 not dividing t, since otherwise 3 or7 divides a-1. This is not an upper bound on t.

Conversely, if an odd-exponent exact E solution L' has binary exponent b>=3, and p=2^(b+1)+1 is prime, then p is not in its support: p+1 is divisible3 and 2^b+1 already supplies3. Thus multiplying L' by 2p gives an exact E solution with exponent b+1; if that exponent satisfies the literal H2 dyadic filters, all H2 premises are preserved. These two transformations are inverse. Thus prime binary sources can be omitted from a proof of H2 finiteness, provided the composite-source branch is proved (or the odd branch and remaining even composite branch). A uniform A on the composite-source cases would give at most A+1 on prime-source cases. The algebraic descent is related to prior close-inclusion terminal odd-to-dyadic transitions; no priority over all previous archives is claimed.

In particular a hypothetical bounded-numerator N<=K divergent H2 sequence from the previous turn cannot use prime binary sources: a<=(K+5)/12 there. In the remaining pure-dyadic a=2^t case with composite Q=2^a+1, every source factor r has ord_r(2)=2a and r>=2a+1. The cofactor Q/r>=2a+1 for every root. For odd prime a, the nonbase root count in section 1 gives Q/r>=3(2a+1) for any nonbase root r (or 3(2a+1)^2 for a=1 mod4 when there is at most one charged root tree). This is a necessary cofactor lower bound, not a contradiction. No bound on N is assumed for the proved statements; none is obtained for arbitrary solutions.

## 4. Verification and scope

Continuity: baseline ledger and exact H2 reread; targeted comparison of derivative-denominator, signed-numerator-cores, direct-root-charge, close-inclusion, zero-charge-quotient-rigidity and charge-footprint records. The prior derivative detector is used with its paper-proof scope. The elementary quadratic-character supplementary laws are standard. Current public problem search: https://www.erdosproblems.com/1052 (OPEN in retrieved index); Formal Conjectures 1052.lean (research open); Subbarao-Warren 1966, DOI 10.4153/CMB-1966-018-4. No new external analytic theorem; no claim of a complete literature audit.

Exact finite stdlib controls executed separately: 150 odd-exponent modular checks,427 prime quadratic-character checks,332 composite quotient inequality controls,299 integer descent identities. Trial division confirms local collision of ordinary source 3 at exponents3,5,7 and for known Fermat sources a=4,8,16. No positive H2 witness or positive prime-source H2 control exists in these tests. The proofs in sections1-3 are universal and do not depend on finite checks. No independent reviewer or Lean run. No uniform bound on a, e, X, N, D or the remaining cofactor; the original H2 and original Erdos 1052 remain unresolved. No official submission or old-repository changes.

## 5. Final audit correction
An initial version incorrectly equated even five-charge with zero five-charge in the two-nonbase-root case. Section 1 and the squared cofactor claim have been corrected above. The universally valid linear bound N>=12n+7, exponential composite bound, and exact H2 descent are unaffected. The corrected stronger n=1 mod4 alternative uses both positive derivative contributions when there are exactly two roots. The initial commit remains in history and is superseded by this corrected report.
