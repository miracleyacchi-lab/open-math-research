# Charged-denominator fibers and canonical binary descent

2026-12-07 JST. M (paper theorem), C (finite arithmetic regression), O (assigned H2 still open). Exact H2 declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985 read unchanged, both e parities and all filters. Start ledger 02338a11a48c60fd49669e7d6cb1b30966ef5190, 4434 lines; retrieved full content and targeted history, including recent gcd-core-migration and Fermat-divisor-determinant. Reread the three prior proofs below. This is not a complete reproof of the entire historical archive or a literature priority claim.

Primary dependencies:
- Reports/derivative-denominator-20261207/PROOF.md: for any genuine complete ordinary forest, five-excess U has 0<=U<39/100 and its reduced denominator is exactly the product of positively five-charged true roots.
- Reports/zero-charge-quotient-rigidity-20261207/PROOF.md: all-baseline local theorem for (2^(mt)+1)/(2^m+1), t>1 odd, with unique ordinary supply and zero TOTAL five-charge (including direct source factors). For m>=3 the only possible shape is m=2^k q^j, k>=2,j>=1,q>=5 prime,t=q. Also H=m(t-1) exactly. This is a necessary shape, NOT an existence theorem. The m1/m2 exceptional cases are excluded below for e>=2.
- Reports/charged-order-quadratic-20261205/PROOF.md: prior charged-order absolute-bound equivalence and charged hull, not recounted as newly proved. The proof here uses the stronger local zero-charge quotient result for the exact two-candidate fiber.

## 1. Setting and elementary boundaries (all exact E with e>=2)

Ordinary primes exclude 2,5. Exact E is
(2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p,
a>=1,e>=2, P finite distinct ordinary primes.
Each ordinary prime is supplied once, by a source or a strictly larger ordinary parent. The sources generate disjoint complete forests B and C, determined intrinsically by a and e respectively. Each true root r has fixed intrinsic complete tree T_r, obtained by factoring r+1 recursively. Write H(S)=sum_{p in S}v2(p+1), W(S)=sum_{p in S}v5(p+1), F(S)=prod_{p in S}(1+1/p).

Let c=v5(2^a+1), X=c+W(B), Y=H(C). Cancellation yields
H(B)+H(C)=a, W(B)+W(C)+c=e,
(1+2^-a)F(B)=5^X/2^Y,
(1+5^-e)F(C)=2^(Y+1)/5^X.
Since both normalized source abundances exceed one and their product is 2, Y=floor(log2(5^X)), X>=1. If X=1 then Y=2 and C has at most two ordinary vertices because every row contributes at least one dyadic unit. Thus F(C)<= (4/3)(8/7)=32/21, but its required value >=8/[5(1+5^-2)]=20/13>32/21. Hence X>=2, without the H2 parity or e>=41 filters.

The elementary LTE formula says c>0 iff v2(a)=1, and then c=1+v5(a). In exact E c<=2: if c>=3, 50 divides a with odd quotient, so both 41 and 101 divide 2^50+1 and hence 2^a+1. Both ordinary rows 41+1=42 and 101+1=102 supply 3, impossible. To check the source divisibilities, 2^10=-1 mod 41 and 2^50=-1 mod 101 (quadratic supplement for 2, or direct repeated squaring).

If e is odd, 3 divides 5^e+1. An odd a also supplies 3 directly. An even a with c=0 has 2^a+1=2 mod3, with only ordinary prime factors; at least one root r=2 mod3 then supplies 3 in r+1. Both conflict with the five source. Thus e odd implies c>0. Further c=2 implies 10 odd-quotient divides a, so root 41 is present and supplies both 3 and 7. Hence e cannot be odd, and e cannot be 2 mod4 since 13 divides 5^2+1 and 13+1=14 also supplies 7. Consequently c=2 implies 4|e (in H2, e=4 mod8), and e odd in fact implies c=1.

## 2. Exact reconstruction from the global charged denominator

Define global charged-root set R+={r true root of either source : W(T_r)>0} and D=prod_{r in R+}r. In previous notation U=5 A_u(2,5)/A(2,5)-W(P), A the complete root product polynomial. The prior theorem gives den(U)=D; its short key argument is that each charged root contributes k_r/r with integer 0<k_r<r, uncharged roots contribute zero, and distinct prime denominators cannot cancel. Thus D is squarefree and uniquely identifies all charged trees. Define W_D=sum_{r|D prime}W(T_r). Then W_D=W(P), so
e=W_D+c, c in {0,1,2}.
In particular at most three e candidates. This does not require knowing the uncharged trees or the derivative numerator.

Fix D and c. Then e and the full five-source tree union C are fixed intrinsically. Therefore R_B, the set of charged binary true roots, is uniquely determined: subtract the true roots of C from the prime divisors of D. For an admissible actual E this is precisely the partition by color, with no possible root/descendant ambiguity. For a trial D that is not realized, reject any non-genuine charged tree, overlapping components, a charged prime internal in C, a missing charged root of C, or other inconsistent conditions.

For r in R_B put d_r=ord_r(2)/2. It is a positive integer and a/d_r is odd, since 2^a=-1 mod r and the order has even value. Define canonical hull
g=lcm{d_r:r in R_B} when c=0,
g=lcm(2*5^(c-1),{d_r:r in R_B}) when c>0;
empty lcm=1. All included indices odd-quotient divide a. For c>0 the extra index has v2=1 and divides a by LTE. For c=0, X>=2 forces R_B nonempty. Therefore g|a, a/g odd, and v2(g)=v2(a). LTE gives v5(2^g+1)=c (when c>0, v5(g)=c-1).

Also g>=3: if g=1, the only ordinary binary root could be 3, whose tree has zero charge; g=2 yields no ordinary root at all and c=1. Neither permits X>=2. When R_B is empty, X=c>=2 hence c=2, g=10. Thus no m=1 or m=2 boundary case applies.

Every positively charged binary true root divides 2^g+1. Its complete tree is therefore already in the intrinsic complete binary subsource B_g. Since 2^g+1 divides 2^a+1, the quotient Q=(2^a+1)/(2^g+1) and subsource have pairwise disjoint ordinary closures by unique supply in B. Q has no direct five factor and none of its complete ordinary vertices has w>0: every charged root component was in B_g. Hence Q is ordinary-admissible with total five-charge zero.

If a>g, the prior local zero-charge theorem forces g=2^k q^j, k>=2,j>=1,q>=5 prime, a=gq. This q is uniquely determined by g (the only odd prime in g). Thus for any fixed D,c there are at most two candidate a, namely g and possibly gq. If c>0, v2(g)=1, so no proper quotient and a=g uniquely. If c=0 and g odd, also a=g uniquely.

All actual exponents determine the two complete source forests and hence n uniquely. Therefore on ALL exact E balances with e>=2 (not just H2):
- Each global charged denominator D has at most FOUR distinct exact balances (two for c0, one each for c1,c2).
- On the odd-e subfamily the map n -> D is injective (c=1, e=W_D+1, a=g).
- If W_D is odd, c0 and c2 give odd e and are impossible, so at most ONE exact balance for that D, necessarily c1 with even e.
For H2 c2 also requires e=4 mod8; c0 requires W_D=e even and 8 not dividing W_D; c1 requires W_D+1 to pass all H2 filters. The coarse four bound needs no such filters.

This is a reconstruction algorithm, not merely a finite range of candidate heights: given D, factor it, compute its intrinsic charged trees and W_D; try c=0,1,2; recover e and the five forest; recover the charged binary set; compute g; test the at most 4 candidates in exact E and original H2. No exponent cutoff is used in the mathematical candidate count. Actual factorization of the finite candidate sources may be expensive. Invalid trial D's can be rejected by these finite tests.

## 3. Canonical exact descent and reduction of the original H2

When a>g, Q's pure normalization gives F(C(Q))=(1+2^-g)/(1+2^-a), and H(C(Q))=a-g. Replacing B by B_g, retaining the same e,C, gives exact E(g,e,B_g union C). All five charges and charged components remain unchanged. Thus the global denominator D, U, c and X are unchanged; the new canonical hull computed from the reduced solution is the same g. A second descent is unnecessary.

In literal H2 the proper quotient case has a=gq with g divisible by 4, odd q. All binary odd-residue exclusions are automatic for g even (as for a), the dyadic valuation of g equals that of a, and e is unchanged. Therefore the reduced solution itself meets every original H2 predicate. Its a-coordinate g is the minimal possible for this D,c, and the only possible noncanonical extension is gq. This proves that every H2 candidate is either canonical (a=g) or an explicit pure extension of a canonical H2 candidate with the same D,c,e. In the exceptional shape q<=g/4, so a<=g^2/4; in general a<=max(g,g^2/4). Consequently H2 is equivalent to a uniform bound on a only on the canonical subfamily. This is a strict removal of unnecessary pure-extension cases, but a canonical exponent can still be unbounded.

Also, S+ the union of charged components satisfies D F(S+)=2^H(S+) 5^W_D with F(S+)<2 and H(S+)>=1 if e>=41. Thus D>2^(H(S+)-1)5^(e-c)>=5^(e-c), in particular e<2+log_5 D on H2. This is a lower bound on D, not an absolute upper bound.

## 4. Global charged migration alternative (no pairwise gcd or host assumption)

The finite-to-one theorem gives the following structural consequence for ANY infinite family of distinct exact E balances with e>=2, including arbitrary H2 families with unbounded X. If there exists a fixed finite set S containing every positively five-charged ordinary vertex of every family member, and for each p in S only finitely many true-root labels occur above p across the family, then the union of charged true-root labels is finite: each charged root contains some positively charged vertex. Hence D has finite range and by the four-element fiber bound the family is finite, contradiction.

Equivalently, in an infinite family either positively charged vertex labels are unbounded, OR a fixed positively charged vertex belongs to infinitely many different true-root primes (and after thinning, one source color). More quantitatively, if every positively charged vertex is in a fixed set S of size s and each can have at most t possible true roots, then the total family size is <=4*2^(s*t). For odd-e exact E replace the leading 4 by 1. No common upper host, comparability, bounded gcd, or dyadic cap is assumed. This is a dichotomy, not an unconditional fixed-charged-vertex migration theorem: the first alternative is not excluded. Nor has migration been proved impossible. If both types of labels are bounded the earlier charged-order theorem also gives a height bound; the new point is explicit uniform fiber multiplicity and canonical reconstruction. Both main divergence regimes remain open.

## 5. Verification and scope

Actual local Python stdlib audit.py run twice byte-identically. SHA256 787a8b9b73e463d392c6eb633bb19145ba299aa16b78bb6edcb199994f5df384, verification.json SHA256 1d6897dbf56de4a62ddace506061af0339bc18ca9398a3b12fc616bf48f05b08. Trial factorization complete for binary a<=32 and five e<=12. Six admissible binary and three admissible five local sources; nine independent recurrence vs ancestor-path derivative checks; three X>=2 hull checks; six LTE checks; three actual E recovery controls (2,1),(6,1),(18,4). The e1 pair has D=1,c1,g2, illustrating the excluded small baseline; one exact descent 87360 -> 60. Wall's number has charged binary roots 37,109 and charged five root313, D=1262329, W_D=3, c1, g=a=18, U=142163/1262329. Zero nontrivial pure quotient at X>=2 in finite controls; zero H2 witnesses, no claim of experimental verification of exceptional extensions. Finite tests are not proof of the all-baseline theorem or of the unbounded quantifiers. Local lean/lake not available, no new kernel check or official acceptance.

Public original problem https://www.erdosproblems.com/1052 and Formal Conjectures statement https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean checked research open. Prior zero-charge theorem and derivative bound are used as paper-level dependencies; no claim of new independent Lean verification or world-literature completeness. No old repository, official submission, assignment, lease, or automation changes. New result: exact small fibers and canonical subfamily reduction, not absolute denominator boundedness, not a complete proof of H2 or #1052.
