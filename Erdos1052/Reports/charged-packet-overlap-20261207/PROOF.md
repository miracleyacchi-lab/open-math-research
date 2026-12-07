# Private divisor axes and charged-root edit bounds

2026-12-07 JST. M (paper proof with identified previous paper dependencies), C (actual finite arithmetic regressions), O (assigned H2 remains open).

Exact target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, immutable declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985 reread, unchanged including both e parities and all literal filters. Starting ledger 597f3c0062915690dc4f5117e4f891825f672c1c, 4462 lines retrieved. Workflow and verification read. Targeted history comparison, not complete archive reproof or global priority claim.

Prior paper dependencies (not claimed newly Lean verified):
- charged-order-quadratic-20261205/PROOF.md blob d1078203b3ba69b27e8f7e42204b5361d77cb6a5: pure 3-free gap, cyclotomic packet signs, all nonbase odd-a packets charged, positive even-radical packet property for high b and the sole squarefree exception for b=2; bound F(binary)<313/160 using 8 not dividing e.
- zero-charge-quotient-rigidity-20261207/PROOF.md blob 1688297e2e37cb7c242ff30cb8b10e3c79ff975f: any ordinary-admissible pure odd quotient has a PRIME multiplier, including the small baseline cases. This is the input to the new root-COUNT (not total charge) argument.
- charged-gcd-injectivity-20261207/PROOF.md blob 1afa63b2d78f2f8000d471d0d4faa1ba353358bc: intrinsic charged-root gcd law; canonical injectivity and sunflower extraction.
- Prior divisor-packing, stable-source-core and local quotient budget records were compared. New work is the common-gcd private-axis bound expressed in differences of true-root counts, and the root-count version of the local multiplicity budget. It does not assert the prior individual packet signs are new.

## 1. Notation and scope

Ordinary primes exclude 2,5. Exact E is
(2^a+1)(5^e+1) product_(p in P)(p+1) = 2^(a+1)5^e product_(p in P)p.
P consists of distinct ordinary primes. Each ordinary prime is supplied exactly once. This gives intrinsic complete source forests. Let R_beta(n) be the ordinary true-root set of beta^n+1 for beta=2 or5. For binary sources let C(n) be the subset of true roots whose intrinsic complete tree has positive five-charge, c(n)=v5(2^n+1), X(n)=c(n)+sum_{p in binary forest} v5(p+1). These are intrinsic to an ordinary-admissible source; no simultaneous host of different sources is assumed.

Within one ordinary-admissible source n=b*u, b=2^v2(n), u odd, define Q_d=Phi_(2bd)(beta), d|u. The product of all Q_d equals beta^n+1. The ordinary root sets and complete forests of different Q_d are disjoint, since any common ordinary root gives repeated supply, and any common descendant has a largest common label with distinct suppliers. Every ordinary root of Q_d has half-order bd, because any smaller odd-quotient half-order would force it also into a smaller packet. The argument below needs packet disjointness, not the half-order assertion.

For d>1, Q_d contains at least one ordinary prime in either source. Indeed Phi_N(beta)>1 for N>=2,beta>=2, from the product of |beta-zeta|>1 over primitive roots zeta. For beta=5, v2(5^n+1)=1 is already in the base packet, and 5 never divides the source, so Q_d is odd and coprime to 5. For beta=2, 5 never divides unless b=2. In b=2, LTE and Mobius inversion give v5(Q_d)=1 for d a positive power of 5 and 0 for all other d>1. For d=5^j, Q_d=(2^(2*5^j)+1)/(2^(2*5^(j-1))+1)>5, so it has an ordinary prime also in that case.

## 2. All-root private-axis theorem (both bases)

Let r>=2 distinct positive exponents n_i=b*u*t_i, t_i>1 odd, with pairwise coprime t_i, same dyadic b, and each corresponding source ordinary-admissible. Let g=b*u (the common pairwise gcd), and
M_i = |R_beta(n_i) minus R_beta(g)|.
We do NOT assume any common upper host or disjointness of descendant labels between solutions.

For each i choose any odd prime q_i|t_i and let j_i=v_(q_i)(u). These q_i are distinct. For every d|u/q_i^j_i, the divisor q_i^(j_i+1)*d of u*t_i is not a divisor of u. Distinct d give distinct new packets. By Section 1 each contains an ordinary true root and all these ordinary roots are distinct and absent from R_beta(g). Thus
M_i >= tau(u/q_i^j_i)=tau(u)/(j_i+1).
Multiplying and using prod_i(j_i+1)<=tau(u) gives
**tau(u)^(r-1)<=prod_i M_i.**
In fact M_i>=tau(u*t_i)-tau(u), since every extra divisor packet has an ordinary true root. For two incomparable same-dyadic source exponents, g is their gcd and both t_i>1 automatically. If M_i<=K on both sides, then tau(u)<=K^2 and tau(n_i/b)<=K^2+K. More generally tau(u*t_i)<= (prod M_i)^(1/(r-1))+M_i.

This is a necessary condition for actual pairs/families, not a claim a pair's descendant forests are compatible.

## 3. Charged private-axis theorem (literal H2, all its parity branches)

Now beta=2, and each source occurs in a genuine H2 solution. Use
L_i=|C(n_i) minus C(g)|, delta_i=c(n_i)-c(g) (>=0).
The gcd law gives C(g)=C(n_i) intersect C(n_j) for i!=j. Charges are intrinsic to each root's tree.

We recall/prove the packet positivity interface carefully. In the exact H2, the dyadic part b is 1,2 or >=8. Also 8 does not divide e, so one of the fixed five base forests {3}, {13,7}, {313,157,79} is present. Its abundance is at least320/313. Thus F(binary)<313/160. For d>1 put m=b*d/rad(d), x=2^-m. The normalized packet f=Q_d/2^(b phi(d))=prod_(j|rad(d))(1+x^j)^mu(rad(d)/j). For an even number of distinct prime factors of d, 1<f<1+x. The positive leading factor 1+x dominates the inverse tail, whose sum <=x^3/(1-x^2). For the upper bound cancel the negative factor at the least prime q against all other positive factors, whose exponents are >=3q; their product is <1+x^q. This is the prior charged-order proof. A pure packet would give f F(packet)=2^(H-b phi(d))>=2. For b>=8, fF<(257/256)*(313/160)<2, impossible. For b=2 with d nonsquarefree, m>=6, so fF<(65/64)*(313/160)<2. For b=2,d squarefree, pure even-radical packets without 3 have F<4/3 by prior pure gap, and f<=5/4, hence fF<2; at most ONE exceptional such packet can contain 3 by unique supply. For b=1, the prior charged-order theorem shows EVERY d>1 charged: 3 is isolated in base; even-radical via 3-free pure cap and f<3/2; negative-leading packets with m=1 have f approx2/3 and fF strictly between1/2 and1 using the excluded small exponent primes, and with odd m>=11 pure normalization forces all leaf exponents >m and gives contradictory upper path product 1/(1-2x/3) versus required >1/(1-x+2x^2). Thus the b1 assertion is inherited under the exact H2 odd-a filters. In every even-radical packet under consideration (at least two distinct odd prime factors), direct five valuation is zero, by Section 1; for b1 it is zero in ALL packets. Positive charge of these packets therefore means at least one ordinary charged true root, not merely a positive direct valuation.

Let O(v)=#{d|v : omega(d) odd}, Omega(v)=sum of prime multiplicities. For q_i as above, v_i=u/q_i^j_i. Use only d|v_i with odd omega(d). The extra index q_i^(j_i+1)d has EVEN nonzero omega; its charged packet supplies a new member of C(n_i), except at most one possible squarefree b2 packet. Set eta_i=1 if b=2 and j_i=0, else0. Then
**O(v_i)<=L_i+eta_i.**
If b=1 use all d|v_i, including 1, to obtain the stronger tau(v_i)<=L_i.

Elementary combinatorial fact: Omega(v)<=O(v), by counting all positive prime-power divisors. Also tau(v)<=1+O(v)(O(v)+1)/2. Proof: every nonempty even-radical divisor splits uniquely by the rule 'full power of its least prime, times the rest'; both factors are distinct odd-radical divisors. The unordered pair determines the original divisor by multiplication. Hence at most binom(O(v),2) nonempty even-radical divisors. Adding 1 and the O(v) odd-radical divisors proves the claim.

Since sum_i j_i<=Omega(u) and prod_i(j_i+1)<=tau(u), obtain
**(r-1) Omega(u) <= sum_i (L_i+eta_i)**,
**tau(u)^(r-1) <= prod_i [1+(L_i+eta_i)(L_i+eta_i+1)/2].**
For b=1, **tau(u)^(r-1)<=prod_i L_i** instead, and tau(u*t_i)<=tau(u)+L_i. All these bounds allow arbitrarily large total X, including arbitrarily large charges on shared components. The number of root differences, not total charge or total roots, controls the common divisor structure.

## 4. Root-count bound on the private exponent multiplier

Let g odd-quotient divide a (i.e. a=g*t for odd t). Both sources are locally ordinary-admissible, by factor closure in the actual a source. Put L=|C(a) minus C(g)| and delta=c(a)-c(g). Factor t into its prime factors with multiplicities in any order, and form the successive prime-multiplier quotients of the binary plus-power source. Their complete forests are disjoint within the one source, and their direct five charges sum to delta. Each step with positive TOTAL five charge contains at least one distinct charged true root, or consumes at least one direct five unit if none. Thus number of positive steps <=L+delta, regardless of how big their individual charges are.

Two consecutive pure steps would combine to an ordinary-admissible zero-total-five-charge quotient with composite multiplier, contradicting the inherited all-baseline local zero-charge quotient theorem. Therefore the zero steps number at most one more than positive steps. We have proved
**Omega(t)<=2(L+delta)+1.**
This improves the interface of the older bound Omega(t)<=2W+1: it substitutes number of charged true roots plus direct charge for total charge W, which may be arbitrarily larger. No common host of different candidate solutions is used; each intermediate quotient lies inside its own actual final source. This bound also holds for arbitrary locally ordinary-admissible binary sources using the prior pure-quotient theorem.

Combine with Section3:
Omega(n_i/b)=Omega(u)+Omega(t_i)<=sum_j(L_j+eta_j)/(r-1)+2(L_i+delta_i)+1.
For a pair of incomparable literal H2 binary exponents in the same dyadic layer, with both private charged root counts <=K, eta_i<=1 and delta_i<=1 (same dyadic layer, c in {1,2} at b2 and c=0 otherwise), hence
**Omega(n_i/b)<=4K+5**, and if b!=2 then <=4K+1.
Consequently, any such pair with either Omega(n_i/b)>4K+5 must be comparable by odd divisibility. This is a new relative collision/structural obstruction, not a global cap on a.

For canonical literal H2 at fixed transfer X, proper comparable a are impossible: exact nonnegative charge additivity forces equality of intrinsic charged-root sets and direct c, hence identical canonical hull, contradicting distinct a. Thus any two DISTINCT binary exponents of canonical same-X H2 in a common dyadic layer with both private charged counts <=K satisfy the displayed multiplicity bounds, independent of how large X is.

Further odd-a corollary with charge (not count) deficit: if distinct odd binary exponents have equal X, then they cannot be comparable since every nonbase packet charged. Put g=gcd(a,a'), D=X-X(g). If D<=1 then L_1,L_2<=D, tau(g)<=L_1 L_2<=1, so g=1, X(g)=0, giving X<=1, contrary to X>=2 at e>=2. Thus any distinct odd-a pair at equal X must differ from the gcd core by at least two five units in EACH binary source. This is independent of X but not a uniform a bound.

## 5. Verification and limitations

Actual local Python 3 with SymPy 1.14.0, script audit.py run twice and cmp identical:
5000 synthetic private-axis profiles, 20053 explicit axis packet controls, 2581 binary zero/positive step words with no consecutive zeros; 44 local source tests (binary a1..32, five e1..12),9 ordinary-admissible sources,14 admitted packet checks,10 same-dyadic gcd pairs,5 locally incomparable all-root pairs,10 local multiplier-count controls; 3 exact known full E balances (2,1),(6,1),(18,4), outside H2. Synthetic divisor profiles are not actual solutions. No actual H2 witnesses, no large-H2 verification implied. These are finite arithmetic regressions, not a proof of the universal packet positivity or prior pure theorem.

audit.py SHA256 3c149a31544478ac3fc18a27631f8693b14d100c56687a5457439247815ac889; verification.json SHA256 89757fc249c7aa70f3aec3a40c14d3829810970f9eedad0b2e1a1734101d05fc. Local command -v lean and lake both absent; no new formal verification or kernel acceptance. Public original https://www.erdosproblems.com/1052 and formal conjectures statement freshly found research open; Subbarao-Warren fixed-component finiteness and existing literature audit retained, no new complete reread of every paper.

Residual: prime values in exponent may still grow arbitrarily even under the multiplicity bounds; private root counts may grow; dyadic layers may vary; the same low vertex may migrate between different actual source roots. No absolute bound on a,e,X,D or root count, no solution of H2 or whole #1052. No original repository write, formal submission, assignment/lease change or automation mutation.
