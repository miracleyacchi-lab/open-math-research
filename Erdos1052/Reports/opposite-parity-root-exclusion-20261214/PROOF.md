# True-root exclusion for both opposite-parity branches (2026-12-14 JST)

## Status and theorem
Paper-level theorem with a standard-library exact rational certificate, actually executed in this turn. Let the exact official H2 hold as hypotheses on a unitary perfect n=2^a 5^e prod_{p in P} p, where P consists of distinct odd primes other than 5. Assume a>=20, e>=41 and a,e have opposite parity. Put B=1000000. Then:

* If a is odd (so a>=21), e=4 mod 8, 2^a+1=3 R_2 and 5^e+1=626 R_5.
* If e is odd, a=2 mod 4, 2^a+1=5 R_2 and 5^e+1=6 R_5.

In each case R_2 and R_5 are products of distinct ordinary primes strictly exceeding B. Their prime supports are disjoint. In particular both residuals contain a prime > B. This is a theorem for arbitrary a,e in the stated branches, not an enumeration of exponents or solutions. Both-even exponents (ordinary supplier of 3), unrestricted large true roots, absolute bounds on a,e,L,K, the official H2 and original #1052 remain open. No Lean/kernel/axiom audit or official submission. This is an additive immutable ledger entry and proof.

## 1. Reduction to the source-owned 3 case

The exact identity is (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod(p). Ordinary primes have exactly one supplier, with multiplicity one. Since one exponent is odd, 3 is an ordinary prime supplied by a source numerator. Every other ordinary prime is 1 mod 3. In particular the two exponents cannot both be odd.

Partition the ordinary forest into upward paths by selecting one child of each nonleaf. Every path begins at a leaf. The path of 3 is a singleton. For a path beginning at r and labels p_i, the inequality p_(i+1)>=2p_i-1 gives prod(1+1/p_i)<=(r+1)/(r-1), by exact telescoping. The suffix whose first label exceeds B has product <=T=(B+2)/B. Every other leaf is 2^h5^w-1, h>=1,w>=0,h+w odd. The sum S of 2/(2^h5^w) over all such pairs with 2^h5^w>B+1 (including composites) equals 12124939/921600000000. It follows by subtracting the finite prefix from (4/3)(25/24)(11/10). All large-leaf paths together contribute at most 1/(1-S), because prod(1-x_i)>=1-sum x_i. Thus there is no restriction on the number of leaves, path lengths, or large ordinary labels.

## 2. Exact finite certificate for a uniform inequality

For every prime p<=B, p=1 mod3, compute its complete descending ordinary subtree by factoring p+1 and recursively processing its ordinary children. If a child is not 1 mod3, has multiplicity >1, or the descendant labels of two children overlap, reject. This leaves 1614 recursively admissible primes out of 39231. Their candidate leaves number 24. Any actually present small vertex is recursively admissible.

Write D(p) for the map from each proper ordinary descendant to its supplier. For a set of already compulsory selected edges M (child -> supplier), and known true-root set R, merge D(q) for all their suppliers and roots. Incompatible assignments or a root being supplied by an ordinary vertex are immediate contradictions. For a selected upward edge from p to q, allow q only if its map agrees with the merged assignments, none of its descendants is a true root, and q is not already selected as parent of a different child. Test exclusions by disallowing selected edges. Set U(p)=(p+1)/p times the maximum of T and U(q) for allowed parents q<=B. At known roots replace the maximum by 1; at compulsory selected edges p->q replace it by U(q). Every actual path is bounded by this recurrence, by descending induction. Stopping and any crossing into labels >B are covered by T; adding hypothetical small leaf paths only increases the product. The complete abundance is therefore <=C=(1+2^-20)(1+5^-41)(4/3) prod_{small candidate leaves} U(p)/(1-S).

The standalone script replays exact inequalities C<2 after excluding each of the eight edges, in order:
7->13,19->37,31->61,79->157,199->397,13->103,37->73,157->313.
These are compulsory in every admissible partition. If a is odd, e even cannot be 2 mod4, since 13 would be a source root although 103 supplies it; hence the official 8 not dividing e forces e=4 mod8. Then 313 divides 5^e+1 because 5^4=-1 mod313. Under this root condition the two further compulsory selected edges 61->487 and 499->997 are replayed. All inequalities hold with exact rational arithmetic. This re-establishes the prior result from recursive-descendant-constraints-20261214 independently using a smallest-prime-factor table and bottom-up dynamic programming.

## 3. Hereditary order groups (the essential new step)

For any prime q not 2 or 5, q divides b^m+1 iff ord_q(b)=2k with m an odd multiple of k. If m=2^t u, u odd, this is equivalent to ord_q(b)=2^(t+1)d with odd d dividing u. Thus if a particular q is a true root, EVERY other small prime with the same source order index dividing d is necessarily a true root too. All such roots are imposed together in the subtree/abundance inequality, rather than tested separately.

For odd a, each prime factor of a is 1 mod6: 3|a would give duplicate 3 by LTE; for an odd prime l=5 mod6 dividing a, (2^l+1)/3 is 2 mod3, contains no 5, and divides the ordinary root product, impossible. The official mod14 restriction also excludes l=7. For e=4u, u odd, the official restrictions at d=12,20,28 exclude 3,5,7 dividing u; 11497,18013,11071 do not divide u either. The relevant order types are ord_q(2)=2d and ord_q(5)=8d.

For odd e, each prime factor of e is 1 mod6: 3|e is excluded by the exact 3 balance; for a prime l=5 mod6 dividing e, (5^l+1)/6 is 2 mod3 and all its factors must be ordinary 1 mod3, impossible. The official odd divisor exclusions additionally prohibit 7,13,19,31,37,11497,18013,11071 as divisors of e. Since a is even, 2^a+1=2 mod3, and all its ordinary prime factors are 1 mod3, it must contain 5; hence a=2u, u odd. If 3|u, 13 divides 2^a+1, contradicting 13->103. If 5|u, 41 divides 2^a+1, contradicting the source-owned 3. If 13|u, 157 divides 2^a+1, contradicting 157->313. LTE gives v5(2^a+1)=1+v5(u)=1. The order types here are ord_q(2)=4d and ord_q(5)=2d.

The complete small-prime order census, with the preceding filters, imposes every root whose index divides each tested d. If a root is incompatible or C<2, that entire divisibility class is impossible, for arbitrary exponents. The only additional candidate roots not eliminated at B are:
odd a, base 2: (q,d)=(29179,1621),(39979,2221),(145897,6079);
odd a, base 5: (934393,38933);
odd e, base 2: (997,83),(971077,80923);
odd e, base 5: none.
These are necessary alternatives, not actual UPN roots. No claim is made that the root products or full forests in these cases are realizable.

## 4. Eliminate every remaining candidate using larger explicit witnesses

In each row, primality of the witness and indicated ordinary prime is certified by trial division, and the modular power is checked exactly. The exponent in the table divides the actual source exponent with odd quotient.

case | base | exponent | additional mandatory true root | contradiction
odd a | 2 | 1621 | 2995609 | 647 divides 2995610, 647=2 mod3
odd a | 2 | 2221 | 1745707 | 436427 divides 1745708, 436427=2 mod3
odd a | 2 | 6079 | 9325187 | root=2 mod3
odd a | 5 | 155732 | 10534646873 | root=2 mod3
odd e | 2 | 166 | 46202197673 | root=2 mod3
odd e | 2 | 161846 | 12469586917 | 3301 divides 12469586918, and 13 divides 3302, duplicating supplier 103

The first five rows force a second supplier of 3. The last row forces a second supplier of 13. Thus all six candidates are excluded. Combining this with the exact valuations of 2,3,5 in the sources and the compulsory root 313 proves the theorem. In particular it excludes all solutions in these branches for which either residual source numerator is B-smooth.

## 5. Executed verification and limitations

opposite_parity_root_exclusion.py is a standalone Python standard-library script. It was executed in the local container and ended PASS. Executed SHA256: 463dda3bd640e076545f3bc324aa9b2ce4c9e422f2d4c4eeee68a344f5032190. Log SHA256: 5ce5557cf75bdb1b2eea3eb80220f394a6e6465d707f8591da2708df08dcda25. Prior exploratory implementation used SymPy multiplicative orders and recursive subtree maps; the standalone exact replay uses smallest prime factors, exact multiplicative order reduction, and bottom-up maps. The odd-a and odd-e final candidate lists and all six witnesses were reproduced. A separate exploratory floating-point MILP for the odd-a small forest returned relaxation optimum approx 2.00270452; this is not used as a proof. The original exact unconditional small-path bounds before new root conditions were 2.002700517 and 2.003623706 (upward rounded). Hence this is not an absolute abundance contradiction.

Official parent and both reduction statuses checked at https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 . Child pages and erdosproblems.com/1052 failed direct access this turn; parent confirms both R2 children open. Prior reports: recursive-descendant-constraints-20261214, forced-source-root-caps-20261214, signed-order-matching-20261214 (commit d601b3fdec55a275935072b0dbe050f6a1b4aa63). Graham 1989, Unitary Perfect Numbers with Squarefree Odd Part, https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf . Targeted prior archive comparison, not a complete reproof of all past work or nonpublic agent research. No global novelty/priority claim. No changes to other problem workstreams or shared ledger. 
