# Scarce-leaf charge allocation and pure-ray terminal obstructions
2026-12-15 JST. All-size odd-a H2 necessary conditions. Exact finite-prefix certificates plus universal analytic tails. Not an unconditional upper bound on X or a; not Lean checked or submitted. Continuation of odd-packet-escape-20261215.

## 1. Setting, dependencies and small indices
Use the odd-index packet notation of odd-packet-escape-20261215: Q_d=Phi_(2d)(2), d|a, F_d=ordinary forest abundance, H_d and W_d its dyadic and five charges, z=H_d-phi(d). All packets are disjoint by unique supply. Ordinary primes other than 3 are 1 mod3. Packet d=1 is exactly root 3. For d>1,
 F_d=2^z5^W_d/f_d, f_d=Q_d/2^phi(d), prod_(d>1) F_d<3/2,
 sum_(d>1) W_d=X.
Prior odd-packet-escape proves W_d>=1 for nonsquarefree d and >=2 for nontrivial squarefree d, and
 lambda(1-eta)<=f_d<=lambda/(1-eta), eta=1/4096,
 lambda=1 for nonsquarefree d, lambda=(3/2)^mu(d) for squarefree d.
We use the prior odd-transfer-coloring result e=4 mod8 in the assigned H2 odd-a branch; thus 5^4+1=2*313 divides 5^e+1, and 313->157->79 is forced on the five side. In particular 79 is absent from all binary packets. The preceding e restriction is a paper-level dependency, not an assumption for the general single-five problem.

We only need every prime index q|a to be >=61. As in source-bundle, the quotient (2^q+1)/3 is q mod3, so q=3 repeats 3 and q=2 mod3 forces an ordinary prime 2 mod3 supplying 3 again. Exactly q=7,13,19,31,37,43 remain below 61. The following prime paths force a duplicate 3:
 7:43,11,3; 13:2731,683,3; 19:174763,43691,3;
 31:715827883,59,3; 37:25781083,920753,3;
 43:2932031007403,83,3.
Each first label divides 2^q+1, each next divides predecessor+1. Exact trial primality and modular checks included; no prime-size cutoff on actual forests. Hence every d>1 is >=61.

## 2. Removing a positively charged root
Every root p of Q_d has ord_p(2)=2d: a smaller order would force the prime into a second cyclotomic factor of 2^a+1, violating ordinary supply multiplicity one. In particular p>=2d+1. The earlier cyclotomic-valuation section 6 observes that p is 1 or 3 mod8, by the supplementary quadratic reciprocity law for 2 and the order having 2-adic valuation 1. Thus h_p=1 or2 respectively; h+w odd, so on a root 3 mod8, w is positive odd. For squarefree d>1, Q_d=3^mu(d)=3 mod8 from the exact Mobius product. Therefore an odd number of roots are 3 mod8, and at least one root r has positive w. Removing JUST this root from its complete forest leaves a complete forest (its children become separate roots). Its charge is <=W_d-1 and its abundance is at least F_d/(1+1/(2d+1)). Consequently any valid abundance cap U for charge <=W_d-1 and the same absent leaves gives
 F_d <= U (1+1/(2d+1)) <= U*(124/123).                   (1)
For nonsquarefree d we use the entire packet, with charge <=W_d and no root factor. This is the key gained unit of charge.

For w>=1 and lambda as above let rho(w,lambda) be the unique number 2^k 5^w/lambda in [1,2). For all w<=30, exact checks show rho/2<1-eta. Since F_d>1 and f_d/lambda>=1-eta, 2^z5^w/lambda cannot be below rho if W_d=w. Hence
 F_d >= (1-eta)rho(w,lambda).                           (2)
If (2) exceeds 3/2 or the applicable upper cap, that w is impossible. All finite comparisons below concern only small LOCAL charge, not an exponent cutoff.

## 3. Uniform cap for charge <=1, no 3 or 7
Write U(p)=(p+1)/(p-1), f(p)=(p+1)/p. Choose one child per nonleaf, partition into ascending paths starting at distinct leaves; by p_next>=2p-1 the path product is <=U(first label), by geometric telescoping.
If no charged leaf exists then all leaves are pure Mersenne primes with odd prime indices, excluding 3,7. First possible leaves 31,127; 2^11-1 composite. Other pure leaf paths (odd h>=13) contribute <=3072/3071 by summing geometric increments 2^(1-h). Thus crude cap C0=U(31)U(127)*(3072/3071), even if a single charge occurs internally.

If there is a charged leaf it has w=1 and is 2^h*5-1, h positive even; it is either 19 or >=79. Choose its unique ancestor path at every ancestor, so every other path's vertices have PURE complete subtrees (no charged leaf descendant). Independently optimize pure paths, allowing overlaps only to overcount, with a finite table:
- B=10^6. Include a prime p<=B if its full intrinsic ordinary descendant tree avoids 3,5,7, contains no repeat and has aggregate charge <=1. Every child is smaller. Enumerate by increasing prime labels via exact factorization of p+1.
- Pure table consists of closure charge zero. Paid table consists of closures containing 19 (hence charge 1, all from leaf 19).
- For either table compute max path product starting at p using decreasing-label recurrence f(p)*max(1,max_{parent q in table} best(q)). Every actual path's finite segment is included; if an ancestor contains side children they need not be assigned to that path. The 19 path belongs to paid table; other paths belong to pure table. If charged leaf>=79 use its whole cap U(79) instead of the paid table.
- For each path starting below B, append factor (B+2)/B for the entire tail above B. Pure leaves above B contribute at most 1/(1-4/(B-1)): over all 2^h>=B+1 sum 2/(2^h-2)<=4/(B-1), using the geometric h-sum. There is only one charged leaf in this case.

Exact certificate: total 155 closures, pure 29, paid-19 51; pure leaves [31,127,8191,131071,524287]. Pure cap K computed this way from all these paths is about 1.0600514. The 19 path cap V is 32000064/29196875. The maximum of C0, K*V, K*U(79) is strictly below
 C1=581/500=1.162.                                     (3)
Two independent factoring methods agree on the whole table. All decisive comparisons exact rational; displayed decimals only orientation. This theorem covers forests of arbitrary sizes, since the infinite tail is analytic. No need for a known upper bound on labels.

Consequences without 7:
- Nonsquarefree w=1 impossible since (3)<(1-eta)*5/4. w=2,3 are impossible already by (2)>3/2. Hence W_d>=4.
- Squarefree mu=-1, w=2 impossible because (3)*(124/123)<(1-eta)*75/64, using (1). This proves every W=2 squarefree negative-Mobius packet has leaf 7 (not just if d is large in limit).
- Squarefree w=3, either sign, impossible without 7. Remove one charged root; remaining charge <=2. Pure leaf cap C0 applies to pure leaves even with charges internally. At most two charged leaves; if two, both own w=1, distinctly >=19,79. If one, it is >=19 (w=2 smallest 49 is composite). Thus cap C0*U(19)*U(79), times 124/123, <min((1-eta)*125/96,(1-eta)*375/256). w=4 both signs impossible by (2)>3/2. Hence squarefree negative-Mobius with no 7 requires W>=5.

## 4. Larger scarcity tiers using charge-weighted leaf caps
For any forest with charge <=k, pure leaves contribute their appropriate crude U caps; charged leaves contribute product of their path caps <=v^k whenever every allowed charged leaf p with its own w satisfies U(p)<=v^w. Internal positive charges do not invalidate the upper bound, since p_next>=2p-1 also there.

When 7,19 absent, 79 absent globally as above, w=1 leaf has h even>=6 => p>=319; w=2 has h odd>=3 (49 composite) => p>=199; w>=3 has p>=249. Check U(199)<=U(319)^2 and U(249)<=U(319)^3. Thus v=U(319). Pure leaves give C0=U(31)U(127)*3072/3071; if also 31 absent use U(127)*3072/3071.

If in addition 127,199 absent (i.e. none of 7,19,31,127,199,79), pure leaf factor <=3072/3071. Charged leaf w=1 has h>=8 (319 composite) => p>=1279; w=2 h>=5 => p>=799; w=3 h>=2 => p>=499; w>=4 p>=1249. Check U(799)<=U(1279)^2, U(499)<=U(1279)^3, U(1249)<=U(1279)^4. Thus v=U(1279).

Combining these bounds, with k=w for nonsquarefree and k=w-1 and factor 124/123 for squarefree, compare with (2) and 3/2. Exact finite rational checks yield minimum necessary local charge table:
 Absent leaves (79 always absent)   nonsquarefree   squarefree mu=+1   squarefree mu=-1
 none of the five restrictions          1               2                 2
 7                                      4               2                 5
 7,19                                  13               2                 8
 7,19,31                               16               5                14
 7,19,31,127,199                       25              30                20
Each entry is a lower bound, NOT a claimed realized minimum. This checks all candidate w less than the entry; no cutoff on larger w, a, d or forest sizes. The comparison code computes the first w not excluded by those specific bounds. The 79 absence is essential to the table's last three rows as given.

## 5. Global allocation
Let T=tau(a), r=omega(a)>=1. Counts by type are
 N0=T-2^r, N+=2^(r-1)-1, N-=2^(r-1).
Start from per-packet baseline costs (25,30,20); their sum is 25T-30. Every packet containing none of the five scarce ordinary primes 7,19,31,127,199 has at least its baseline cost. For a packet that does contain one or more, assign it exactly its first present scarce prime in that order, with 127 and 199 tied to the final preceding tier. Each scarce prime belongs to AT MOST ONE packet (may instead be on five side). Thus it can be assigned at most once. The maximum possible savings relative to baseline for the five tokens, in order, are 28,28,28,25,25, sum 134. Even if we neglect any additional constraints on ownership, we obtain the universal bound
 X >= 25*T-164.                                        (4)
A sharper bound uses the exact cost matrix of Section 4: assign the five distinct scarce tokens to at most N0,N+,N- packets of each type, selecting a maximum-weight matching with savings baseline minus tier cost, or leave token unassigned. Subtract the maximal total savings from 25T-30. This is a five-token necessary-condition calculation independent of exponent sizes, and can use known five-side token absences to improve it. For squarefree a, r=1..6, it gives X>=2,9,59,236,636,1436 respectively; for odd H2 combine with independently proved X>=33. This strengthens concrete finite divisor restrictions but is still a lower bound on X.

## 6. Actual charge loss and modulo-5 terminal obstruction for pure infinite rays
Consider the fixed-X unbounded-a subsequence and packetwise limit of odd-packet-escape Sections 5-7. If an escaping packet index d_j is squarefree, Section 2 proves it has a positive-charge root p_j>=2d_j+1 tending to infinity. Consequently the total persistent charge of that limit packet is <=W_d-1, not merely <=W_d: any finite set of persistent vertices is eventually disjoint from p_j. If r0 stable index primes and r total, there are exactly 2^r-2^r0 escaping squarefree packets; each loses at least one charge, so total persistent binary charge <=X-(2^r-2^r0). This is compulsory lost charge, not a claim that all remaining charges persist.

On every sufficiently late pure unary ray in the odd-a stratum, p_next=2^h p-1 with h odd, and both labels are nonzero mod5 and not -1 mod5 (pure row). The only states are 1,2,3, and the exact transition table for h=1,3 mod4 respectively is
 1 -> 1,2
 2 -> 3,0 (forbidden)
 3 -> 0 (forbidden),3.
Thus every infinite pure ray is eventually of exactly one of the types:
 I: p=1 mod5, h=1 mod4 throughout;
 III: p=3 mod5, h=3 mod4 throughout.
There can be at most one transition through state 2. Type III vertices beyond the initial row have h>=3 and are 7 mod8, which cannot be true binary roots. For any fixed late label on such a limiting ray, actual solutions containing it must therefore have a positively charged row or a branching row further up before reaching a source root. If the first exit is charged unary, different ray starts cannot share it without first merging at a branch; at a branch with k children, at most k distinct initial rays can use it as their first exit. For any finite collection m of type III limit rays in a packet and any B, select one stabilized label above B on each (disjoint). In all sufficiently late actual completions this implies
 m <= sum_(p>B) w_p + sum_(branch p>B) number_of_children(p),
where both sums are in the packet. In particular without escaping branching, each such ray requires a separate escaping charge. Type I rays and coupled Type III merges are not ruled out.

Further direct terminal lemma (no limit or bounded width): if a root p of an odd-a packet is NOT 1 mod5, there is a charged row, branching row or leaf at label >=p/4. Indeed if p is not exceptional, it is pure unary and h=1 by root order, with child q=(p+1)/2. If q is not exceptional, q=1 mod4 (because p=1 mod8) implies h_q=1, and its child s=(q+1)/2>p/4. If s has zero own charge, s mod5 in {1,2,3}. Two h=1 transitions, with p,q nonzero mod5, force s=q=p=1 mod5. Thus s must be charged, or an earlier exceptional case occurred. If Q_d is not 1 mod5 then at least one root p is not 1 mod5, so its packet has an exceptional vertex >=(2d+1)/4. For d=q^j where q=3 mod4, alternating quotient gives Q_d mod5 in {2,3}; this holds for every j. Therefore these layers require large exceptional vertices independently of ray lengths. This does not show how to bound such vertices.

## 7. Checks and scope
Run python3 check.py. Two exact factorization methods for the prefix table, exact fraction comparisons for all tier entries, direct primality/divisibility for small index collision paths, exact five-token matching, modulo-5 transition table. The replay log matches. Universal tail and residue arguments are proven above; finite controls do not substitute for them. No full proof for two or more arbitrary jointly escaping rays, unbounded leaves, or X->infinity; no absolute upper bound for X or a; no Lean/kernel check. No exhaustive novelty-priority audit.

Sources:
- Preceding packet limit and normalization proof: https://github.com/miracleyacchi-lab/open-math-research/blob/9225ef4e68f47f68c386815384280eba9d5372d5/Erdos1052/Reports/odd-packet-escape-20261215/PROOF.md
- Prior e=4 mod8 branch and mandatory 313 tree: odd-transfer-coloring/PROOF.md and DEFICIT.md, https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Root mod8 and primitive-root facts: locally checked cyclotomic_valuation/PROOF.md section 6.
- Small index collisions: locally checked source_bundle/PROOF.md section 3.
- Earlier sparse-convolution report reviewed from GitHub: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/asynchronous-sparse-convolution-20261213/PROOF.md . Those density/complexity results differ from the present charge allocation and terminal argument.
- Graham path comparison: https://www.fq.math.ca/Scanned/27-5/graham.pdf
- Official H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
