# Two bounded charged-leaf witnesses for all Wall-nested extensions

2026-12-15 JST. Paper reduction plus exact finite certificate controlling an infinite tail. No H2 closure, no general absolute bound on a or total leaves, no Lean or official submission. This strengthens Reports/wall-extension-leaf-witness-20261215 and wall-nested-six-root-exclusion-20261215. The prior leaf and root estimates are not counted again.

## Statement

Assume a genuine single-five unitary perfect n=2^a 5^e product(P), where P consists of distinct ordinary odd primes other than 5. Suppose a=18u and e=4v with u,v positive odd integers. If this is not Wall's known fifth number, the added forest has at least two distinct positively five-charged leaves p=2^h5^w-1, w>0, with p<=81919; at least one of its leaves is 1249 or 1279. Thus the two charged witnesses can be chosen in

    {1249,1279,1999,4999,5119,12799,20479,31249,49999,51199,79999,81919},

with one in {1249,1279}. Each witness has w<=6. In particular, among Wall-nested solutions with at most one additional charged leaf, the absolute bound a<=18 holds (with equality only at Wall's number). This does not bound the total charged leaf count from above. Pairwise-disjoint added supports of distinct extensions occur at most twice, since each must contain 1249 or 1279.

## 1. Exact reduction (inherited)

The unitary identity is (2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p. By ordinary valuation one, every ordinary prime is supplied by exactly one numerator, once. Odd-quotient divisibility forces the intrinsic closures of 2^18+1=5*13*37*109 and 5^4+1=2*313. The core P0={3,7,11,13,19,37,79,109,157,313} has exact abundance balance at a=18,e=4. Added primes have no old ordinary child, and are a disjoint union of complete source forests. Every added p is 1 mod3, since the unique supply of 3 is already used. Hence each added row p+1=2^h5^w prod(children) has h+w odd. Distinct leaves give distinct smooth pairs (h,w).

Use the proved nontrivial-extension prerequisite u,v>1 from Sections 1 and 3 of wall-nested-six-root-exclusion-20261215/PROOF.md (a=18 consumes all dyadic height; e=4 would leave all extra rows pure, contradicting the even-support packet Phi_(6q)(4), for prime q|u, q>=17 by the inherited divisibility screens). Thus a>=54,e>=12. This prerequisite is used as a prior paper proof, not Lean verified. No H2 congruence filter or e>=41 assumption is needed below.

Let F be the abundance product of the added ordinary primes. Ratio of the exact two balances gives

    LOW <= F < T,
    T=(1+2^-18)(1+5^-4),
    LOW=T/[(1+2^-54)(1+5^-12)].

Since every included factor 1+1/p<T, all added labels p>=624 (exact floor). The positive required reciprocal budget is G=1-1/LOW, approximately 0.001601248589. If U=sum_added 1/p<G then F<=1/(1-U)<LOW, a contradiction. (Use 1+x<=1/(1-x) and prod(1-x)>=1-sum x.)

## 2. All-size improved path envelope

Choose one child per nonleaf, giving disjoint ascending paths starting from every actual leaf. Each next label q=mp-1 has even effective multiplier m>=2. If the parent has another ordinary child, m>=2*624=1248; otherwise m=2^h5^w with h>=1,w>=0,h+w odd. Thus with K=1024 (or K=512), every possible m<=K is in the explicitly enumerated smooth parity list. For any m>K, q-1>=(K+1)p-2. In all cases subsequent labels satisfy q-1>=2(p-1), so the entire reciprocal sum of a path starting at p is <=2/(p-1), irrespective of length.

For integer depth d>=0 define C_0(p)=2/(p-1) and

    C_d(p)=1/p+max(2/((K+1)p-2), max_{eligible m<=K} C_(d-1)(mp-1)).

Here eligible means the smooth parity list, retaining every prime q=mp-1 and possibly composites. Reject a candidate only on exact divisibility or a valid strong probable-prime compositeness witness. We do not need to certify that retained labels are prime. The initial term in the maximum bounds all large multipliers, including all branches and termination. Induction on d proves C_d(p) bounds the whole path even if its length is arbitrarily large. Every C_d(p)<=2/(p-1): the bound holds at depth zero and 1/p+2/(2p-2)<=2/(p-1). In increasing m order one may skip all later candidates if their crude bound 2/(mp-2) is already <= the current maximum. No valid path is excluded by this pruning.

For the primary certificate use K=1024,d=5. The alternative uses K=512,d=6 and different strong compositeness witnesses. Both use exact Fraction arithmetic and deterministic trial division for all actual small leaf candidates. Their results have different envelopes but identical conclusions.

## 3. Infinite leaf tail

Let B=2^24. Enumerate every (h,w) with h>=1,w>=0,h+w odd and 624<=2^h5^w-1<=B. This tests 54 pairs and exactly 24 primes. For leaves above B, sum 2/(p-1) using

    2/(p-1)<= [2(B+1)/(B-1)]/(p+1).

For fixed w with 2*5^w<=B+1, let h_w be the first positive h of the required parity with 2^h5^w>B+1; the sum over all such h equals 4/(3*2^h_w*5^w). For all remaining w, the entire h sum is 2/3 for even w and 1/3 for odd w, times 5^-w. Pair consecutive w and sum the geometric progression with ratio 1/25. Omitting the w=0 column gives an upper bound for mixed leaves only. For pure leaves above B, h is odd (the only even prime exponent is 2), so the single odd-h geometric progression suffices. Distinct leaf labels ensure this overcount includes every actual leaf at most once in the upper budget. This is an infinite-tail estimate, not an assumption that all leaves are below B.

## 4. Certified inequalities

For each of the 24 prime leaves <=B use C_d(p); for all higher leaves use the exact parity-grid tail. The checkers calculate all quantities as rational fractions; rounded decimals below are descriptive only.

(a) All leaves except 1249 and 1279: total path mass <=0.001465669993 (primary), strictly below G. Hence at least one of these two is an actual leaf. This strengthens the earlier three-element witness including 1999.

(b) All pure leaves, with no cap on their number or labels: total mass <=0.000197444152. The maximum bound among individual mixed-leaf paths is C_5(1279), approximately 0.001393354110. This follows by comparing each mixed leaf <=B and checking 2/(B-1)<C_5(1279) for higher leaves. Thus even all pure paths and one mixed path have mass <=0.001590798262<G. At least two mixed leaves are mandatory, with arbitrary total number of pure leaves.

(c) Suppose at most one mixed leaf <=81919. Bound that one by C_5(1279), all pure leaves by their full pure envelope, and ALL mixed leaves >81919 by summing C_5(p) for 81919<p<=B and the complete infinite mixed tail above B. Total is <=0.001601135970<G. Contradiction. This gives the stated finite charged palette by exact leaf trial division. Together with (a) at least one of the two charged witnesses can be chosen in {1249,1279}. There is no bound assumed on the number of remaining mixed leaves, or on roots or path lengths. The alternative implementation gives upper mass 0.001601104590<G. Thus the certificate proves the unrestricted-size statement for this branch, including e=12,20,28,36 which the literal H2 excludes.

## 5. Verification and limits

check.py and check_alt.py each ran twice with identical respective logs. Primary: 54 tested leaf pairs,24 prime leaves,12 multipliers,126 path-envelope states,621 compositeness-relaxation states. Alternative: 11 multipliers,121 envelope states,672 relaxation states; same tested leaves and witness cutoff. Alternative is a parameter/witness-varied replay of the same mathematical recurrence, NOT a fully independent algorithm. Exact comparisons are assertions, not decimal arithmetic. No finite search over a or e was performed. Exploratory SymPy script is not part of the proof; only the standard-library checkers are packaged.

SHA256 check.py 87f997416cbd31e0ef85516c3b538a19499f70edcb84d5a65d1bb721178e661b; check_alt.py 4b6437c622cc9b1fd714ddc6961966c0d4dd5bc73eeab8b14647693ceb6a184d; primary log f6880047e25ba7d0ae4b53fd8ddbcc7e557f5813d883abf0c0930007a37ecda8; alternative log bc8e0b1ddda093851ff5dfb9aa5005ea459e084c5920f52714ff4eae80e38e6b.

Sources: Wall (1975), The Fifth Unitary Perfect Number, DOI 10.4153/CMB-1975-021-9; original open problem https://www.erdosproblems.com/1052 ; archived literal H2 in Reports/h2-further-proof-20261207/TARGET_H2.txt; prior Wall-nested reports cited above. Live H2 direct page inaccessible this turn; original problem's public search record still open. No full archive or novelty audit. The result eliminates a structural subfamily regardless of exponent, but does not bound a in the remaining Wall-nested branch with multiple charged leaves, or other H2 branches. No official node closure, Lean/kernel/axiom check or submission.