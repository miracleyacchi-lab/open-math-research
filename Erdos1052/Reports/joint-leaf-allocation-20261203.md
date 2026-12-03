# Joint low-leaf allocation and transfer pricing (2026-12-03, M/C/P/O)

Original H2 remains OPEN; target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Starting shared ledger b20528490efba19c450de88ee6ead032d40a67e1; LEDGER_SOURCE.txt records 415f59307cc1fdff4b94a752a5bb85cc0a4c4b44; VERIFICATION.md bcec3ec0a1c0ed584594f683baf2ca583a594cfb. Prior adaptive-gap and forced-parent RUN.sh both replayed successfully. Archived anchor13 already excludes high-dyadic e=2 mod4, so that is not new. No official submission, assignment or lease change.

## General simultaneous envelope (M)

Exact E, unique ordinary-prime supply, D2,D5, X,Y,Z(x)=5^x/2^floor(log2(5^x)), F(S)=prod(1+1/p). As before F(D2)=Z(X)/(1+2^-a), F(D5)=2/[Z(X)(1+5^-e)], Y=floor(log2(5^X)), Y<=a, X<=e. All groups below are downward-closed ordinary-prime forests with unique supply, all labels 1 mod3. Select the smallest child at each parent to partition each forest into ascending leaf paths. Every path beginning at p has product <=U(p)=(p+1)/(p-1), by q>=2p-1 and telescoping. Proof cutoff K=16384. Define L(p)=min(K,2p(p+2)-1), and E(p)=(1+1/p)*max(U(L(p)), E(q) for allowed primes p<q<L(p) with q+1=2^h5^w p). This bounds a path: any branching next parent is >=2p(p+2)-1, any jump >=L(p) uses U, and the only remaining possibilities are the finitely many enumerated unary parents. High leaves have distinct smooth pairs; G=sum_{h>=1,w>=0,2^h5^w>K+1} (2^h5^w)^-1=28637/51200000; C=1/(1-2G)=25600000/25571363 bounds all high-leaf paths. In disjoint groups, low-leaf subsets A_i are disjoint. Necessary F(S_i)<=C prod_{ell in A_i} E(ell). Assign unused low leaves arbitrarily to enlarge caps. This is a finite simultaneous allocation test with no upper limit on actual prime magnitudes, depth, number of leaves or branch count. Successful allocations are only relaxed witnesses, not actual forests.

Low leaves and exact path caps:
|leaf|E|
|--:|--:|
|7|16778240/13483209|
|19|52432000/47789211|
|31|167782400/159554037|
|79|41945600/41006649|
|127|83891200/83176491|
|199|209728000/208113249|
|499|32770000/32651319|
|1249|20481250/20462367|
|1279|83891200/83766279|
|1999|262160000/261980553|
|4999|81925000/81898617|
|5119|83891200/83864577|
|8191|268451840/268369923|
|12799|209728000/209686017|

When 79,157,313 are forbidden, omit 79; independently recomputed remaining caps agree. All-size upper envelopes approximately 1.5061460756 (all 14 leaves) and 1.4724310408 (13 leaves). The numerical algorithm tests every subset A with product P(A); for two other requirements y,z, test all disjoint B in its complement with y<=P(B)<=P(complement A)/z. Lower requirements divided by C; all rational comparisons exact.

## Odd e (M/C): full-range exclusion of 67 X values in 1..100

Odd e gives 3 as a D5 root, so a=4m+2 and all other primes 1 mod3. Split A±=2^(2m+1)±2^(m+1)+1, coprime and product 2^a+1. Complete half forests have W_++W_-=X, where W includes the factor's source 5-valuation. For m>=14 independently reprove W>=2. W=0 in plus gives F>3/2; W=0 in minus implies one Mersenne leaf and a single chain with p_j=1+2^(j+1)(2^m-1), j=0..m, via binary expansion of 2^(m+1)-1. Odd m gives composite leaf; m=b*v even with b power of 2 and odd v>=3 gives proper divisor 2^b+1 of p_(2b-2); m a power of 2 >=16 gives a proper divisor 11 within j=0..9. W=1 gives F in [5/4-2^-13,5/4+2^-13]. Adaptive exact tree for 3-free ordinary w-budget <=1, forbidden 7 or forbidden 19 separately, closes in 2 and 57 states: next p+1<=(2r+2(1-w)+8/3)L/(L-f) with prefix product f<L, r roots, used w; all subsets of frontier and smooth multipliers checked. Independent reverse factorization checks every transition. Hence W=1 forces both 7,19. Complement minus the D5 root3 has neither and has cap <1.103183 by the path envelope. Exact product upper (5/4+2^-13)*(4/3)*cap is less than required 2/[(1+2^-58)(1+5^-41)], contradiction. No previously known lower X required.

For X<=100, eta=2^-14+2^-29, exact endpoint checks 1+eta<Z(w)<2(1-eta) for w=1..100 force normalized half ratios F(S±)=Z(W±)/(A±/2^(2m+1)). Thus Z(W+)Z(W-)=Z(X). Three disjoint groups S+,S-,D5 minus3 have lower requirements (1-eta)Z(W+),(1-eta)Z(W-),(1-eta)*3/(2Z(X)). Enumerate all unordered W pairs >=2 summing to X with normalized product Z(X). If Z(X)>3/2, exact comparison Z(X)>(3/2)*(1+eta) excludes a>=58 directly. Else simultaneous leaf allocation. Exactly these 33 X values in 1..100 are not ruled out at a>=58: 35,38,39,41,44,45,47,48,50,51,53,54,56,57,66,67,69,70,72,73,75,76,78,79,82,84,85,88,94,95,97,98,100. The other 67 imply a<=54 (42 simple abundance,25 split/packing). The exact 14 small binary source factorizations for a=2,6,...,54 leave only 2,6,22 as binary supports compatible with odd e. At 2,6 X=1,Y=2 so D5={3}, e=1. At22 X=4,Y=9 and 7,19 already D2; other D5 labels besides3 >=31 (13 would supply7), at most7 such labels. (4/3) prod_{j=0}^6 (32+2j)/(31+2j)<1024/[625(1+5^-41)], contradiction. Hence all 67 X values excluded for arbitrary a and e>=41. In particular X>=35 without R2(X)=2 or an inherited X>=20 lower bound. No absolute upper bound on all odd-e X.

## High-dyadic e=4 mod8 (M/C)

t=v2(a)>=20. Unique true base root beta=2 mod3 supplies 3 and beta>=2^(t+1)+1; fixed five component 313->157->79. Remove beta,3 from D2 and fixed component from D5, leaving disjoint 3-free S2,S5 forbidding 79,157,313. Exact F(S2)=r2/[(1+2^-a)(1+1/beta)], F(S5)=r5/(1+5^-e), r2=(3/4)Z(X), r5=313/(160 Z(X)). etaH=2^-19 safely dominates corrections. For X=20..100, 37 values fail r2,r5>1; 18 more fail the two-group lower targets (1-etaH)*r2,(1-etaH)*r5 by leaf allocation: 27,30,36,37,43,48,49,55,58,64,65,70,71,76,77,83,86,96. Thus these 55 X classes cannot have t>=20, independently of prime sizes or e. With H2 dyadic exclusions t<=1 in those classes.

If u=a/2^t>1, prior forced-parent theorem ensures a positively charged nonbase cyclotomic packet S_v with T>0. Prior adaptive gaps give T>=4,T1>=5. For any such packet d=2^t*v/rad(v)>=2^20; cyclotomic normalizer A and reciprocal within [1-sigma,1/(1-sigma)], sigma=2^-d/(1-2^-2d)<2^-41. Thus A in [1-2^-40,1+2^-40]. For T<=100 exact endpoint checks force F(S_v)=Z(T)/A. Test all T in 4..X-5, three disjoint groups S_v,S2 minus S_v,S5, lower targets (1-etaH)*Z(T),(1-etaH)*r2/Z(T),(1-etaH)*r5. Safe preliminary rejects when (r2/Z(T))*(1+etaH)<1 or Z(T)>(939/640)*(1+etaH). Seven remaining X values 20,21,24,33,39,45,51 have no admissible T; hence a=2^t in these classes. This does not exclude arbitrary t or solve X20. Other 19 X values remain relaxed survivors.

## ALL-X price bound (M/C)

In same high-dyadic e=4 mod8 branch, Bp=count positively charged nonbase packets. Use 13 low leaves. For subset A set U(A)=min(939/640,C prod E(ell)). Fix M=146, eps=2^-40; for T<146 positive charges normalized exactly as above, endpoint checks verified. Lower price c(A)=min({146} union {T:4<=T<146,(1-eps)Z(T)<=U(A)}). Every actual T>=c(A) including arbitrarily large T. c(empty)=146. Define savings 146-c(A). Exact subset DP computes maximum total savings D(b) over at most b nonempty disjoint subsets. Partition DP and independent at-most-b packing DP agree:
|Bp|0|1|2|3|4|5|6|7|
|--|--|--|--|--|--|--|--|--|
|D|0|142|278|396|511|629|685|685|
|min X|5|9|19|47|78|106|196|342|
D(b)=685 for every b>=6 (verified through13; at most13 nonempty disjoint masks). Therefore X>=5+146 Bp-D(Bp)>=146 Bp-680, so Bp<=floor((X+680)/146) and prior Omega(u)<=2 Bp yields explicit stronger count bound for many finite X. This holds for every X, not a finite transfer scan. Earlier asymptotic O(X/log X) may dominate at very large X. Still no absolute X cap, nor t cap when u=1.

## Verification and limits

Full local ZIP erdos1052_joint_leaf_allocation_20261203.zip SHA256 e57fbf739039e50e028d88cc879cfaf87239acde0c1fbb51b632ce157a5a3137. Full README, primary/independent Python programs, exact JSONs, elementary Lean candidate, RUN.sh and hashes included. Primary verification.json SHA256 82dab58f34c6828c4d6bf57f83407889ac01b05ad4c888a7da017fb5e51c63f8. 795 complete allocation queries,536 negative,259 relaxed witnesses; independent negative enumeration 10,062,266 second masks; 8,192 prices, 3,852,947 primary and 10,363,093 independent DP updates; 59 complete adaptive anchor states,57 accepted edges,14 small exponents. Both exact implementations and rerun matched; ALL_JOINT_LEAF_ALLOCATION_CERTIFICATES_REPRODUCED, SHA256 and ZIP integrity verified. No new Lean acceptance (LEAN_NOT_RUN). This remote report is a condensed proof/certificate summary, not an upload of the complete archive. General adaptive termination remains open: larger-charge exploratory searches had unresolved near-target prefixes and are not proof. Original H2 still open. Next impose actual source products on surviving allocations, especially seven pure-dyadic classes; handle unrestricted X and the low-dyadic/internal-anchor e=2 mod4 residual.
