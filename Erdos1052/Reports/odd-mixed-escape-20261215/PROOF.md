# Global compactness for unbounded transfer, mixed-ray denominator obstruction, and a finite-tail cap
2026-12-15 JST. All-size paper-level necessary conditions for the actual assigned odd-a H2 stratum. Unlike the earlier packetwise analysis, the limit here permits X->infinity and arbitrarily many positively charged rows. Exact finite graph certificates yield a new conditional numerical upper bound on X. No unconditional absolute bound or official H2 closure; no Lean verification.

## 1. Setting and uniform tail estimate, even when X is unbounded
Let n=2^a5^e prod p be an actual single-five UPN, with ordinary distinct primes p outside 2,5, a odd. Every ordinary prime has unique supply of multiplicity one. Its row is p+1=2^h5^w prod children, h>=1,w>=0, descendants smaller. Let X be binary-side five-charge, Y=floor(log_2 5^X). Then e>=X, a>=Y and 2^Y<5^X<2^(Y+1).
Use the prior odd-transfer-coloring H2 deduction e=4 mod8, and fixed actual root 3 (binary) and root 313 (five), the latter with forced descendants 157,79. All other ordinary rows are 1 mod3, so h+w odd. The total ordinary abundance F satisfies F(1+2^-a)(1+5^-e)=2. The following limit uses no bound on X, leaf count, charge or tree width.

Let B>=2 be an integer label cutoff (in this section only). Partition any finite forest into disjoint ascending paths by selecting one child at each nonleaf. Each path begins at a distinct leaf, and consecutive labels satisfy p_next>=2p-1. For any path with initial label p, its entire abundance is <=U(p)=(p+1)/(p-1), by the geometric comparison from abundance-cap/PROOF.md. A path starting at a leaf <=B has at most one suffix above B and that suffix has abundance <=1+2/(B-1). The number of such paths is at most
 L_B=floor(log_2(B+1))*(1+floor(log_5(B+1))),
since each leaf is 2^h5^w-1 with h>=1,w>=0. For paths beginning above B, sum their U(p)-1 over all smooth leaf pairs; as in the earlier abundance-cap argument it is bounded by
 S_B=2/(B-1) * [2(floor(log_5(B+1))+1)+5/4].
Indeed for w<=floor(log_5(B+1)), sum 2^-h5^-w over h satisfying 2^h5^w>B+1 to get <=2/(B+1); for larger w the full double geometric sum is <=(5/4)/(B+1). Then 2/(p-1)=2/(p+1-2)<=2(B+1)/((B-1)(p+1)).
Consequently, whenever E_B=2 L_B/(B-1)+S_B<1, the ordinary abundance from labels >B in ANY finite forest is at most (1-E_B)^(-1). This follows by multiplying the path bounds and using prod(1+x)<=1/(1-sum x) for nonnegative x with sum<1. E_B=O((log B)^2/B)->0, independently of X. This extends the fixed-X limit argument to unbounded transfer (the uniform estimate itself is inherited from the source-blind path cap).

Now suppose actual odd-a H2 solutions have X_j->infinity, so a_j,e_j->infinity. Pass to a diagonal subsequence on membership of each ordinary prime label (and, if desired, source color) to obtain a downward-closed limit forest. The ordinary child set of any stabilized p is intrinsic, given by factoring p+1, so it remains present; no prime may be supplied by two ordinary parents. Roots 3 and 313 with their complete fixed subtrees persist as roots. The total abundance of the actual solutions tends to 2. Uniform tail control above proves that the limit forest has EXACT abundance 2: below each B membership stabilizes, and the actual product divided by this prefix is in [1,(1-E_B)^-1]. Let B increase. The limit forest must be infinite, since a nonempty finite complete forest telescopes to 2^H5^W/A (A its ordinary root product), and A is divisible by 3*313 and coprime to 10, so this cannot equal 2. This conclusion is about limits of actual solutions, not a claim that arbitrary locally valid forests of abundance 2 can extend to UPNs.

## 2. Finite-leaf limit: rational product of genuinely mixed rays
If a limit forest has finitely many leaves, it has finitely many branch vertices: every finite downward-closed prefix has branch excess sum(k-1)<=its number of leaves, which is bounded by the total number of limit leaves. (Downward-closed prefixes may be formed by a label cutoff.) Each component has a leaf since labels decrease downwards. There are finitely many components. Hence after a finite complete prefix including all branch vertices and all finite components, the remainder consists of m>=1 disjoint infinite UNARY rays; these are not assumed pure. Choose their initial labels p_i in the prefix. Let D be the product of the terminal roots of the finite components (excluding the initial ray labels), and H,W the full prefix height/charge. In particular D is squarefree, gcd(D,10)=1, and 939=3*313 divides D. For each ray write
 p_(i,j)=m_(i,j) p_(i,j-1)-1,  m_(i,j)=2^h 5^w, h>=1,w>=0,h+w odd;
 M_(i,j)=prod_(l<=j)m_(i,l), theta_i=sum_(j>=1)1/M_(i,j).
Then alpha_i=p_i-theta_i>0 and the ray abundance beyond p_i is p_i/alpha_i (telescoping). Since prefix abundance is 2^H5^W/(D prod p_i), global abundance 2 implies
 Z=prod_i alpha_i=2^(H-1)5^W/D.                                    (1)
The denominator here is EXACTLY D in reduced form: H>=1 from the fixed root 3, and gcd(D,10)=1. Unlike a per-packet fixed-X product, arbitrary many charges can persist on a mixed ray; no limit of its total w is used. Also 3 and 313 remain protected odd factors of D, even if some terminal roots in the limit have parents that escape in the actual solutions.

A rate restriction valid for arbitrary m and arbitrary mixed multipliers: truncate each theta_i after all M_(i,j)<=U, where U>=1 is any positive integer; let M_i be its last retained cumulative product (1 if empty), N_i the next one, and write C_i=prod_(l!=i)p_l, P=prod_i M_i, C=sum_i C_i. The truncated product Z_U has denominator dividing the smooth integer P, so Z_U!=Z and Z_U-Z>=1/(DP). The omitted ray tails are <=2/N_i, because each multiplier>=2. A telescoping product difference gives Z_U-Z<=2 sum_i C_i/N_i. Hence
 sum_i C_i P/N_i >= 1/(2D), and min_i N_i <= 2 D C P.              (2)
This excludes arbitrary simultaneous mixed-radix gaps in the unbounded-X regime. For example if log N_i > sum_l log M_l + log(2DC) for every ray at some cut, no such limit is possible. It does not exclude dense multiple-ray limits.

## 3. A finite-state necessary condition for a single mixed ray
For m=1, theta=p_0-alpha has reduced odd denominator D by (1). At position j rebase theta to the remaining mixed-radix tail theta_j; recurrence
 theta_(j+1)=m_(j+1)theta_j-1.
Every tail is in (0,1] and has exact denominator D, because multiplication by a smooth integer preserves coprimality with D; hence it is actually in (0,1). Put r_j=D theta_j. Then
 1<=r_j<D, gcd(r_j,D)=1;
 r_(j+1)=2^h5^w r_j-D, 1<=r_(j+1)<D, h>=1,w>=0,h+w odd.          (3)
Every r_j after the first is odd. Moreover every multiplier in a valid transition is <2D. Define G(D) on odd integers r between 1 and D-1 coprime to D, with edges given by (3). An infinite single mixed ray requires a directed cycle in this finite graph; no assumption of eventual periodicity of an arbitrary nondeterministic path is made.

In fact it requires an SCC supporting a genuinely nondeterministic infinite path: if all cyclic SCCs are simple directed cycles then the path eventually repeats a fixed cycle and the multipliers become periodic. For a fixed repeating block of product M>1, let its affine update be q_next=M q-V with integer V. At its starting state q prime, choose k>0 with M^k=1 mod (M-1)q (possible since gcd(M,(M-1)q)=1). After k copies the label M^k q - V(M^k-1)/(M-1) is divisible by q and strictly larger than q. Contradiction. This argument also explains why a mere existence of a cycle is not sufficient for a prime-ray realization. The checks below use the stronger easy-to-certify condition of acyclicity; no general acyclicity assertion for arbitrary D.

## 4. Exact finite denominator exclusion, D/939<=10000
In the actual H2 branch the prior mandatory-label results give 103->13->7, 73->37->19, 61->31, 397->199, besides 313->157->79. All corresponding endpoints must persist and their ordinary supplier is fixed. An extra finite terminal component root p cannot contain a forced child without its forced parent, cannot use 3 or the fixed 313 subtree, and its complete intrinsic downward closure must have all rows 1 mod3 and no duplicate ordinary supply. These are necessary conditions only; using fewer mandatory constraints than known is safe.

For D=939*b, b<=10000, every extra terminal root is prime <=10000. candidates.py builds its intrinsic closure in increasing prime order by exact trial factoring, eliminating repeated child labels and intersecting descendant closures, and rejects fixed-label intersections. It then imposes the listed mandatory parent constraints on the complete subtree. Enumerate subsets with disjoint closures and product b<=10000. Exactly 27 candidate root labels and 33 distinct candidate products including b=1 result. Some may not occur in actual solutions. The enumeration is complete for the claimed finite denominator cutoff; no cutoff on a,e,X or heights is made.

For each of the 33 denominators, check.cpp constructs G(D) by reversed edges: for a target t, let h=v2(t+D), let x=(t+D)/2^h odd; each predecessor is x/5^w for 0<=w<=v5(x) with h+w odd. All are coprime to D when t is. Sink deletion proves each graph is acyclic. check_forward.cpp independently generates edges in forward direction from multiplier ranges and deletes sources. Both give identical state and edge counts, zero residual states, and identical longest path weighted lengths. There are 35,059,128 odd states and 26,781,348 directed edges in total. The weight of an edge with multiplier m is ceil(log_2 m) (integer bit length of m-1); write J(D) for the maximum sum of weights along a path. Exact results: J(939)=38; the largest J over all 33 graphs is 133 (D=936183).

Thus a sequence of actual odd-a H2 with X->infinity and a finite-leaf diagonal limit must have at least two infinite mixed rays OR a terminal root product D>9,390,000; in the single-ray case the stated lower bound on D is necessary. This is a new finite-denominator exclusion in the UNBOUNDED-transfer regime, irrespective of how many positively charged rows occur on the ray. Infinite-leaf limits remain possible; no claim that their nonexistence is proved.

## 5. Finite actual tail: explicit conditional transfer upper bound
The preceding graph certificates can be used without taking a limit. Suppose an actual odd-a H2 ordinary forest has one component formed by a complete subtree with root p0, followed by k>=0 successive unary ancestors, each with multiplier m_j=2^h5^w, h+w odd (w unrestricted). All other components are complete finite trees with root product D. Assume D includes 3 and 313, and b=D/939<=10000. This shape implies D is one of the certified candidates. No bound on size or branching inside the complete p0 subtree is assumed. The initial subtree and other components form a finite prefix; let H,W be its height and charge. For this theorem p0 is a specified label, not an absolute constant.

The finite mixed-radix sums theta_k=sum_(j=1..k)1/M_j and M_j=prod_(l<=j)m_l give the exact ordinary abundance 2^H5^W/[D(p0-theta_k)]. Put alpha=2^(H-1)5^W/D (positive, exact denominator D). The global abundance identity then gives
 p0-theta_k=alpha(1+2^-a)(1+5^-e).
Define delta=alpha[(1+2^-a)(1+5^-e)-1]>0 and the ideal initial tail theta*_0=p0-alpha=theta_k+delta. Since a>=Y, e>=X and 5^X>2^Y, and alpha<=p0, we have
 delta < 3 p0 2^-Y.                                                (4)
Rebase ideal and actual tails after j steps:
 theta*_j=theta^act_j+M_j delta,     theta*_(j+1)=m_(j+1) theta*_j-1.
Every actual suffix tail is nonnegative and <=1, ending at zero for j=k. All ideal tails have exact denominator D and are positive. If theta*_0>1, delta>=1/D. Otherwise follow ideal tails as long as they stay below 1 (they cannot equal 1). Every valid step is governed by (3). The initial state may be even, but the next is odd and the initial valid multiplier is <2D, because theta*_0>=1/D and m theta*_0<2. Therefore for every valid prefix, M_j<=2D*2^J(D) by the weighted path certificate (including j=0).

If all ideal tails through j=k stay below 1, theta*_k=M_k delta>=1/D, giving the required lower bound already. Otherwise let j+1 be the first ideal tail above 1. Since theta*_(j+1)>=1+1/D while theta^act_(j+1)<=1,
 m_(j+1) M_j delta >=1/D.
Also theta*_j>=1/D, while theta^act_j=(1+theta^act_(j+1))/m_(j+1)<=2/m_(j+1). With eps=M_j delta these yield
 1/D <= 2/m_(j+1)+eps <= (2D+1)eps.
Thus delta>=1/[D(2D+1)M_j]. In every case (including initial above 1 and k=0) the uniform lower bound
 delta>=1/[2D^2(2D+1) 2^J(D)]
holds. Combine with (4):
 2^Y < 6D^2(2D+1) 2^J(D) p0,
 5^X < 12D^2(2D+1) 2^J(D) p0.                                  (5)
These are directly upper bounds on X for the indicated finite shape; no asymptotic approximations or transcendence theorem. The largest integer coefficient 6D^2(2D+1)2^J(D) among the 33 is <2^197, so uniformly for b<=10000,
 5^X < 2^198 p0.                                                  (6)
In particular p0<=10^12 would give X<=102 in this finite-shape class. For D=939 alone, J=38 and (5) yields 5^X<2^73 p0 (p0<=10^12 gives X<=48). The prefix p0 could be large or unbounded; neither its bound nor the single-tail shape nor the root-product cutoff is established for all solutions. The earlier X>=33 remains independently valid. These are not unrestricted upper bounds. They are effective for any specified p0 and certified D.

## 6. Reproduction and scope
Run:
 python3 candidates.py 10000 > candidates.txt
 g++ -O3 -std=c++17 check.cpp -o check
 ./check < candidates.txt > graph.log
 g++ -O3 -std=c++17 check_forward.cpp -o check_forward
 ./check_forward < candidates.txt > graph_forward.log
 python3 verify.py
The graph columns are b,D,number of odd coprime states,number of directed edges,remaining states after deletion,number of surviving branching states (reverse only),maximum weighted path length. Forward build omits the branching column. verify.py compares both logs, checks the exact constants and verifies small synthetic mixed-tail truncations. The graphs use no probable-prime acceptance. The only primality tests for candidate extra roots are exact trial division up to 10000. The proof uses a finite denominator restriction for the numerical graph claim, not a finite restriction on actual source exponents. The graph condition for any D, the compactness and mixed-rate lemma hold for arbitrary size. No complete proof of the unbounded-X or fixed-X a-escape; infinite leaves, multiple dense mixed rays and unrestricted denominators remain. No priority audit, Lean check, or official submission.

Sources:
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Odd stratum e=4 mod8 and mandatory prime/parent certificates: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Path estimate: Graham, https://www.fq.math.ca/Scanned/27-5/graham.pdf , extended to both smooth factors in local abundance_cap/PROOF.md.
- Fixed-X packetwise limit and pure ray: https://github.com/miracleyacchi-lab/open-math-research/blob/9225ef4e68f47f68c386815384280eba9d5372d5/Erdos1052/Reports/odd-packet-escape-20261215/PROOF.md
- Previous mixed branch budget: https://github.com/miracleyacchi-lab/open-math-research/blob/4775189721b03f53fb0cceea5acda087fafe5fa6/Erdos1052/Reports/odd-terminal-budget-20261215/PROOF.md
- Previous pure-ray rate and compression: https://github.com/miracleyacchi-lab/open-math-research/blob/c329a46620cb78d3a98024d923d5ba128366854b/Erdos1052/Reports/odd-run-complexity-20261215/PROOF.md
