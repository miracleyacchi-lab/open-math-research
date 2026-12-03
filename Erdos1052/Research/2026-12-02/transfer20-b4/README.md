# Erdős 1052 — complete X=20 remaining five-source branch and R2 parity restriction

2026-12-02 JST. M = paper deduction; C = executed exact computer-assisted finite exclusion; O = open. The original H2 is unchanged and remains open. No new Lean kernel acceptance or axiom audit. The source, ordinary supply and transfer identities are inherited from the shared ledger. Start ledger Git blob `716405ebd15cf359bf181002ecca274a1ff78e4c`, index `94e841fbd3ac33d57fcaf4af0bc6e3dc5dc3af94`. Read prior `charged_prefix_20261202` ledger entry, `anchor103_cap_20261202`, `divisor_chain_cap_20261202`, `discrete_transfer_prefix_20261202`, `even_packet_digits_20261202` public independent script (blob `c064fdaa6403ac2d58fcd993605e564cf6f710c3`). Earlier excluded branches are inputs, not new computations. Public reports and exact local code are distinct. No claim of historical priority.

## 1. Exact assumptions and the remaining X=20 case

Let a,e>0 and P a finite set of distinct ordinary primes (excluding 2,5), with

    (2^a+1)(5^e+1) product_P(p+1) = 2^(a+1) 5^e product_P p.       (E)

As in the previously established normalization K05/K06, every ordinary prime is supplied exactly once, and the two complete source forests D2,D5 are disjoint. Each ordinary vertex p satisfies p+1=2^h_p 5^t_p product(children), h_p>=1,t_p>=0; children are smaller ordinary primes. Define X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h. Put F(S)=product_(p in S)(1+1/p). Then 2^Y<5^X<2^(Y+1), Y=floor(log2(5^X)), e=X+sum_D5 t, Y<=a, F(D5)=2^(Y+1)/(5^X(1+5^-e)). The exact original H2 includes e>=41 and 8 not dividing e, as well as the explicit residue exclusions recorded in the search code. Previous results exclude X<=19; R2(20)=2; X20 with odd e was excluded by anchor103; X20 with e=2 mod4 was excluded by even_packet_digits. We close the remaining e=4 mod8 case. We do NOT claim an absolute upper bound on a or X.

For X=20, Y=46. Assume e=4u, u odd. 626=5^4+1 divides 5^e+1. The fixed ordinary source root 313 has children 157, then 79, with 79+1=2^4*5. Its complete component has h total6, t total1 and F0=320/313. By unique ordinary supply this component is disjoint from every residual component. The residual root product must be (5^e+1)/626. Its complete forest has total h budget H0=40 and target abundance

    T_e=T*5^e/(5^e+1), T=2^47*313/(5^20*320)=2^41*313/5^21.

## 2. Sound finite enumeration, not a prime-size cutoff

Every actual residual forest, sorted by increasing label, supplies a unique path in the search tree. At a prefix, maintain its unparented ordinary roots, largest label last, remaining h budget H, used t budget w, and F=N/R with N=2^(40-H)*5^w and R the product of prefix roots. All children of the next vertex already occur and are currently unparented roots. Thus the next label is p=2^h*5^t*m-1, where m is the product of a subset of those roots, 1<=h<=H and t>=0. It must be distinct and outside the base component. Update R to R*p/m and N to N*2^h*5^t. All actual primes pass the one-sided modular composite screens. Admitted labels need not be proved prime: allowing additional composite labels cannot invalidate an exclusion of the larger search space.

If F>=T there is no completion. For H>0 and F<T, let E0 be the least e satisfying the actual H2 five-exponent restrictions, e>=max(41,X+1+w), and T_e>F. Such e exist arbitrarily large (for example sufficiently large e=4q with q an odd prime avoiding the finite exclusions). Use L=T_(E0), so F<L<=F_final<T for every actual completion. Necessarily

    lo=max(last+1,floor(F/(T-F))+1) <= p <= floor(H*L/(L-F))=hi.

For the lower bound use F(1+1/p)<T. For the upper bound, at most H vertices remain and all are >=p. If p>H, F_final<=F(1+1/p)^H<=F/(1-H/p); solve for p. If p<=H, the upper bound is automatic. This finite next interval depends on the prefix and is valid at every possible prime size. The depth is at most H0, so the exhaustive tree is finite; resource limits explicitly return OPEN, never CLOSED. No assumption about the size of a, e, the primes, root count or leaf count enters this argument.

Because e is even, 3 is not a source root and every ordinary root satisfies ord_p(5) with v2 exactly 3. Thus p=1 mod8, h=1 and 5^(4*oddpart(p-1))=-1 mod p. If p=2 mod3, then 3 is one of its children; there is at most one such vertex in the entire exact forest. For even e the product of all ordinary five-source roots is (5^e+1)/2=1 mod3, with no root3, so no root can be 2 mod3. The independent mode1 search uses this additional necessary test. Base component already supplied separately. If 3 is absent from D5, all its ordinary vertices are 1 mod3. If 3 belongs to D5 it is the first residual vertex, with h=2,t=0. These two exhaustive modes do not require a prior assignment of 3.

At H=0 the residual product must satisfy 626R=5^(X+1+w)+1, with the actual H2 five-exponent restrictions. If H=1, the last vertex is a root with h=1. Let U be the product of the old roots left unconsumed, m=R/U, z=5^t, C=626 and Ebase=X+1+w. The exact terminal equation is

    (2*C*R-5^Ebase)*z = C*U+1.

The coefficient must be positive; the primary enumerates z with the exact upper limits C*R+1 and the next-label interval, recovering U and checking divisibility. The independent mode1 verifier instead enumerates all subsets of old roots eligible to remain source roots, solves for z, and requires an exact power of 5. Old roots failing a necessary source-root test must be used as children of the final vertex; if their product is Bbad, its label must be >=2*Bbad-1. We use this when precisely one unit of h remains. Actual primes are pairwise distinct, so this product bound is valid. The independent mode0 verifier has no such last-vertex inversion or forced-parent pruning; it generates all next vertices in the interval and checks the terminal ratio and source congruences. All pruning is one-sided, proved necessary for actual completions.

## 3. Actual complete execution (C)

All four final runs returned CLOSED, no survivors, no pending nodes. The primary `search.py` ran in bounded chunks, resumed with its complete saved stack (no discarded branches). Mode1 independent verifier also resumed. Mode0 primary and independent reruns after final source preparation matched their JSON byte for byte. Full mode1 reruns were not additionally repeated after independent agreement; the two complete executions constitute independent implementations. No checkpoint remains in the final bundle. The independent mode1 verifier differs in root-subset generation, traversal order, exact bound arithmetic, modular prime screen, terminal inversion and the extra necessary mod3 root test.

| Mode | Implementation | Nodes | Tested labels | Pending | Survivors |
|---|---|---:|---:|---:|---:|
| 3 absent | primary | 37,667 | 335,737 | 0 | 0 |
| 3 present | primary | 2,874,004 | 29,961,437 | 0 | 0 |
| 3 absent | independent | 49,299 | 172,343 | 0 | 0 |
| 3 present | independent | 2,874,003 | 29,961,437 | 0 | 0 |

Primary and independent mode1 tested-label counts, composite rejections 26,466,165, and expanded nodes 2,060,862 agree. The one-node difference is the extra necessary root mod3 test: forced-parent rejections 621,269 vs 621,270; terminal inversion states5 vs4. The largest derived necessary next-label bound in mode1 was 2186102549226814231, not an a priori cutoff. The largest admitted label was 1192092895507812499. Exact JSONs are included. Mode0 counts differ because the independent verifier does not use the primary terminal optimizations. `parity_audit.py` independently compares floor-sum DPs through X=38 and checks all exact inequalities used below.

Therefore all H2 with X20 and e=4 mod8 are excluded. Together with the prior X20 odd-e and e=2 mod4 exclusions and X<=19 exclusions this yields X>=21. This is a lower bound, not the requested absolute a upper bound.

## 4. All-X consequence for R2(X)=2 (M/C)

Let ell(w)=floor(log2(5^w)), T2(w)=5^w/2^ell(w), and R2(X) be the maximum number of positive parts of X with sum ell(w_i)=ell(X). Since log2(5) is irrational, every T2(w)>1 for w>0, and any equality of distinct normalized values is impossible. A positive part w can be split into two positive parts without carry exactly when some 0<k<w satisfies T2(k)<T2(w). In particular if it cannot be split, T2(w)<=T2(1)=5/4: for w>1 with T2(w)>5/4, use 1 and w-1.

If 3 lies in D2, T2(X)>(4/3). If R2(X)=2, choose w=19; exact T2(19)^2<4/3. For X>38, T2(X)/T2(19)^2 is a 2,5-unit in (1,2), of five exponent X-38, and equals T2(X-38). This gives a forbidden three-part split. Thus X<=38. Exact floor-sum DPs show that among X=20..38 the only X with R2(X)=2 and T2(X)>4/3 is 20. The new complete X20 exclusion proves that no actual H2 with R2(X)=2 can have 3 in D2. Odd a has 3 in the binary source. If 4 divides a, the binary source is 5-free and its root product is 2 mod3; a root 2 mod3 supplies 3. Thus those a are both impossible, giving a=2s with s odd.

One can alternatively exclude 3 in D2 in the a=2s case directly: the prior no-carry theorem gives positive half budgets W+,W- summing to X and forming a no-carry split. R2=2 forces both indecomposable. Their normalized factors U=T2(W)<=5/4. Write a=4m+2; half normalization R_±=1±2^-m+2^(-2m-1). Original H2 already has a>=46 (from old X>=20,Y<=a), so m>=11. Already m>=4 suffices: F_half=U/R_±<=640/481<4/3. Neither half can contain3. This argument uses prior no-carry theorem only in this alternative proof; the all-X consequence follows directly from the enumeration and record bound above.

To justify that 3 must actually occur in P, rather than merely be absent from D2, we re-establish a simple version of the old forcing result. If 3 is absent from P, every ordinary p is 1 mod3 and h+t is odd. Select one child at each internal vertex to partition the complete forests into upward paths. Each upward step q>=2p-1 gives (q+1)/q <= [p/(p-1)] [(q-1)/q], so a whole path from leaf p has product at most (p+1)/(p-1). Leaves are distinct smooth labels p=2^h*5^t-1. The rectangle 1<=h<=6,0<=t<=3 with h+t odd has exactly the ordinary prime leaf candidates 7,19,31,79,199,499,1999 (trial division in parity_audit.py). For all possible omitted labels, the sum of 2/(p+1) is at most (5/2)*2^-6+(1/2)*5^-3=5/128+1/250, even ignoring primality and parity. The elementary inequality product(1-z_i)>=1-sum z_i bounds their path product by the reciprocal of one minus this sum. Therefore F(P)<=prod_(p in rectangle)((p+1)/(p-1))/(1-5/128-1/250)<400/221. This contradicts F(P)=2/[(1+2^-a)(1+5^-e)]>=400/221 for a>=4,e>=2 (true in H2). Thus 3 belongs to P, and hence belongs to D5 on our branch. This is a fresh elementary check of the previously reported 3-forcing result, not a new claim of its historical discovery.

Since D2 excludes3 and is complete, all ordinary p in D2 are 1 mod3. The binary source is 2 mod3 for even a, hence its v5 is odd. The prior source cap v5(2^a+1)<=2 implies v5=1. By LTE, v5(4^s+1)=1+v5(s), so 5 does not divide s. Combining prior facts, the R2=2 branch (all e parities) has a=2s, 3 in D5, 103 not in D2, and gcd(s,165)=1. For odd e the prior forcing puts103 in D5. This is a genuine all-X restriction; it does not imply bounded a. R2=1 is already excluded in H2: if a=2s, earlier no-carry theorem supplies two positive parts; otherwise 3 in D2 implies T2(X)>4/3>5/4, allowing a split. Thus R2<=2 forces the described R2=2 branch.

## 5. Reproduction and limitation

Python 3 standard library, all arithmetic integer or exact rational. `bash RUN.sh` runs from fresh directories and compares the four JSONs and parity JSON. The full fresh four-run replay script is supplied but not separately executed as one command; the original four individual executions completed and mode0 both implementations were rerun, as described. For slow machines the primary and independent mode1 programs can be resumed via the JSON checkpoint; OPEN_RESOURCE does not close a branch. The exact computation is only for X20,b4; other X are covered only by the mathematical deductions stated. No Lean/lake executable was found in this runtime, no new Lean formalization or kernel acceptance. Original H2, R2 children, the absolute upper bound on a and X, and the binary multi-path divergence for bounded X remain open. No official submission, assignment, lease, beat/note modification.
