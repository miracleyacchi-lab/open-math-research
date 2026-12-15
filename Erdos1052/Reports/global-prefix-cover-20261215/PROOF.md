# Exact joint prefix forest packing: mandatory 1279, leaf/row lower bounds, and all-size transfer bands
2026-12-15 JST. Continuation of odd-transfer-coloring and its forced-parent/deficit certificates. Main new results in the actual assigned odd-a single-five H2: 1279 is a mandatory ordinary prime; 186733 is absent; at least 11 ordinary leaves, of which at least 6 have positive own five-charge, and at least 29 ordinary rows occur below 10^6; 19 further mandatory disjunctions from cutoff 10^7; a joint two-color cover excludes over 72.4% of transfer values by upper natural density. The finite cutoff is on PREFIX labels, never on whole forest size or X,a,e. The budget/leaf statements apply to every actual solution in this branch (X>=33 from earlier report). No absolute upper bound, no full H2 closure or Lean verification.

## 1. Prior hypotheses
Use the established odd-a branch identities and mandatory edges from odd-transfer-coloring, PARENT61 and DEFICIT:
 (2^a+1)(5^e+1) prod ordinary(p+1)=2^(a+1)5^e prod ordinary p.
 Here e=4 mod8, X>=33, binary root 3 and five root 313 (with descendants 157,79) are actual source roots; every other ordinary prime is 1 mod3 and supplies each ordinary child at most once, with unique global supply. Required components (not asserted actual roots) are 103->13->7, 73->37->19, 487->61->31, 127, 397->199, 997->499. These dependencies are inherited, not rederived.
Write Y=floor(log2(5^X)), R=5^X/2^Y, F_B,F_F the binary/five ordinary abundances. Then
 R=(1+2^-a)F_B, 2/R=(1+5^-e)F_F, a>=Y, e>=X.
In particular E=(1+2^-a)(1+5^-e)<1+4/5^X<=1+4/5^33=:Emax, and ordinary abundance F=2/E.

## 2. Universal analytic tail bound for any finite prefix
For even B>=2, take all ordinary labels <=B in the actual forest. Every descendant of such a label is included, and its maximal components are complete trees (their roots need not be actual source roots). The fixed 3 and 313 trees are separate and complete. Let r=#other maximal components. All omitted labels are >B. Partition the missing vertices into increasing paths by selecting one missing child whenever a missing vertex has a missing child. Each path begins at a missing row without missing children. If that row has a prefix child, it consumes a different active prefix root (unique supply), and there are at most r such paths. Otherwise the start is a true leaf 2^h5^w-1>B, h>=1,w>=0, distinct for each path. No restriction on branch counts.

Every ascending step p_next>=2p-1, so the product along a path from p satisfies the Graham geometric bound <=(p+1)/(p-1). The first sort of path contributes <=1+2/B=:V_B; every true new leaf path contributes <=1+2/(2^h5^w-2). Put t=floor(log_5(B+1)). By summing over h for each w<=t and then all w>t as geometric series (as in abundance-cap), the sum of these latter increments is at most
 S_B=2/(B-1) [2(t+1)+5/4].
At the cutoffs here S_B<1/2. Multiplying nonnegative increments with sum<=S_B gives product <=1/(1-S_B). Consequently for ANY actual continuation,
 F <= F_prefix V_B^r/(1-S_B).                              (1)
The same bound applies to either source separately with that source's own r, and still using all the large true leaves as an overcount. Since E<=Emax, it is necessary that
 Emax F_prefix V_B^r/(1-S_B)>=2, F_prefix<=2.              (2)
For a finite-leaf or infinite-leaf diagonal limit of unbounded X, the same tail estimate works by uniform convergence, with E=1. The certificates therefore also constrain such limit forests.

## 3. Complete finite table and exact packing
Build all possible ordinary label closures p<=B, p odd prime outside 5, p=3 or 1 mod3, by factoring p+1 in increasing order. Reject repeated ordinary child factors, an absent child closure, or intersecting child closures. The accepted closure is {p} plus those of its child primes. Distinct complete intrinsic trees overlap iff they share at least one intrinsic leaf: any shared vertex has a shared descendant leaf, and conversely. Thus disjoint leaf masks exactly enforce pairwise disjointness.

Remove any closure intersecting the fixed-root trees 3,313. For every designated mandatory parent s of q (from the prior required components), reject an otherwise eligible maximal component containing q but not s, because q,s<=B and unique supply places them in the same maximal prefix component. There is NO assumption that a maximal prefix component root is an actual root. This filtering is valid even when that component has arbitrarily large ancestors. Require all leaves of the mandatory components to be consumed; the parent filter then forces their roots.

For a remaining candidate tree T with leaf mask m(T), factor
 f(T)=prod_(p in T)(1+1/p),  v(T)=V_B f(T).
For a set of unassigned leaves M and nonnegative integer budget k, define an exact rational recursion Best(M,k). Choose one leaf x in M. If x is not mandatory, allow its omission, giving Best(M\\{x},k). For every tree T using x, m(T) subset M, and cost c(T)<=k, allow v(T)*Best(M\\m(T),k-c(T)). Take the maximum, with Best(empty,k)=1 for k>=0, and infeasible states zero. Costs under consideration are zero, number of leaves, number of charged leaves, or number of ordinary vertices, always additive across disjoint trees. Adjust budget by fixed components. A forced vertex q can be enforced by requiring its leaves to occur, and rejecting any candidate touching them but not containing q. A forbidden vertex is implemented by simply rejecting closures containing it. This recursion includes every possible actual prefix and precisely optimizes the relaxed expression. The exact cap is its value times the fixed abundance times Emax/(1-S_B). If cap<2, the stated condition is impossible for ANY a,e,X>=33, by (2). Notice that the large-label tail is already included, so no omitted large root, leaf, branch or exponent can repair these exclusions.

Two independent closure generators (SPF sieve versus separate prime sieve with trial division) and opposite leaf traversal give the same exact ceilings in certify.py. At B=10^6 there are 1615 raw 3-clean closures and 169 free closures, 23 candidate free leaves. At B=10^7: 5832 raw,399 free,29 candidate free leaves.

## 4. New mandatory structure and no-small-leaf theorem
At B=10^6, the computed caps, displayed rounded UP to nine decimals (all decisions rational), are:
 condition                                  upper cap
 1279 absent                                1.999958335
 186733 present                             1.999476374
 at most 10 ordinary leaves <=10^6          1.999774000
 at most 5 charged leaves <=10^6            1.998453268
 at most 28 ordinary rows <=10^6            1.999653656
This proves each opposite assertion, including the entire exclusion of forests with <=10 leaves, for all X in the actual branch, independent of chain lengths or sizes. 1279 is a prime true leaf (1279+1=1280=2^8*5). It cannot be a true source root: 1279=7 mod8, whereas binary roots for odd a are 1 or 3 mod8 (order argument in odd-terminal-budget), and five roots are 1 mod8 since e=4 mod8. Its actual parent is therefore ordinary, not necessarily <=B. The otherwise possible label 186733 (its closure contains 1279) is forbidden by the cap. No upper bound on the actual parent has been established.

At B=10^7 certify.py further proves the following 19 pairs cannot BOTH be absent:
 (823,1249),(823,1459),(823,1993),(823,1999),
 (823,2539),(823,2557),(823,2917),(823,4999),
 (823,5077),(823,5113),(823,5119),(823,8191),
 (1249,1459),(1249,1993),(1249,1999),(1249,2539),
 (1249,2557),(1459,1999),(1459,2557).
All inequalities are strict, including the closest one (1459,2557) cap <1.999971079. These are simultaneous disjunctive constraints, not claims that every number in all pairs is mandatory. In particular if 823 is absent, the other 12 labels paired with it all occur. Including the known trees and new leaf 1279 then forces at least 14 distinct leaves, at least 9 charged leaves and at least 22 units of total five-charge in their forced closures, independent of all other labels. This yields an alternative: 823 is present OR this larger resource burden is compulsory. These numerical results do not cap the number of leaves from above.

## 5. Exact integer-grid two-color cover, all X
Improve the earlier independent color/path bands by allowing the same complete-tree packing in both source colors, so two colors cannot share a leaf and a connected prefix tree is assigned one color. Add the newly proved 1279 to the mandatory leaves. The root 3 fixed binary abundance is A3=4/3; the fixed five tree abundance A5=320/313.

Use grid size N=10^6. For every positive rational f with 1<=f<=2 compute rigorous lower and upper bounds for ln f by
 t=(f-1)/(f+1), L=2 sum_(j=0..23) t^(2j+1)/(2j+1),
 L<=ln f<=L+2 t^49/[49(1-t^2)].
The lower and upper integer roundings are l(f)=floor(N L), u(f)=ceil(N upper). Thus l<=N ln f<=u and u-l<=1 for the factors used, except a possible extra rounding unit if the exact logarithm is extremely close to an integer grid boundary. To avoid relying on that last numerical assertion, the code verifies u-l<=1 for ALL actual candidate abundance factors and both fixed components in the grid cover (see explicit assertion). For f=1 the roundings coincide. For all tail factors use the actual upward rounding. No floating-point logarithm is used for any decision.

For each mask M maintain arrays indexed by k=sum l(f(T)) over free binary-colored components. Store the maximum total potential
 sum_T [u(f(T))+u(V_B)]
 and the minimum total prefix lower log sum_T l(f(T)), over all disjoint colored covers of M with that k. Recursion as in Section 3: skip if optional, choose a tree using first leaf, and either color it five (no shift of k) or binary (shift k by l(f)). In either color add the same full contribution to total potential and prefix lower. The integer arrays can use max/min independently: they need not come from the same assignment, which only enlarges the retained sets. Sentinels designate unreachable states. With c3l=l(A3),c3u=u(A3),c5l=l(A5),c5u=u(A5), ell= l(2), u2=u(2), largeu=u(1/(1-S_B)), eu=u(Emax), retain k only if
 maxPotential[k]>=ell-c3u-c5u-largeu-eu,
 minActual[k]<=u2-c3l-c5l.
These are necessary by (2) and conservative rounding.

Every retained k for an actual solution gives a necessary interval
 (c3l+k)/N <= ln R <= (c3l+k+J)/N,
 J=(L_B+1)+L_B*u(V_B)+largeu+eu,
where L_B is number of candidate free leaves. Indeed the binary prefix has at most L_B free trees, so its lower log rounding error plus that of A3 is at most L_B+1; omitted binary abundance satisfies (1) and its source correction is <=Emax. The total interval is intersected with [0,u2/N]. Use grid union of these intervals. Thus this covers all actual transfer values X>=33, even if the forest has arbitrarily many vertices or large labels beyond cutoff. No finite upper exponent was assumed. This is a relaxation, not a characterization.

## 6. Numerical certificate for all-size transfer restriction
At B=10^7, N=10^6, 190426 binary-grid indices survive and J=65. Both independent table constructions/opposite DP orders give the same 10 merged bands for N ln R:
 [287682,294958], [295210,311000], [337742,345198],
 [345270,361240], [379249,403595], [429309,453795],
 [504983,529469], [555116,579529], [597578,621036],
 [647711,671096].
Their total width is 191066 integer grid units. Since ln R=(ln 2){X log_2 5}, and log_2 5 irrational by unique factorization, irrational rotation is equidistributed. For a finite union of intervals the upper natural density of X meeting the necessary condition is <=their total length/(ln 2). Using l(2)=693147, obtain
  density <=191066/693147 < 0.276.
This improves the earlier bound <0.3 from independent color caps; over 72.4% excluded asymptotically. This does NOT mean that the rest are actual solutions, that every remaining value has a forest, or that the allowed integers are finite. Exact interval tests using ln(5/4) and ln2 (rotation.py) leave 2749 of X=33,...,10000 and exclude 7219. X=33 still survives the relaxation, so no new initial lower bound X>=34 or absolute upper bound follows. Additional exploratory fixed-X budget relaxations using dual penalties did not exclude X=33 either.

## 7. Reproduction and scope
Run from this directory with Python 3 and NumPy:
 python3 certify.py 1000000 > cert1m.log
 python3 certify.py 1000000 --independent --reverse > cert1m.replay.log
 python3 certify.py 10000000 --independent > cert10m.log
 python3 certify.py 10000000 --reverse > cert10m.replay.log
 python3 cover.py 10000000 1000000 --independent > cover10m_final.log
 python3 cover.py 10000000 1000000 --reverse > cover10m_final.replay.log
 python3 rotation.py 10000 > rotation.log
The exact cap logs agree byte-for-byte. Grid logs differ only by the number of memoized masks due to ordering; bands, density, thresholds and survivor counts match. The finite cap proof is coupled to the unlimited analytic tail, not simply a search over bounded-a/e/X. The new restrictions force additional small leaves and greatly constrain prefix structures, but general forests can still have those leaves and arbitrarily many more. No absolute cap on X or odd a, no Lean verification, no comprehensive priority audit or official closure.

Sources:
- Assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Prior mandatory edges, odd a/e case, and X>=33: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Root order conditions https://github.com/miracleyacchi-lab/open-math-research/blob/4775189721b03f53fb0cceea5acda087fafe5fa6/Erdos1052/Reports/odd-terminal-budget-20261215/PROOF.md
- Graham path cap method: https://www.fq.math.ca/Scanned/27-5/graham.pdf
- Former polynomial root-spread bound (separate direction) https://github.com/miracleyacchi-lab/open-math-research/tree/3ea034d97619a76091b2718326db3540cc7fe5bc/Erdos1052/Reports/polynomial-root-descent-20261215
