# Three universal pure-forest derivative gaps and a low-charge witness for invisible roots
2026-12-07 JST. Paper proof with reproducible exact finite certificate; H2 and Erdős #1052 remain open. Starting main 34cb28c2c7df8f5ec1212952f7b5f261f2d2b831, ledger blob 99645bafcf872c72d4031eb0aaa1534151d0bd3b. Literal H2 unchanged, including both parities of e and every saved exclusion (TARGET_H2.txt). No bound on source exponents, tree size, depth, charge or root number.

## 1. Definitions and elementary bounds

A genuine complete ordinary forest has finite distinct prime labels p outside {2,5}, full rows p+1=2^h_p 5^w_p prod_(child q) q, h_p>=1,w_p>=0; every ordinary child has at most one parent, and the row is squarefree in the ordinary part. Edges decrease labels. Pure means every w_p=0. Let H_p,W_p be subtree sums, F(S)=prod_(v in S)(1+1/v). Cancellation on a subtree T_p gives p F(T_p)=2^H_p 5^W_p.

Put P_p(Z,U)=Z^h_p U^w_p prod_child P_q-1. Then P_p(2,5)=p. For the tree T_p its binary derivative excess Z_p=2 P_{p,Z}(2,5)/p-H_p (Z denotes this numerical excess as well as the polynomial variable; context distinguishes them). With C_p=sum_child Z_q, differentiation gives
  Z_p=C_p+(H_p+C_p)/p.
Write delta_p=(H_p+C_p)/p>0. For a forest S, Z(S)=sum_root Z_p=sum_(v in S) delta_v. In particular for the downward-closed cut S_{<=R}, the difference is exactly sum_(v>R)delta_v, since low subtree rows and their delta are intrinsic. A root is called invisible if Z_p is an integer. Otherwise p is a visible root: p Z_p is an integer, and the reduced denominator of Z_p is p; distinct root denominators cannot cancel in their sum. This is the inherited derivative setup, not a new definition of a unitary perfect number.

The ancestor-path formula follows by differentiating rows:
  Z(S)=sum_v h_v(B_v-1), B_v=prod_(t on v-to-root path)(1+1/t).
On an ascending path p_i>=2^i(v-1)+1; the product for these minimal labels telescopes to (v+1)/(v-1+2^(-k)). Thus B_v-1<2/(v-1). Select exactly one child at each nonleaf. Selected edges partition the forest into disjoint paths from distinct genuine leaves ell, with any consecutive p_i satisfying
  p_i-1 >= 2^h_i (p_(i-1)-1).
Since h<=2^h-1, h_i/(p_i-1)<=1/(p_(i-1)-1)-1/(p_i-1). Summing from each leaf gives
  Z(S)<2 sum_leaves (h_ell+1)/(ell-1)
for nonempty S (and Z(empty)=0). The same partition and path telescope give F(S)<=prod_leaves (ell+1)/(ell-1).

If S is pure and 3-free, all labels are1 mod3 (otherwise their full row supplies3), and h is odd, so pure leaf labels are ell=2^h-1 with odd prime h>=3. Distinct leaves have distinct h. Using ALL odd h>=3, sum 2/(ell+1)<=sum 2^(1-h)=1/3, hence F(S)<=3/2. Also
  Z(S) < 2*(4/6) + (32/15)*sum_(odd h>=5)(h+1)2^-h
       = 4/3+16/27=52/27<2.
The sum equals 5/18. For an arbitrary pure forest, if 3 occurs it is a leaf with one selected path of abundance at most2; all other pure leaves have the same odd-exponent cap. Thus F(S)<=3 without assuming exact E.

For arbitrary genuine forests, all leaves ell=2^h5^w-1. Summing the path logarithm using log(1+x)<=x gives
  log F(S)<=sum_leaves 2/(ell-1)
    <= 1+ (8/3)*sum_(h>=3)2^-h +(5/2)*sum_(h,w>=1)2^-h5^-w
    =55/24 < 4 log2.
Here the first term handles h=2,w=0, h=1,w=0 is label1 excluded, the charged denominator is >=(4/5)2^h5^w, and log2>2/3 follows from the positive atanh series. Consequently F(S)<16. Also the binary derivative leaf-grid bound (source-jacobian-20261207/SOURCE_LIFT.md) can be rederived:
  2 sum_(h>=2)(h+1)/(2^h-2) <=2*(19/6),
  2 sum_(h,w>=1)(h+1)/(2^h5^w-2)<=2*(15/16).
Hence Z(S)<197/24<9. All these estimates are valid for every finite genuine complete forest, not just exact E. Empty forests satisfy the nonstrict bounds directly.

## 2. All-size tail bounds

A selected path has at most one odd label in (2^j,2^(j+1)], because any such label is >=2^j+1 and its next parent is >=2^(j+1)+1. If it meets the shell then its leaf ell<=2^(j+1), so h+2w<=j+1 by ell+1=2^h5^w<=2^(j+1). In a 3-free pure forest there are at most floor(j/2) such leaf pairs (odd h>=3, w=0). Since F(T_p)<=3/2, p in this shell has H_p<=j+1. Its child forest has C_p<2, hence delta_p<(j+3)/2^j. Summing all shells gives
  0<= Z(S)-Z(S_{<=2^m}) <= T_m=(m^2+5m+6)/2^m.
In particular T_30=33/33554432. This is an infinite tail, not a restriction on actual labels.

For arbitrary mixed genuine forests, the number of leaf pairs in a shell is <=(j+2)^2 (deliberately coarse). By F(T_p)<16, H_p<=j+4. C_p<9. Thus delta_p<(j+13)/2^j. Summing the cubic geometric series gives
  0<=Z(S)-Z(S_{<=2^m})<= V_m=(2m^3+40m^2+198m+344)/2^m.
For m=40, V_40=25033/137438953472. With eta=2^-20,
  V_40+(40+13)/2^40=200317/1099511627776 < eta.
Also 52/27+V_40<2 and 2/3+52/27+V_40+(40+13)/2^40<3.
These constants use no exact-E abundance cap.

## 3. Finite certificate of three forbidden intervals for every 3-free pure forest

Set R=2^30, eta=2^-20, T=T_30. For t in {1/3,1,4/3}, verify that no pure 3-free low forest with all labels<=R has Z in [t-eta-T,t+eta]. The executable verify.py is provided with the current-turn artifacts (hash below); the exact output is recorded in verification.json. Here is the complete enumeration logic and correctness argument.

Generate genuine local root trees in increasing root label. A pure row has p+1=2^h prod child. For a fixed set of distinct pairwise-disjoint genuine child subtrees, every allowable parent <=R is determined by h>=1. For 3-free trees all labels are1 mod3, so h odd; for arbitrary pure trees, if child product is0 mod3 either parity allowed, otherwise the unique parity making 2^h product=2 mod3 is required, except the isolated leaf3. Test every such h up to derived label R, excluding 5 and nonprimes by COMPLETE trial division using a sieve of divisors through sqrt(R)=32768. Initial empty child set gives pure leaves. Whenever a candidate root is settled in a min-heap, generate each child set in which it is largest, adding any disjoint subset of earlier labels with product <=(R+1)/2. All generated parent labels strictly exceed their children. Induction on the parent label proves completeness. Unique factorization and child disjointness prevent duplicates and ensure all retained trees genuine. No assumption about the possible number of leaves in the full forest.

The 3-free pure prefix has 617 possible genuine root trees, 4134 tested candidate row values, and possible leaves 7,31,127,8191,131071,524287. Every low forest is a disjoint union of these trees. Assign each tree to its least leaf. A disjoint union can select at most one tree from each group of sizes 507,90,4,7,6,3; reject overlapping label masks. All possibilities are covered, including cuts of larger forests. Compute each exact Z by Fraction recursion. Store integer floors and ceilings of 10^18 Z (not floats). Sum floors and ceilings to enclose each union. Prune if the lower sum exceeds floor(10^18(t+eta)), or if the upper sum plus the sum of remaining group maxima is below ceil(10^18(t-eta-T)). Any terminal overlapping candidate would be compared using exact rational Z. For the three targets, 629,6905,674 visited nodes respectively; all branches rejected, zero terminal overlapping intervals. A separate unpruned traversal uses compatible-root bitsets and increasing root indices, not leaf grouping or target pruning. It enumerates EVERY disjoint root union, including empty: 1,515,783, none of the exact enclosing intervals overlaps any of the three target intervals. Both traversals agree; integer rounding is outward and safe.

A separate SPF factorization loop through 2^18 verifies the entire generated low-root set and H,Z,children of every root in its range: 73 no-3 pure trees, 346 all-pure trees. This is an independent generation check in the stated smaller range, not a second full large enumeration. The no-3 part of the larger pure generation also exactly matches the no-3 generation through R.

Therefore if any finite pure 3-free S had |Z(S)-t|<=eta, its cut <=R would be one of the enumerated low forests in the forbidden interval by section2. Contradiction. We have proved the all-size theorem
  |Z(S)-t|>2^-20 for t=1/3,1,4/3.
This is a finite certificate of explicit constants paired with an analytic infinite-tail proof, not finite testing of H2 exponents.

## 4. Pure roots cannot be invisible if 3-free or directly supply 3

A nonempty pure 3-free tree has 0<Z_p<2 and cannot equal1 by the gap theorem. Thus every such root is visible.

For a pure root p with direct child3, the other child subtrees form a pure 3-free forest A. Then
  Z_p=2/3+Z(A)+(H_p+2/3+Z(A))/p
because Z_3=2/3. If p>2^30, using F(T_p)<=3 gives H_p<=j+2 in shell j>=30. The positive correction is <(j+5)/2^j<=35/2^30<eta. Hence 0<Z_p<3, and if Z_p is integral (1 or2), Z(A) lies within eta of 1/3 or4/3, impossible.
For p<=2^30 the all-pure generation described in section3 produces 6225 genuine root trees (41496 candidate row tests), with 761 directly supplying3. Exact Fraction recursion shows none of these761 has integral Z_p. This is complete for the bounded prefix; the preceding analytic argument covers all p above it. Therefore ALL pure roots directly supplying3 are visible. The root3 itself is always visible. This leaves only pure trees in which 3 lies at depth>=2 as possible invisible pure trees. We do not assert that such trees exist.

## 5. A bounded actual charged-vertex witness for invisibility

Let K0=2^40. For any genuine complete tree T_p either 3-free or directly supplying3, if Z_p is integral then SOME v in T_p satisfies w_v>0 and v<=K0.

Proof by contradiction: if no such v exists, its cut at K0 is pure. For a 3-free tree, the mixed tail V_40 gives 0<Z_p<2, so integral means1. Its low pure prefix lies within V_40<eta of1, contrary to section3. For a direct-3 root with p<=K0, the whole tree is pure, contradicting section4. If p>K0, the other child forest A avoids3. Its low cut is pure, and
  Z_p=2/3+Z(A_{<=K0})+[Z(A)-Z(A_{<=K0})]+(H_p+C_p)/p.
The bracket plus last correction is nonnegative and at most V_40+53/2^40<eta; the total is <3 by section2. If integral 1 or2, the pure low cut of A is within eta of 1/3 or4/3. Contradiction. No assumption on total charge or actual exponent, and no F<2 assumption. This strengthens a requirement of positive charge to a bounded charged label. It does NOT bound the root itself.

## 6. Connection to the actual composite binary source and the numerator

Exact E: (2^a+1)(5^e+1)prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p. Let D2 be the binary forest, write its five-variable excess U=N/D reduced and its binary excess Z=L/Q2 reduced. (The integer D here is the charged root product, not the forest D2.) The prior derivative-denominator theorem and path-numerator identity apply:
  D=prod_(roots r with W_r>0) r,
  N=sum_(such r) k_r D/r,
  k_r=sum_(v:w_v>0) w_v(A_v+B_v), r=A_v v-B_v, A_v>=1,B_v>=0.
If any charged vertex v<=K0 occurs in D2, then for its root r,
  N >= (D/r) w_v A_v >= D/v >= D/K0.
Thus D<=K0 N. The exact factorization properties of E are essential.

If a is odd, 3 is singleton binary source root, all other root trees are3-free. If 4 divides a, 5 does not divide2^a+1 and 2^a+1=2 mod3. At least one binary true root is2 mod3, directly supplies3; at most one by unique supply. All other binary root trees avoid3. Hence in either branch every invisible binary true root has a bounded charged witness. For these a there is no direct factor5 in the binary source. We have the unconditional alternative
  Q2=2^a+1 OR D<=2^40 N.
If every root is visible the equality follows from coprime prime denominators, since the source is squarefree. If at least one is invisible, section5 and the path numerator give the second alternative. No a,N,Q2 bound is assumed.

On the literal H2, combining with the prior charged-order-quadratic theorem (charged-order-quadratic-20261205/PROOF.md, paper-level input) gives, for odd a or 4|a,
  a*2^v2(a)>max(100,2^78 N^2) => Q2=2^a+1.
The conclusion is also a lower bound on the derivative denominator, not an upper bound for a.

For the two residual exponent shapes from signed-numerator-cores-20261207 (odd prime a or a=2^t, t>=2), a more direct assertion does not require the charged-order theorem. Every true binary root except3 has ord_p(2)=2a and p>=2a+1, since the only allowed half-order divisor is a except the odd-prime base3. If any such root is invisible, it has W>0, so p|D and D<=K0 N. Consequently 2a+1<=2^40 N. Thus
  2a+1>2^40 N => Q2=2^a+1
in both residual shapes, including composite Fermat sources. Along any bounded-N sequence with these a tending to infinity, all binary roots eventually visible and Q2 exactly exponential. In particular this is stronger than merely saying Q2 is unbounded. It does not exclude the sequence because Q2 is allowed to grow. No use of a hypothetical bounded-Q2 or bounded-N assumption in the universal gap and low-charge lemmas themselves.

## 7. Scope, provenance and verification

Compared actual prior reports: derivative-denominator-20261207, source-jacobian-20261207/SOURCE_LIFT.md, signed-numerator-cores-20261207, odd-plus-divisor-20261207, global-derivative-numerator-20261207, binary-derivative-visibility-20261207, anchor-divisor-rigidity-20261207, anchor-visibility-budget-20261207, anchor-axis-20261207 and recent anchor-split-budget ledger. These reports already give broad derivative bounds and anchor classification; the new explicit gaps at three rational targets and bounded charged-vertex witness are distinct. Targeted comparison, not full archive-wide reproof or worldwide priority claim. Sources: https://www.erdosproblems.com/1052 (retrieved indexed OPEN), https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean (research open), https://arxiv.org/abs/2605.20475 (abstract expressly does not prove finiteness). No new external analytic theorem.

Executed Python standard library verify.py, SHA256 03b452c2b5bdfc314ab7d545b23501a0f18f9fc28bf96edd5e36fa7fe3f06b66; verification.json SHA256 77fd9e04b7f2c6bb247241bffaabe798d9343523231339dba8b6d4e59228b40f. Final two executions byte-identical. Earlier exploratory floating comparisons and MR tests not relied on in certificate. One earlier unoptimized replay timed out; final compatible-bitset replay completed twice. No new Lean execution, no independent reviewer, no official submission, no H2 witness. The universal proof depends on the explicit finite certificate and analytic tail, not on any finite exponent scan. Full verifier and exact output are current-turn files; compact output also stored here. Main limitation: unbounded N and Q2, and the arbitrary composite source still not ruled out. No absolute bound on a,e,X,N,D,Q2 and no solution to H2 or all #1052.
