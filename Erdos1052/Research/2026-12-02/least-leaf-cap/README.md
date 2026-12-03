# Erdős 1052 — least-descendant-leaf path upper envelope

2026-12-02 JST. M = mathematical argument, C = exact integer/rational verification, O = open. No new Lean acceptance. Original H2 (absolute bound on a=v2(n)) remains open. This extends the preceding leaf-path estimate to a smaller envelope by choosing a particular disjoint path partition. It proves conditional upper bounds, not an absolute upper bound over H2. The current index was retrieved at blob 9f2b67a992aa5ffe9f874c499fa78db58c0702fc; latest ledger retrieval returned HTTP 429. The last successfully retrieved ledger in the preceding context had blob 712acf203d3d0911fb9752bed7880e770dab355e, not assumed current. Direct `git ls-remote` failed DNS resolution; the public raw URL was inaccessible to web retrieval. Previous source proof and artifacts were read locally: leaf_path_bound_20261202/README.md, public commit 415f59307cc1fdff4b94a752a5bb85cc0a4c4b44, local Git blob 9d4f39f41c55a1adc7a3075a39e23a394b4b8432. Target H2 and parent modular filters are those in the preceding pinned source bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. No changes to official assignment, submission, beat or note. No claim of new disjoint solution-class counts or literature priority.

## 1. Mathematical argument: path partition with the least leaf

Use the exact positive unitary perfect balance (E):

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_(p in P)p.

Ordinary primes exclude 2,5. Unique supply implies a child-closed forest with each ordinary child appearing once, p+1=2^h 5^t prod children, h>=1,t>=0, and labels strictly increasing upwards. In a 3-free forest all p=1 mod3 and h+t is odd. Pure leaves are leaves t=0, mixed leaves t>0. No restriction on charges or depth of internal vertices.

Assign each vertex to its least descendant leaf ell. Equivalently, at each internal vertex choose the child whose least descendant leaf is smallest. These selected edges form disjoint upward paths from the leaves: at most one selected child per parent and at most one parent per vertex. Every vertex belongs to exactly one path. On the path of ell, if a parent q of p has another child s, that child's descendant leaves are disjoint from ell and greater than ell. In particular s>=ell+2, since s is an odd prime and is at least its own smallest descendant leaf. Therefore

    q >= 2*(ell+2)*p - 1                        (1)

for branching steps on this path. This is stronger than the uniform multiplier 14 used previously. For unary steps the multiplier is 2^h 5^t with h+t odd. If t=0, h is odd; if t>0, the multiplier is at least 20. For any upward path, r(p)=(p+1)/p and k(p)=(p+1)/(p-1), and q>=2p-1 implies r(q)<=p/(p-1)*(q-1)/q. Thus the product of the whole remaining path starting at a known first parent q is at most k(q). This bounds all higher vertices, including arbitrarily large labels. If p=3 mod5, a pure unary continuation has h=3 mod4, retains residue 3 mod5, and q>=8p-1; all other continuations have multiplier>=14. The earlier backwards induction gives tail strictly above p at most A(p)=1+1/[7(p-1)]. Indeed A(p)-r(8p-1)A(8p-1)=3(9p-2)/[7(p-1)(4p-1)(8p-1)]>0 and k(14p-1)<A(p). This uses neither a bound on internal t nor any bound on branching or path length.

## 2. Explicit per-leaf upper envelopes

For each listed leaf ell, follow the indicated initial unary steps when they occur; otherwise use the rigorous lower bound on the next parent from (1), the allowed smooth unary multiplier and the displayed composite witnesses (audit.py). Stopping earlier only decreases the upper bound. Every case is covered, including a branching parent that coincides with a proposed unary label (the given label actually has exactly that one ordinary child).

| ell | successive allowed special steps | lower bounds on first deviating parent (including after last special step) | whole-path upper C(ell) |
|---|---|---|---|
|7|13,103|125,233, A(103) tail|45760/36771|
|31|61,487|619,1219,9739|5120/4869|
|127|none|2539|1280/1269|
|19|37,73|151,739,1459|800/729|
|79|157,313|631,1255,A(313) tail|87400/85449|
|199|397|1591,7939|4000/3969|
|499|997,1993|3991,7975,A(1993) tail|3486250/3473799|

The whole-path upper is the maximum of the products of the preceding r factors times k(L), or the final r factors times A. As an example for 127, the first pure unary candidates 253=11*23 and 1015=5*203 are composite, so any remaining pure unary candidate is >=4063, any mixed unary candidate >=2539, and any branching parent >=2*129*127-1>2539. Hence its whole path is at most (128/127)*(2540/2538)=1280/1269. The 31 path has, if 61 and 487 occur, no unary parent 973=7*139 or 3895=5*779; the mixed unary minimum 9739 now dominates the branching minimum (2*33*487-1). These are exact all-parent bounds, not cutoff assumptions.

Other pure leaves have odd h>=13, since 2^9-1=511 and 2^11-1=2047 are composite. Distinct pure leaves have distinct h. Their total contribution is at most 1/(1-sum_(h odd>=13)2^(1-h))=3072/3071 by the finite product inequality prod(1-x)>=1-sum x. Consequently

    U = C(7) C(31) C(127) (3072/3071)
      = 307090161664000/232576268954967.

This is a bound on the contribution of all paths whose starting leaf is pure in a 3-free forest, irrespective of their internal charges, other mixed paths or high vertices. It improves the prior leaf-path U=558345748480/419737545297. The choice of least leaf is important: the stronger branching lower bound is not valid for an arbitrary selected-child partition.

## 3. Whole-forest upper bound and conditional caps on a

Let B=100000 and M_B be the set of mixed leaf labels <=B present in the forest under consideration. The 16 possible mixed leaf primes <=B are listed in verification.json, computed by exact trial division over the finite smooth grid. For other leaves not in the table above use k(ell), a decreasing function of ell. The entire product of paths beginning at mixed leaves >B is <=1/(1-S_B), where

    S_B = sum_(h,t>=1,h+t odd,2^h5^t>B+1) 2/(2^h5^t)
        = 112247/1152000000.

This geometric sum includes composite candidates, hence is a safe upper for every possible high-prime tail. The two summation orders and a finite rectangle plus disjoint geometric tails all agree exactly. In the 3-free forest, for arbitrary M_B, not assuming a bound on its size, the upper bound is

    F <= U prod_(ell in M_B) C(ell)/(1-S_B),          (2)

where C(ell)=k(ell) if no sharper table entry is supplied.

For odd e, 3 is supplied by 5^e+1 and has no ordinary parent. Remove it and multiply the bound by 4/3. The four largest mixed-leaf path bounds belong to 19,79,199,499, respectively. If at most four mixed leaves <=B occur, regardless of how many occur above B,

    F(P) <= (4/3)*U*C(19)*C(79)*C(199)*C(499)/(1-S_B)
          = 11792678263097550438400000000000000000000/5899717962908469541091022301246597676559
          < R(11,41),
    R(a,e) = 2/[(1+2^-a)(1+5^-e)].

Monotonicity and exact balance imply a<=10. With the existing odd-e a=2 mod4 theorem only a=2,6,10 can remain. For a=2 or6, the binary forest is empty or 13->7, X=1 and Y=floor(log2(5))=2; the five forest uses all its h budget on the isolated 3, so 5^e+1=6, e=1. For a=10, 41 divides 2^10+1 and its successor supplies 3 again, contradicting 3 supplied by the odd five source. Hence no H2 solution in this class. The older leaf-path proof covered only one low mixed leaf; this covers four (possibly overlaps other earlier exclusions).

For 4|a and e=4 mod8, the existing parent restrictions imply k=v2(a)>=20. The binary source is 5-free and 2 mod3; there is exactly one ordinary prime beta=2 mod3 supplying 3, and it is a true binary root. The order of 2 modulo beta has two-part 2^(k+1), so beta>=2^21+1. Remove beta, the now-parentless 3, and the forced complete fixed five component 313->157->79. The remaining forest is 3-free, removal does not create new leaves, and the removed factor is <=(4/3)*(320/313)*(2097154/2097153). If at most three mixed leaves <=B other than the fixed leaf79 occur, the largest possible three are 19,199,499. Thus

    F(P) <= (4/3)*(320/313)*(2097154/2097153)*U*C(19)*C(199)*C(499)/(1-S_B)
          = 69242979905168403563806720000000000000000000/34657174299908643203102691014359120608371811
          < R(10,41).

This implies a<=9, contradicting a>=2^20. Again this is an all-size structural class, with arbitrary mixed leaves >B and no conditions on internal charges. If all leaves are pure in the general case, the prior bound 9440/6321 for the entire ancestor path from 3, combined with U, implies F(P)<R(7,41), hence a<=6 (old cap 7). This uses the previous 3-path argument; it is not a new proof of the previously excluded all-pure class.

## 4. Scope and independent verification (C/O)

Primary audit: 15 first-parent cases, 24 potentially smaller unary transitions, 15 explicit compositeness witnesses, 24 low smooth-grid cases; all 65536 odd-e and 32768 high-dyadic low-mixed-leaf subsets checked by a recursion. Independent verify.py scans ordinary integer labels for the low mixed list, scans even multipliers rather than the smooth grid for the 15 parent bounds, uses a disjoint rectangle decomposition for the infinite tail, and explicitly enumerates combinations for every cardinality. All maxima agree. The full relaxed classes have respectively 4536 and 4062 subsets with envelope >=R(14,41); these are not actual solutions or independent new exclusion counts and may overlap prior forcing results. The entire bounds remain above 2 when no low-leaf restrictions are imposed; no claim that they establish a cap on a without the added hypothesis. `bash RUN.sh` reexecutes both scripts and checks byte equality, ALL_LEAST_LEAF_CAP_CERTIFICATES_REPRODUCED. No Lean/lake in environment, no axiom audit, new K=0.

Original H2 remains open: neither the mixed-leaf allocation nor actual source constraints have been controlled enough to close all branches. In particular the preceding 657 relaxed prefixes cannot be treated as genuine solution counts. The next substantive step would be to use the exact source identities to exclude the remaining low-leaf patterns or contradict all divergent a sequences, not just improve a conditional envelope. The newly developed path method alone does not force absolute finiteness.

Sources: exact parent H2 and preceding shared ledger; S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part, Fibonacci Quarterly 27 (1989), 317–322, https://www.fq.math.ca/Scanned/27-5/graham.pdf (chain estimate; squarefree odd part classification does not apply to H2). Local artifact and append-only Git sync bundle retained for recovery. No extrapolation from finite numerical tests.
