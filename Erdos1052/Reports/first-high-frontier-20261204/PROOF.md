# Erdős 1052 — absolute first-high frontier bounds and forced two-leaf witnesses

2026-12-04 JST. M: paper arguments; C: executed all-size arithmetic certificates; O: original H2 remains open. No assumed uniform cap on exponent, transfer, root count, leaves, exceptional vertices, or all high multipliers. Starting ledger blob 655e56c8d63d9ffd0119fe180710d86fca3c41cc. Exact original H2 target unchanged, ../../Research/legacy/phase9/target_H2.txt (blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623).

## 1. Definitions and established inputs

Assume positive a,e and distinct ordinary primes P outside {2,5}, with
    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p. (E)
Restrict to the original H2 with e odd >=41. Ordinary supply is unique. The directed complete forests have an edge from a parent p to each ordinary prime child q dividing p+1, with multiplicity one; p>q. Let h_p=v2(p+1), w_p=v5(p+1), M_p=2^h_p 5^w_p. Put F(A)=prod_(p in A)(p+1)/p, and P'=P minus {3}. The five source supplies 3, and no ordinary parent can supply 3 again. Hence 3 is an isolated vertex, every other ordinary p is 1 mod3, and h_p+w_p is odd. The total sum h over P equals a, since v2(5^e+1)=1. Odd e forces a even (otherwise 3 is also a binary root); 4|a would give a five-free binary source congruent to 2 mod3 although its ordinary prime factors are all 1 mod3. Thus a=2s, s odd.

Prior small-exponent argument gives a>=14: a=2 or6 yields X=1 from complete binary closure, so D5 consists of 3 alone and e=1; a=10 supplies 41 and thus 3 again. The older [global-followup theorem C](../../Research/undated/global-followup/erdos1052_global_followup_proof.md), for a>=14,e>=41 with 3 sourced, forces the 15 primes
    7,13,19,31,37,61,73,79,103,127,157,199,313,397,499.
All 15 relevant absence inequalities in the original certificate were independently rechecked by integer-scaled rational upper/lower logs in this session, not simply assumed from the ledger. Original certificate blob 20d04d24729a59bb04c03627673379fa838cdbdc. See prior_core_check.json. These are prior results, not new discoveries. Their actual factorizations force the following upward blocks:
    (31,61), (19,37,73), (7,13,103),
    (79,157,313), (199,397), (127), (499).
Including 3, their known dyadic sum is 38; hence a>=38 with no additional premise. By (E),
    F(P')=(3/2)/[(1+2^-a)(1+5^-e)] >= L=(3/2)/[(1+2^-38)(1+5^-41)].
The exact L is used in every comparison. No strict target 3/2 is incorrectly imposed on finite solutions.

Let S=S_50 consist of vertices in P' all of whose complete descendant multipliers are <=50; U=P'\S. This is a defined downward-closed subset, not an assumption that the whole forest has bounded multipliers. The first three blocks above are in S. Because h+w is odd, the allowed smooth multipliers in S are precisely {2,8,20,32,50}; its possible true leaves are exactly {7,19,31}. They all occur by the forced blocks. This is the finite subset treated in [the preceding proof](../small-multiplier-closure-20261204/PROOF.md).

## 2. New first-high cut: count bound WITHOUT bounding the high part

Call u minimal in U if none of its ordinary children is in U. Then M_u>50, since otherwise its entire descendant tree would have multipliers <=50. If u has a child, all its children are roots of S (no parent in S). Selecting one child q of each such minimal internal u gives an injection into the roots of S, by unique supply. Each root of S has a distinct leaf among 7,19,31. Therefore
    **the number of minimal internal vertices of U is at most 3**.
This bounds actual interfaces, not the number of all high vertices or their ancestors. The minimal vertices of U without children are actual high leaves, whose number is not assumed bounded.

Every vertex of U lies above at least one minimal U vertex: follow children in U until none remain. Thus cover U by the full upward ancestor paths starting at these vertices, allowing overlapping upper paths. Multiplication of their abundance bounds only overcounts. Along any upward path from q, the next label is >=2q-1, and telescoping the minimal sequence 1+2^j(q-1) gives path bound Lpath(q)=(q+1)/(q-1). For a minimal internal vertex u with chosen child q, the entire cofactor m=(u+1)/q is even, 2 mod3, and at least 80 (the smallest allowed smooth M>50); m can include other ordinary children. Its ancestor path costs at most 80q/(80q-2). By injectivity, the bound for all such paths is the product of these factors over all roots of S. No estimate of the total number of high internal vertices is needed. The previous bound summed contributions from every high internal vertex and was weaker.

## 3. Rigorous improved path envelope with forced edges

For a current label q define a finite-depth upper envelope C(q,d) of the abundance of its full upward path. At depth zero, or q>10^8, use the unconditional bound Lpath(q). If a parent p is forced by the known blocks, use C(q,d)<=((q+1)/q) C(p,d-1). Otherwise use
    C(q,d) <= ((q+1)/q) max( Lpath(m0*q-1), max C(m*q-1,d-1) ),
where the finite maximum is over even m=2 mod3 with 2<=m<=MC passing safe necessary conditions, m0 is the smallest such integer >MC. The first candidate includes the case of stopping (1) and every omitted larger cofactor, since Lpath decreases. Always take the minimum with Lpath(q). This recursion is an upper bound for paths of EVERY finite length, not a restriction on actual depth. For a clean root q, define A(q) by the same recurrence for its FIRST high internal ancestor, using m>=80, C(mq-1,D-1), and Lpath(m0*q-1), without including q itself; take the minimum with 80q/(80q-2). If q>10^6, use only this latter unconditional cap.

Safe tests: reject p divisible by a tested proper prime factor or failing a strong Miller-Rabin test, reject ordinary factors of m not 1 mod3, repeated ordinary factors, q itself among those factors, and any ordinary child r with already fixed parent different from p. For an explicitly absent-label query, also reject those labels in p or the other children. Passing a test is NOT a proof of primality; composite candidates may be retained. All omissions are justified necessary conditions. The implementation may stop scanning increasing m when Lpath(mq-1)<=the already attained bound; all larger m are then dominated. The general pass uses MC=512,D=6.

A high leaf has label p=2^h5^w-1>49 with h>=1,w>=0,h+w odd and M>50. In the rectangle h<=20,w<=10 the sound filters retain 34 candidates. Include all their upper path factors (even for leaves absent in the actual forest, unless explicitly forbidden); each factor is at least one. For all omitted exponent pairs, log path cost <=2/(2^h5^w-2)<=3/(2^h5^w), so the entire omitted tail costs at most
    eta=3*(5/(4*2^20)+1/(4*5^10))
in the logarithm. Bound exp(eta) by 1/(1-eta). Let B_H be the resulting product of 34 refined caps and this geometric tail. Exact arithmetic gives B_H<1047/1000, with rounded-up bound 1046922803998603/10^15. For every S with root set R:
    F(U)<= B_H prod_(q in R) A(q).
Each q is at least one of 61,73,103 with different seed blocks chosen for distinct q. Therefore the right side is at most B_H prod_(r in {61,73,103}) 80r/(80r-2)<10481/10000. This proves the absolute upper bound F(U)<1.0481 without bounding any count of the unrestricted high part.

## 4. Exact finite envelope of all clean portions and genuine absolute leaf caps

Independently rerun complete leaf-mask generation for S. Each state has a root label, a leaf mask, the maximum abundance, separate maxima of vertex count and both charges, and the intersection of all labels <=100000 mandatory in all derivations of this state. Branch seeds arise from every partition into smaller nonempty masks; unary closure p=Mq-1 for the five multipliers is exhausted. Tracking mandatory labels through union on joining child states and intersection on alternative derivations is sound: actual trees are included in this overenumeration. Tracking only labels <=100000 is not a cap on labels in any tree. The heap version propagates statistics in increasing order; the independent FIFO version first completes reachability, then computes statistics by the reverse q=(p+1)/M recurrence in increasing order. Both recheck closure after termination. They agree byte-for-byte, including all arithmetic bounds below. No label or depth limit is imposed on the S closure itself.

The 37537 relaxed states reproduce the preceding complete closure. Since all three low leaves are mandatory, actual forests partition the full three-bit mask. The 114432 root tuples of such partitions are an overestimate of all actual configurations (collisions can be retained). For each tuple take its product f of maximum component abundances and multiply by the upper cap of its entire high complement:
    E_R=f B_H prod_(q in R) A(q).
All actual solutions require E_R>=L. Exactly 40001 tuples survive this necessary test. Their maximum N,H,W bounds are 39,93,25 (the previous W bound was 28). Their maximum root label is 502209962590037445815963115896753551933549. These are independent maxima, not simultaneous attained configurations; the surviving tuples are NOT solutions. Across all tuples,
    F(P')<=max_R E_R<150266/100000=1.50266.
The improved envelope is still above the required abundance, so no contradiction to all odd-e H2 is claimed.

Omission test: if a set A of small labels is absent, omit any tuple whose mandatory intersection contains a member of A. Recompute the high leaf path factors forbidding A in a path or its explicitly considered other children, and omit factors for absent high leaves. Keep the original A(q) upper bounds for the clean roots (safe relaxation). This gives a uniform upper bound even with unbounded high labels. The absence sets {487,1951}, {1249,1279}, {1279,1999} yield respective rounded-up total caps 1.499918677640998, 1.499276305931626, 1.499670544517575, each strictly below L>1.499999999994543. Thus 61 has actual parent either 487 or1951, since both labels, if present, supply 61 and cannot coexist. This independently verifies an older reported 487/1951 split, whose original certificate was not counted as freshly checked.

The seven previously mandatory leaves are 7,19,31,79,127,199,499 (also isolated 3). Consider the other leaves. For a prefix of the high leaf candidate list, restrict its present labels to at most k, replace their path product by the product of the k largest caps in that prefix, leave all other path factors and the entire infinite outside-rectangle tail untouched. For k=0 and prefix through1279, the resulting upper bound is <L. For k=1 and prefix through5119, it is at most 1.499868209190875<L. Hence **at least two additional leaves exist, with first <=1279 and second <=5119**. This is a numerical upper bound on two guaranteed labels, not an upper bound on all leaves. All additional leaves <=5119 lie in the rectangle; the only such labels are 1249,1279,1999,4999,5119 (complete smooth enumeration). If 1279 is absent both 1249 and1999 are forced by the two omission tests.

The orders of 2 and5 at these five primes are (156,624),(639,639),(333,999),(357,119),(2559,2559). The verifier checks prime status by trial division and orders by the full modular orbit. Except 1249, both orders are odd so neither actual source can supply these labels. At 1249 the first order requires 3|a for 2^a=-1, impossible: a=2s odd s, and 3|s would supply 13 via 2^6+1 despite its forced parent103. The second order 624 has two-part16, incompatible with odd e and 5^e=-1. Thus both of the guaranteed extra leaves must have actual ordinary parents; neither can be an unsupplied source root.

## 5. Exhaustive 1951 branch refinement (no extra numerical assumptions)

In the branch 487 absent, the same exact omission tests {487,p} force the following 13 labels:
    823,1459,2503,2539,997,1993,1249,1279,1999,4999,5119,8191,1951.
The old ledger reports stronger conditional cores in this branch; these particular implications are newly reverified here, no claim of historical priority. Factorization and unique supply now force the expanded clean blocks
    (31,61,1951), (19,37,73,1459), (7,13,103,823)
and high blocks
    (79,157,313,2503), (199,397), (127,2539), (499,997,1993),
    (1249),(1279),(1999),(4999),(5119),(8191).
Their total with 3 costs at least 94 binary units, so use a>=94 in the exact lower abundance target. No upper bound was added. Repeat the full clean closure and high path evaluation with these now proved locks and 487 forbidden. The second pass uses MC=4096, depth9; it additionally computes complete admissible descendant closures for primes <=1000000 by exact SPF, rejecting repeated or conflicting ordinary supplies, forbidden labels, wrong locked parents. This finite hereditary test is applied to candidate small parents and the small ordinary cofactor children; above its cutoff no such rejection is used. In particular every omitted larger path is still covered by the unconditional tail. No limit on the actual prime labels or forest size is assumed.

Complete clean states: 5939. Of all 19359 full-mask root tuples, exactly 820 survive the same necessary abundance check, with maximum S50 label 251447225762493122575607436652208539. Their independent N,H,W maxima are **33,74,20**. All surviving tuples contain 2917 (the stored mandatory intersection), so that prime and the edge 2917->1459 are also forced. Actual whole high-part envelope <1.50016, with rounded-up exact upper 1.500159517735012. It still exceeds the exact lower target, so the branch is NOT closed. The omission-count test with the enlarged set of already required high leaves forces at least three further leaves in the rectangle; ordered label upper bounds 20479,49999,79999 follow by the same prefix tests. The three respective rounded-up caps in the excluded alternatives are 1.499961017164720,1.499975062881512,1.499983400929973, all strictly less than the exact target. None of the 820 configurations is asserted to admit a true completion.

## 6. Verification, prior-work scope, limitations

Run:
    python verify.py > /tmp/heap.json
    cmp verification.json /tmp/heap.json
    python verify.py --fifo > /tmp/fifo.json
    cmp verification.json /tmp/fifo.json
Both local runs actually completed and cmp succeeded. Local SHA256 verify.py 26f24a66f1491cbb77c860762e4f4621df24b48695a11394faae81fcd1180e29, Git blob db5721c48ec66d24ab60f711c5789b55fb6dbeb7. JSON SHA256 ddbdc5d8f778f1ee21199a290320396d463be792dd8bfaa44791661d70bffb32, Git blob 5906b8760c68874f8331185a64b67e9ebbf368a6 (both output files identical). Exact Fraction comparisons decide all cases; report decimals are outward-rounded or illustrative. Main closure 422570 branch tests,187685 unary tests and closure rechecks; second pass 77210 branch tests,29695 unary and rechecks. Independent FIFO/heap agreement is arithmetic reproduction, not Lean kernel verification. Lean/lake unavailable. All output claims concern necessary conditions on exact solutions, not new examples of perfect numbers.

Consulted current ledger, preceding low-multiplier proof, global-followup original and all 15 no-absence certificate rows, prior [theta branch forcing](../../Research/2026-12-01/resume/task2/THETA_BRANCH_FORCING.md), [conditional prefix tree](../../Research/2026-11-30/prefix-tree/prefix_tree.py), [reserved paths](../small-prime-capacities-20261204/RESERVED_PATHS.md), [collision report](../supply-and-anchors-20261204/COLLISIONS.md), and [cross-source report](../global-budget-20261204/CROSS_SOURCE.md). Earlier conditional 68-label/69-branch results were not assumed as universally true. The 29-label locally admissible set with F>2 in COLLISIONS.md explains why local-only abundance estimates cannot by themselves prove all exact solutions impossible. The new results are uniform cut interfaces, sharper count-free tail, and actual finite low-region/ordered-leaf caps. They do not establish a uniform upper bound on all high vertices, all leaves, X, a, or e. The original problem https://www.erdosproblems.com/1052 and original H2 remain open; no official submission or role change. Further work must use actual source equations to handle the unrestricted high part, rather than assuming a missing bound.
