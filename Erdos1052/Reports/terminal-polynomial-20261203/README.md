# Erdős 1052 — valuation peeling and exact multi-vertex terminal completion

2026-12-03 JST. M = mathematical proof, C = executed computational certificate, O = open. **Original H2 remains open.** Exact target unchanged `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Start shared ledger blob `326ff107113e5a244bc0f40f9b19a94b27f54396`, LEDGER_SOURCE.txt `2af18641bc79b67323f67bc34727402349b5560e`, VERIFICATION.md `bcec3ec0a1c0ed584594f683baf2ca583a594cfb`. Previous terminal-frontier report/manifest checked; X20,21,24 high-dyadic closures are inputs, not new counts. Prior full low and high enumerators are included unchanged as `low_prior.py`, `high_prior.py`. Local Lean/lake not available. No official submission, assignment, or lease change.

## 1. Exact setting

Let a,e>0, P distinct primes excluding 2,5, and use the unchanged exact balance

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1) 5^e prod_P p.

Unique supply gives disjoint complete forests D2,D5. For h(p)=v2(p+1), w(p)=v5(p+1), define X=v5(2^a+1)+sum_D2 w, Y=sum_D5 h=floor(log2(5^X)). Here focus e=4 mod8, e>=41, and the original H2 restrictions. Remove fixed five tree 313->157->79 (h=6,w=1), leaving S5 of h-budget H=Y-6. The root product of S5 is (5^e+1)/626, and e=X+1+sum_S5 w. With an increasing prefix of S5 having old frontier roots of product D, r remaining h-units, consumed w=T, put E=X+1+T and Delta=626*2^r*D-5^E>0. Every true nonbase five root has v2(ord_p(5))=3 and h(p)=1. If 3 absent from D5, all labels in S5 are 1 mod3 and h+w is odd. These exact source relations are inherited.

## 2. Two-vertex terminal equations (M)

Exactly two remaining vertices have h-values r-1 and 1, r>=2, because the last is a true root. Partition old frontier roots into products A,B,K: consumed by first, by second, and retained. D=ABK. Write U=5^u,V=5^v, and L=626*K*2^(r-1)*A, M=1252*K*B.

* Independent new roots: p=2^(r-1)*A*U-1, q=2*B*V-1. Their exact identity gives Delta*U*V-L*U-M*V+c=0, c=626*K-1>0. Equivalently (Delta*U-M)(Delta*V-L)=L*M-Delta*c. For m=min(u,v), reducing the first equation modulo 5^m gives m<=v5(c). Enumerate m and which of u,v is m, then solve one linear equation for the other. The coefficient cannot vanish at a solution because L*U-c>0 and M*V-c>0. Both rearranged coefficients are positive integers at a solution. In particular u+v<=2*v5(c)+floor(log5(max(L,M))). In the actual e=4 mod8 source, this independent-root case requires r=2 (both h=1).
* New chain: p=2^(r-1)*A*U-1, q=2*B*V*p-1, and final identity is 626*K*q=5^E*U*V+1. Thus V*(Delta*U-M)=626*K+1. Consequently v<=v5(626*K+1), and U=(M+(626*K+1)/V)/Delta. Test exact integrality and whether U,V are powers of five. An explicit bound is u+v<=v5(626*K+1)+floor(log5(M+626*K+1)).

No search over the magnitudes of new primes or over an arbitrary multiplier interval is required. Check order of labels, parity, primality, root order, and original e restrictions after algebraic enumeration. The special solver `two_vertex` implements these formulas. The same formulas with general integer q0>1 in place of 626 hold for any fixed base coefficient.

## 3. Arbitrary terminal topology: valuation peeling (M)

This is the principal general result. Fix a finite topology of k new vertices, indexed in increasing label order, with old frontier roots p_i (product D) each assigned either to one new parent or retained, and each new vertex either a true root or assigned to a later new parent. Fix positive h_i summing to r. There are only finitely many such topologies and h compositions, because k<=r; do not fix any bound on the new five charges w_i or labels. Set U_i=5^w_i. By recursively evaluating p_i(U)=2^h_i U_i prod(children)-1, the final root product R(U) is an integer multiaffine polynomial in the U_i. Multiaffinity follows because disjoint descendant trees have disjoint variable sets and each vertex is used by its unique parent at most once. Exact completion requires

    f(U) = q0 R(U) - 5^E prod_i U_i - 1 = 0,

with q0=626 in the main branch; the argument works for any integer q0>1, E>=1. This is an ordinary integer polynomial, not an assertion that zero-valued variables describe real primes.

Assign any subset of variables their known powers of five; let W be their total w. With at least one unassigned variable, evaluate all unassigned U_i at zero. The resulting constant is

    c=q0 R0-1,  an integer congruent to -1 mod q0.

In particular c is NEVER zero, irrespective of the topology, signs or fixed values. If a completion has m=min(unassigned w_i), every nonconstant term in the remaining polynomial is divisible by 5^m. Therefore m<=v5(c). Enumerate the index attaining the minimum and its nonnegative exponent up to v5(c); break ties by least index, and enforce nondecreasing (w,index) to avoid duplicates. Recurse after assigning that variable. When one variable remains, f=A*U+c is linear; if A=0 there is no solution, otherwise the only candidate U=-c/A must be a positive integral power of five. The recursion has finite branching at EVERY stage and depth k. It enumerates all exact algebraic completions (then impose actual prime/order constraints). No arbitrary upper cutoff on w or on any prime is used. This proves termination for each fixed topology, not for all X at once. `solve_topology` implements this proof with exact integers. If r=0, check the existing root product directly.

Explicit bounds: put B0=floor(log_5(q0*2^(r+k)*D+1)). At a partial assignment, bound the absolute value of each evaluated label (or 1 if smaller) recursively: an assigned vertex's max(1,abs(label)) is <=2^(h_i+1)*5^w_i times the corresponding products for its children; an unassigned zero vertex gives label -1. Disjointness of subtrees gives |R0|<=2^(r+k)*D*5^W. Thus |c|<=(q0*2^(r+k)*D+1)*5^W, and m<=B0+W. Assigning the smallest remaining exponent increases W to at most 2W+B0. Starting at W=0 yields

    sum_i w_i <= (2^k-1) B0
               <= (2^r-1) floor(log_5(q0*2^(2r)*D+1)).

Every actual new positive prime label is at most 2^r*5^(sum w_i)*D, by the tree recurrence and positivity. With q0=626 and E=X+1+T this gives e<=E+(2^r-1)*floor(log_5(626*2^(2r)*D+1)), an explicit prefix-dependent upper bound. This is not claimed sharper than all earlier charged-prefix bounds. The new gain is a finite equation solver independent of the order of the prime magnitudes, and a much smaller exact valuation search in terminal cases. Taking the prefix empty gives a finite algorithm for each X, but fixed-X finiteness was known already and is not new.

## 4. Uniform small-charge nonbase root (M)

Write e=b*v, v odd, b in {1,2,4}, e>=41. Remove the fixed base five component with ordinary root product (5^b+1)/2. The remaining true roots p_1,...,p_s are nonempty and satisfy (5^b+1) prod p_i=5^e+1. Put m=min_i v5(p_i+1). The global five charge ensures e>=m. Since every p_i=-1 mod 5^m, we have

    5^m divides (5^b+1)*(-1)^s - 1.

If s odd this integer is -(5^b+2), prime to 5: m=0. If s even it equals 5^b: m<=b. In particular for e=4 mod8 and 3-free D5, true roots have h=1, and h+w odd implies w even. A nonbase root with w<=4 cannot be a leaf: leaf candidates are 1,49,1249; 1 is not prime, 49 is composite, and 1249 is prime with 5^624=1 and 5^312=-1 modulo 1249. Thus its multiplicative order has 2-part 16, not the required 8. Therefore some nonbase root is internal, with w<=4 (w=0 if s odd) and p+1<=1250*product(its ordinary children). For e=2 mod4, h=1 and w<=2, so even if no mod3 restriction is imposed the leaf candidates 1,9,49 all fail. In that parity too at least one nonbase root is internal. No bound on its child product has yet been obtained. These are all-size root constraints, not an upper bound on X or a.

## 5. Executed certificates (C)

`audit.py` uses an independent recursive tree evaluator and finite grid for 720 arbitrary topologies, 13,838 grid evaluations, 554 partial evaluation congruence/size checks, 10,000 specialized/general two-vertex comparisons, six positive actual five-source suffix controls (ten vertices total), 300 root constant checks and four small root/leaf checks. It also checks all returned algebraic solutions by exact substitution. Finite grids are regression tests; general completeness comes from section 3. Exact output in `audit.json`.

Reproduced previous low generator at B=16384, with the inherited joint D2/D5 envelopes under high-dyadic H2 (e=4 mod8, t>=20, 3 absent from S5), and evaluated the four residual transfer values. Full low row JSONs are regenerable using `low_prior.py`; exact hashes and counts in `row_manifest.json`. To avoid archiving a 68MB raw row list, the archive contains only the selected rows r<=5. No finite cutoff on actual primes is assumed: the inherited generator enumerates all low forests and upper-bounds the whole high tail, using exact h-budget and disjoint leaves. Its proof is in the previous terminal-frontier README. The inherited high enumerator uses p<(r+1)*626*2^r*D/Delta and all subsets/multipliers inside the derived bound, with exact terminal equation. A compositeness-witness filter can retain composites (safe for negative results); it is not claimed to prove primality. Root filters include original e restrictions, including gcd(e/4,105)=1. All selected searches completed without abort or hits.

|X|All low rows|r<=2 (new direct solver)|r<=5 (full high search, inclusive)|high states|candidate labels|
|--:|--:|--:|--:|--:|--:|
|33|9820|69|403|2896|7906|
|39|27487|61|411|3449|8937|
|45|14349|0|3|38|113|
|51|501665|1|28|236|824|

`tail_cases.py` enumerates all root allocations and both exact two-vertex patterns for the 131 r<=2 rows: 119,334 topologies, 76,813 rejected by necessary mod8, zero algebraic solutions among the rest. `topology3.py` exhausts all two- and three-vertex topologies of six selected r=3 rows (three each of X33 and X39): 237,732 topologies, 159,069 mod8 rejections, 1,111,527 recursive states, zero algebraic solutions. Those six and the 131 rows are already included in the 845 r<=5 exclusions and are NOT counted again. `high_prior.py` full coverage for r<=5: 6,619 states, 17,780 candidate labels, zero hits. The counts of all low rows and high results are in the retained logs. Thus, for each of these four X values in the original high-dyadic H2 branch, any actual S5 must satisfy r>=6 at B=16384, or sum of h for its low vertices <=Y-12. This is a necessary lower bound on the remaining budget, NOT a closure of any entire X class. The remaining low rows are 9417,27076,14346,501637. All four classes remain open.

No new Lean acceptance; no claimed official solution or numerical completion percentage. No new absolute cap on X,t,a. The main unresolved issue is controlling unrestricted X and binary source-root magnitudes; fixed-X terminal algorithms do not suffice. Full selected computations and synthetic checks executed. `RUN.sh` is a reproduction driver; end-to-end replay is not asserted. SHA256SUMS and ZIP integrity verified. The prior archive's manifest was checked. Sources: [shared ledger](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/LEDGER.md), [prior terminal-frontier proof](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/terminal-frontier-20261203/README.md), [joint leaf allocation](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/joint-leaf-allocation-20261203.md), [original H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2).
