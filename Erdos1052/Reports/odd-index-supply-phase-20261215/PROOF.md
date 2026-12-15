# Odd-index unique-supply phase guards and forced defect leaves
2026-12-15 JST. Continuation of odd-index-defect-core. New exact symbolic exclusions for neutral branching, an arbitrary-defect-skeleton residue test with UNBOUNDED neutral path lengths, and a global small-leaf/defect-core bridge for prime-index source packets. No unrestricted absolute bound on X or H2 closure.

## 1. Use prime supply, not merely root congruence
Actual single-five odd-a H2: n=2^a5^e prod ordinary p, ordinary prime labels distinct, e=4 mod8; fixed 3 and 313->157->79 as in prior report. Ordinary row p+1=2^h5^w prod child p, h>=1,w>=0. Every ordinary prime has exactly one source or ordinary-row supplier counted with multiplicity. Fix ANY odd prime q outside {2,5}, q>=7. For all ordinary vertices
    p==0 mod q iff p=q,
    p==-1 mod q iff q is an immediate ordinary child of p.          (1)
The second assertion follows because q cannot divide smooth multiplier 2^h5^w and all ordinary child labels prime. Consequently there is at most ONE vertex of residue 0 and at most ONE vertex of residue -1 in the ENTIRE ordinary forest (both colors), and if there is a -1 vertex it is the unique actual ordinary parent of the q vertex. If q is absent, both residues forbidden. In the assigned 3-isolated odd-a branch, q==2 mod3 implies q absent (all ordinary labels other than 3 are 1 mod3). If q is already known to be supplied by a source, no ordinary vertex p==-1 mod q at all. Any protected q or supplier outside a selected region reduces its allowed budget. This is a global capacity stronger than separately requiring each true root ==1 mod q.

Write c_v=2^(h_v-1)5^w_v as before. A row is neutral modulo q if c_v==1 mod q. If a neutral row has just one child with residue x other than 1 (ignoring side children of residue 1), then its residue is 2x-1. For a corridor of consecutive such neutral rows, with bottom actual vertex residue x0 (including bottom), the sequence is
    x_j=1+2^j(x0-1) mod q, j=0,1,...,L.              (2)
In particular if x0 actual label >q, no zero may occur anywhere in this actual corridor (labels increase strictly upward); no -1 may occur at j>=1 because it would require q as a child, yet along-corridor child>q and other child residues 1. This is independent of whether q is globally absent. If bottom label itself ==-1 mod q, it has consumed the unique supplier budget. For general x0, each of 0 and -1 can occur at most once over ALL disjoint corridors; adjacent 0 then -1 in a neutral corridor must be actual q and its parent.

## 2. Symbolic neutral branching exclusion, even with complicated affected subtrees
Let a row z satisfy p_z==1 mod q and c_z==1 mod q. Let x_1,...,x_k be residues of those immediate children NOT congruent 1; other children are ignored. Then
    prod_i x_i==1 mod q.                              (3)
All x_i nonzero. If k=1 impossible. If k=2, necessarily inverse distinct residues:
    x_2=x_1^(-1), x_1 not in {0,1,-1}, x_1!=x_2.       (4)
Indeed equal residues imply x^2=1; x!=1, so both -1 and both distinct actual vertices would supply q, contradicting (1). This is completely independent of number of defects WITHIN the child subtrees.

If k>=2 and all nontrivial child residues coincide in x, then ord_q(x)>=3 divides gcd(k,q-1). In particular no such equal-phase branch when gcd(k,q-1)<=2; e.g. when k is a power of two and q==3 mod4, or q=2s+1 with s odd prime and 2<=k<s. The latter forces k>=s for an equal-phase nontrivial branch at a safe prime. For five prime-index e=4q, H=Y-6 bounds number of children, so q>2H+1 and q safe exclude this branch configuration regardless of arity. More generally if x takes only two reciprocal values x, x^(-1) with x not ±1, the difference of their multiplicities must be divisible by ord_q(x) (and hence zero if its absolute value is smaller than ord_q(x)).

Apply to the preceding two-incomparable-defect geometry with defect a-values B_i (least positive residues of normalized row minus 1, or contracted seed (P_i-1)/2), distances ell_i>=1 to neutral lowest common ancestor z, and neutral exterior (so z=1 mod q). Child residues are
    x_i=1+2^ell_i B_i mod q.
The fixed point of inversion -1 is forbidden for the pair, so
    2^ell_1 B_1 != 2^ell_2 B_2 mod q.                 (5)
In particular B_1==B_2!=0 modulo q and ell_1==ell_2 mod ord_q(2) is IMPOSSIBLE for arbitrary lengths, even if the unguarded inverse equation from prior report has solutions. No assumptions on original B magnitudes. This is an exact all-size added obstruction per index prime.

## 3. Finite phase guards for ALL neutral corridor lengths
Let T=ord_q(2). If x0!=1, (2) has exact period T; if x0=1 period1. The first T terms determine all possible values of corridor end residue. We must keep more than just end residue: for each end j (number of neutral ancestors on the edge) track nonnegative counts of occurrences of 0 and -1 in the visited prefix. The bottom counts may be charged separately or included, but never twice. Any longer j=j0+kT, 0<=j0<T, same end residue, with each count >= the corresponding count on shortest phase j0. This is exact by repetition; for x0=1 no forbidden states are visited. Hence for capacity based exclusion, trying every shortest phase with its prefix counts is exhaustive: reducing any actual length to its shortest phase CAN ONLY improve capacity feasibility. It need not retain actual primes.

For q absent (in particular q==2 mod3 here), set each capacity zero. If the orbit of x0 contains 0 or -1, only the prefix BEFORE the first visit is admissible; all larger lengths, including later periods, are forbidden. Otherwise the whole period is admissible. For q potentially present, capacities each at most1 globally, subtract known uses outside region. One can retain counts on x0 itself, as appropriate, and enforce the combined budget across disjoint corridors. The conditions are necessary, not sufficient; actual label q incidence or other primes may further restrict.

Two-defect comparable geometry: bottom row or seed residue x0=1+2 B_y, top defective row normalized lift C_x mod q. Child fed into top row must be C_x^(-1) mod q. Test all shortest phases of (2) ending at that residue with allowed prefix counts; if none, this configuration is impossible for every distance ell=j+1. This strengthens discrete-log criterion in previous report with all intermediate supply constraints.

Two incomparable defects: least common ancestor neutral, bottom residues x0_i=1+2B_i. Choose two shortest phases j_i, end residues x_i, with x_1 x_2=1 and total counts within each capacity. With q absent this reduces to testing reciprocal intersection of the two safe prefixes. If empty, all arm lengths eliminated, not merely those up to q. Formula (5) excludes equal phases symbolically as a special case. If original bottom labels exceed q, the stronger guard in Section 1 forbids 0 or -1 on internal corridor vertices even if q might elsewhere occur.

## 4. General compressed defect skeleton test, no restriction on defect count
Start with ANY contracted defect core as in predecessor. A row with c==1 mod q and exactly one core child can be replaced by an edge in the skeleton. Neutral side subtrees evaluate 1 mod q (actual labels themselves not assumed 1 as integers). Contract ALL such maximal corridors, keeping branching rows and defective rows, and terminal seeds or defective leaves. Each edge has an arbitrary number j>=0 of neutral rows; every remaining nonterminal row has a specified normalized coefficient c mod q, and residue calculation is
    x=2c prod(child end residues)-1 mod q.             (6)
A row that has no remaining core kids uses empty product 1. A terminal seed of actual label P uses residue P mod q. Outer neutral trunk of a root tree can be ignored for congruence: its true root 1 mod q forces its skeleton root 1 mod q because doubling of a=(p-1)/2 is invertible.

Bottom-up dynamic program: for each vertex retain triples (x,u0,u_minus) = resulting residue and number of visited residues 0,-1 in the entire represented region, bounded by capacities. At a seed or leaf record its residue and counts. To extend an edge, take each child triple and every shortest phase, adding only counts on NEW vertices j=1..j0 (child already counted). At a branching or defect row combine children by multiplying their end residues and summing capacities. Then compute (6) and add counts for the row itself. At each merge discard any triple exceeding capacities. Ignore neutral terminal branches p==1 mod q (if their hidden actual trees contain q or its supplier, ignoring those consumes less capacity and weakens test safely). A row product with zero yields -1 and vice versa, as in (1); no need to assume all provisional child residues are units.

For any actual solution and fixed contracted skeleton with specified residue coefficients, reduce every edge length to its shortest phase. This preserves every remaining node's residue inductively from seeds while not increasing either count. Therefore if no triple with x=1 survives at top, NO actual solution with that skeleton can exist for ANY nonnegative edge lengths, even unbounded. Conversely a surviving triple only certifies feasibility of this relaxed finite residue-and-capacity system; no sufficiency for actual UPN. This works for arbitrary numbers of defects/branches, not just pairs. With capacities each <=1 the table has at most 4q states; children can be combined iteratively by residue product and counters rather than enumerating all length tuples. Shared q capacity can also be enforced across different true-root trees by convolving the counts of top triples x=1.

## 5. Explicit guarded pair controls, inherited compulsory components
For q prime index and q>seed labels, suppose two complete compulsory subtrees P1,P2 are contracted into distinct terminal seeds in a tree, its only defects being those two seeds. The neutral least common ancestor and all arms must satisfy Section 3. For q==2 mod3 in assigned odd-a branch, both residues 0,-1 forbidden. The following exact examples have reciprocal pairs in unguarded phases but NO reciprocal pair in safe prefixes. All q, seed colors and this shape are necessary-condition controls only, NOT exclusions of these exponents generally.
     q   seeds      period 1,2   safe lengths 1,2  unguarded pairs
   167   103,61       83,83          14,6                41
   653   103,73      652,652          5,89              651
  1187   103,61     1186,1186         7,20             1185
  3881    73,61      388,388         28,388              22
Safe prefix length includes bottom phase j=0. Thus in these example index-prime branches, if the two seed components lie in one tree, some additional nonneutral exterior row or further nonneutral seed MUST occur; extrapolating arm lengths alone cannot resolve the guarded incompatibility. Section 2 gives symbolic families applicable to all q without finite index cutoff.

## 6. Global exact abundance forces a defect leaf outside a sparse index set
We also link the full product identity to the preceding defect-core theorem. Work in either prime index branch: five e=4q or odd binary a=q, q>=7 (actual hypotheses may force larger q). Use its nonbase source Q and corresponding forest abundance F=prod(1+1/p), 1<F<2, with E=e or a, b=5 or2. Source Q=(b^E+1)/A, A=626 or3. By previous transfer identities, cancellation gives
    S = A 2^H 5^W / b^E = (1+b^(-E))F
      = (313/160)2^Y 5^(-X)   (five)
      = (3/4)2^(-Y)5^X        (binary).
Here H,W are the local remaining source totals, Y=floor(X log_2 5). Since S>1, its logarithmic form nonzero. Also X<=E<=4q and Y<3X. Use prior rational-field positive-base Matveev bound (the same as order-exit-dispersion and small-leaf-packet-budget), with base heights 1,2,7 for 2,5,313/160 or3/4, exponents Y, X and1. Set C=10^13, ell=1+ln(16(q+1)); coefficient 1.4*30^6*3^4.5*14<C and B=16(q+1) dominates the exponents. After omitting trivial factors if necessary,
    S-1>exp(-C ell).
If E>=4C ell, then F-1=(S-1)-b^(-E)F > (1/2)exp(-C ell) since F<2 and ln b>1/2. Invoke inherited elementary small-leaf lemma: F-1>(1/2)exp(-eta), eta>=5, implies some leaf p<exp(4 eta) by ascending path partition and summing distinct smooth leaf pairs. (Proof: if all leaves >=P0, F-1<48 P0^(-1/2).) If E<4C ell, every leaf <=Q<b^E<exp(8C ell) since ln b<2. Thus in either case a genuine leaf p obeys
    ln((p+1)/2)<8C ell.
Write c=(p+1)/2=2^u5^w, u=h-1>=0,w>=0; c>1 and u,w<16C ell. If c==1 mod q, q divides the nonzero integer 2^u5^w-1. For size bound Z>=7 put L_Z=ceil(16C[1+ln(16(Z+1))]) and explicit exception set
    B_Z={prime q<=Z: q|2^u5^w-1 for some 0<=u,w<=L_Z, (u,w)!=(0,0)}.
Number of distinct prime factors of each nonzero integer bounded by 4L_Z (since 10^L_Z<2^(4L_Z)), so
    |B_Z| <=4 L_Z (L_Z+1)^2 = O((ln Z)^3).             (7)
For EVERY actual prime-index source with q<=Z outside B_Z, a small leaf as above is NONNEUTRAL modulo q. The predecessor's compensation lemma therefore forces at least one MORE defect row within its same true-root tree (without contracting any seeds). Previous small-leaf witnesses did not force the leaf's congruence class or tie it to another defect in the same tree. No restriction on number, sizes or charges of internal vertices. This is an unconditional index-sparsity alternative, NOT a density assertion about possible actual UPNs. Constants are huge and deliberately conservative. For a single q one can use L_q instead of L_Z. The conclusion that the root packet contains a compensating pair does not bound their residues or connecting core cost, so cannot claim an absolute X cap from (7).

## 7. Scope and references
Exact arithmetic proofs for all sizes and arbitrary neutral corridor lengths. Matveev is an explicit prior dependency ONLY in Section 6, not for capacity guards or symbolic exclusions. No guarantee every candidate has repeated phases, safe-prime index, a bounded defect skeleton, or a bounded cost. Large residual defects and arbitrary differing phases remain; exceptional index set might contain all solutions. Thus no unrestricted absolute X bound, no prime-index branch closure, no H2/Lean/official submission. Finite regressions check algebra and phase reductions, not primality of an actual UPN.
- Prior odd-index core: https://github.com/miracleyacchi-lab/open-math-research/tree/51ca92d47e898fa0a00f4f44b568006c3ff7aa34/Erdos1052/Reports/odd-index-defect-core-20261215
- Prior compulsory components: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Prior rational form and small leaf: local order_exit_dispersion/PROOF.md and small_leaf_packet_budget/PROOF.md (their elementary leaf bound and Matveev rational-field dependency).
- Matveev statement: Theorem 3, Bravo-Herrera, Mathematica Bohemica 145 (2020), https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf (checked in prior report); order-exit reference https://link.springer.com/content/pdf/10.1007/s40590-021-00312-8.pdf#page=5.
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
