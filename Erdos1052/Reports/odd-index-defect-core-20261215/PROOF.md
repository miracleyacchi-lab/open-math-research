# Odd-index congruence defect cores and compulsory-subtree compensation
2026-12-15 JST. Continuation of arbitrary-residual-packets and order-exit-dispersion; designed to apply when the previous path-gcd surcharge vanishes identically, e.g. e=4q prime odd index. Exact elementary all-size local root constraints, including contracting arbitrary actual complete subtrees. No universal X bound or H2 closure.

## 1. Setting (both source colors, arbitrary odd index)
Actual single-five odd-a H2, ordinary labels distinct primes p>=7 after fixed 3 and 313->157->79 removal, row p_v+1=2^h_v 5^w_v prod child p, h>=1,w>=0. For this report define c_v=2^(h_v-1)5^w_v. Then, writing a_v=(p_v-1)/2,
    a_v = c_v prod_child (1+2 a_child) - 1.             (1)
For ANY actual true-root tree with root r, choose ANY odd modulus m>1 coprime to 10 for which m|r-1. In particular m can be any odd divisor of the primitive packet index: the order of base b at the root is twice its half-order; for five e=4u, a packet with half-order 4d has r=1 mod8d, and for odd binary half-order d has r=1 mod2d (unique supply). We need no assumption that other vertices satisfy this congruence.
Optionally contract ANY collection of pairwise incomparable actual complete subtrees to terminal seeds, recording their root labels P. No ancestor row is contracted except the seed's own subtree. Define terminal a=(P-1)/2. The uncontracted original root congruence is unchanged.

Replace c_v by its least positive residue C_v modulo m (so 1<=C_v<=m-1 since gcd(c_v,m)=1). Replace each seed's a by its least nonnegative residue A_i modulo m (0<=A_i<=m-1). Recursively evaluate the new integer a'_v using (1), or a'_i=A_i for a seed. All a'_v nonnegative, and a'_v==a_v mod m. Call a row a defect if C_v>1, and a seed a defect if A_i>0. Neutral row or seed means respectively C=1 or A=0. We may also use any alternative positive lift C≡c mod m at a defect (and any nonnegative lift at a defective seed), but use exact 1/0 at neutral inputs and the least-residue convention for the singleton exclusion.

## 2. Defect compensation is compulsory
A subtree with no defects evaluates identically a'=0. If the whole root tree has just ONE defect, all side subtrees on its path to the true root are neutral and have a'=0. Its own value is c'-1 (row) or A_i (seed); at every strict ancestor the recursion is a' -> 2 a'. Thus
    a'_root=2^l B, 0<B<m.
Since m odd, m cannot divide this value, contradiction. Therefore EVERY true-root tree satisfying m|r-1 has either zero defects or at least TWO, for ANY contracted antichain. This uses no restriction on charge, shape, or number/length of pure unary paths. In an uncontracted zero-defect tree all row c_v==1 mod m, hence all labels 1 mod m by recursion.

Refined valuation variant: fix an odd prime q not 2,5 and let q^j|r-1. For each original row define b_v=v_q(c_v-1); for a seed b_i=v_q((P-1)/2), allowing infinity for zero. If the minimum finite t of these valuations is less than j, it must occur at least twice. Indeed modulo q^(t+1) all other rows are neutral and all other seed values zero; the unique minimum propagates by the unit 2 at each ancestor, giving v_q(a_root)=t<j. This includes t=0. Further, when t>=1, all deviations c_v-1 and all seed values are divisible by q^t; all a_v in contracted tree are divisible by q^t. Expanding (1) to first order and recursing gives
    a_root == sum_rows 2^depth(v)(c_v-1)
                    + sum_seeds 2^depth(i)(P_i-1)/2 mod q^(2t).     (2)
Thus if j>=2t the first-order weighted sum must vanish modulo q^(2t); more generally modulo q^min(j,2t). No assumption of cancellation between different trees; each tree has its own equation.

## 3. Defect core, stripping ALL exterior neutral paths and side trees
Assume nonempty defect set, which must have >=2 entries. Let z be their lowest common ancestor (if a defective row is ancestor of all others, z may be that row). It is an uncontracted row because seeds are terminal. Let core be the union of paths from z to defects inclusive. All side subtrees not in the core are neutral and evaluate to 0 in a-coordinates or 1 in p-coordinates. Strict ancestors of z have no defects outside the core and act by a' -> 2a'; thus
    m|a'_z, a'_z>0.                                    (3)
Let t be the number of uncontracted ROWS in the core (not including terminal seeds). For each defect x let ell_x be its edge distance from z. Define
    B_x=C_x-1 for a defective row, B_x=A_x for a defective seed,
    G=gcd_(defects x) (2^ell_x B_x), 
    D=prod_(defective rows) C_x * prod_(defective seeds) (1+2 A_x).
The symbol D here is the folded core mass factor, NOT the original full smooth product. Proof of extra gcd divisor: for a row v, the gcd of path-weighted defects in its own descendant core divides a'_v. For a seed this is immediate. For an internal row v, the gcd is a divisor of C_v-1 (if nonneutral) and of twice each child's local gcd whenever that child contains a defect. By induction it divides 2a'_child for all children (neutral children evaluate 0), hence divides C_v prod(1+2a'_child)-1. The all-neutral case is simply zero. This proves G|a'_z. Together with (3),
    lcm(m,G) <= a'_z < 2^(t-1) D.                       (4)
The strict upper bound follows from p'_v=2 C_v prod p'_child-1 and all p'_child>=1, recursively bounding p'_z by product of core row multipliers 2 C_v and seed labels 1+2A_i; then a'_z=(p'_z-1)/2. All exterior ancestors, side branches and neutral seed subtrees are absent from this bound, regardless of their sizes.

For m=q prime, G is coprime to q (each B_x nonzero and <q in least-residue convention), giving
    q < 2^(t-1) D/G.                                    (5)
For general odd m, lcm(m,G) gives the exact valid form. If ell_min=min_x ell_x and b_min=min_x v2(B_x), then v2(G)>=ell_min+b_min, and more precisely v2(G)=min_x (ell_x+v2(B_x)). Thus even within the core one can remove the common dyadic factor; no loss for neutral trunk above z. If actual row is uncontracted and has w, h, one can bound C_v by 2^(h-1) 5^(w mod L), L=ord_m(5), since least positive representative <= this positive lift. For a seed with actual P, A_i<=(P-1)/2, so seed factor <=P.

For prime-index e=4q, q>=11, choose m=q independently in every nonbase five true-root tree. For the odd binary source with prime a=q similarly. Let R_d be number of trees with defects; disjoint cores have t sum <=H (five H=Y-6; binary total rows <=a-Y-2); summing (5) yields
   R_d log_2 q < H - R_d + sum_core log_2(D/G)           (6)
when R_d>0. If no contracted seeds, looser explicit bound replaces sum log_2(D/G) by sum over defect rows [(h-1)+ (w mod L) log_2 5]. Thus root trees with small reduced-charge budget must spend many actual core rows. For prime e/4, when log_2 q>=delta Y and total reduced-charge budget costs <=C Y (fixed delta>0,C>=0), R_d < (1+C)/delta. Zero-defect trees are not included; they have all original labels 1 mod q if uncontracted.

In particular a single defective tree whose core complexity C0=(t-1)+log_2(D/G) is bounded by a fixed B forces
    X <= e=4q < 2^(B+2)                                 (7)
in the five prime-index branch. This is an absolute bound in this fixed-core-cost class, WITHOUT any restriction on exterior heights, total roots, remaining trees, or unmarked smooth mass. It is not a guarantee that an arbitrary actual solution has such a bounded core. If binary a=q, (5) gives a<2^B and then X<=a (from Y<=a and X<=Y). The prime-index restriction is necessary for these absolute caps on exponent/transfer; (4) itself is not restricted to prime indices.

## 4. Exact two-defect equations; single long arm and compatibility
For modulus m=q prime take least positive row lifts, and let B_x and B_y denote the respective defects as above. Two possible geometries:
(a) Comparable: x is ancestor, necessarily a row with lift C_x, and distance ell>=1 to y. All other rows neutral, giving exactly
    a'_x=(C_x-1)+2^ell C_x B_y.
Thus q|that integer, and since C_x and B_y units modulo q,
    2^ell == -(C_x-1)/(C_x B_y) mod q.                    (8)
If RHS does not belong to the subgroup generated by 2 modulo q, this configuration impossible at ANY distance. Otherwise ell is restricted to one residue modulo ord_q(2). Also q<2^ell C_x(B_y+1); (4) strengthens by dividing the weighted gcd. This congruence uses true roots, not actual prime status for the synthetic folds.

(b) Incomparable: LCA z neutral, distances ell_1,ell_2>=1, B_1,B_2>0. Exactly
    a'_z=2^ell_1 B_1+2^ell_2 B_2+2^(ell_1+ell_2) B_1 B_2.
Assume ell_1<=ell_2 without loss. Divide 2^ell_1 (unit mod q) and also gcd(B_1,B_2), coprime to q:
    q | [B_1+2^(ell_2-ell_1)B_2+2^ell_2 B_1 B_2] /
                         gcd(B_1,B_2).                   (9)
In particular
    q <= 2^max(ell_1,ell_2) (B_1+B_2+B_1 B_2)/gcd(B_1,B_2).    (10)
Thus at least ONE long arm is compulsory when both residues are small and q large. Not merely sum of arm lengths. For equal arm lengths, (9) gives 2^ell == -(B_1+B_2)/(B_1 B_2) mod q; if B_1+B_2=0 mod q this is impossible, otherwise one residue class of ell or none. For comparable identical nontrivial row lifts C, (8) simplifies 2^ell C == -1 mod q. If C is a power of 5 modulo q and both 2 and 5 are quadratic residues modulo q while q==3 mod4, such a comparable pair is forbidden (negative one a nonresidue). Example index primes congruent 31 or 39 mod40 satisfy these residue conditions (quadratic reciprocity, or its standard supplementary laws). This is a genuine symbolic congruence obstruction for the two-defect shape at unbounded index primes, not an assertion that all trees have two defects.

## 5. Contracting compulsory actual components
Take any one compulsory complete subtree with root P<q (q prime), contracted to a seed. It has 0<A=(P-1)/2<q. If all other exterior multipliers c_v==1 mod q and all other contracted seeds neutral, its true-root tree cannot have root 1 mod q. Thus at least one exterior row defect OR another nonneutral seed is compulsory. This applies simultaneously to the fixed compulsory components in prior color-band report whenever assigned to a prime-index source and q>their root labels. For example for five e=4q, if q>103 and the compulsory component 103->13->7 is in the five forest, it cannot occur in a tree with all remaining rows neutral mod q. Its additional compensator may be arbitrarily far away, or another compulsory subtree in the same tree. No assumption of component colors.
If two disjoint compulsory components rooted at 103 and 73 are placed in the same prime-index tree with no other defects outside the two contracted seeds, then B_1=51,B_2=36, gcd=3. Formula (10) gives q<=641*2^max(ell_1,ell_2). If q>103 and equal arms, (9) gives 2^ell == -87/1836 mod q (denominator unit), an exact subgroup test. These examples hold for arbitrary q and exterior path length (neutral exterior can be discarded). All mandatory component claims are inherited, not newly derived here.

## 6. Scope and provenance
The new device is to reduce every normalized row c_v modulo an odd index modulus, contract arbitrary complete subtrees to seed residues, strip neutral exterior ancestors and side subtrees, then divide the full weighted gcd before applying root congruence. All proofs elementary, valid in arbitrary branching forests and for either source. Unlike previous gcd surcharge on 5-depth, does not become vacuous when e/4 prime: nonneutral trees must have two or more defects and pay a core budget. The two-defect configurations can be checked at arbitrarily large index primes via explicit modular compatibility. However, unbounded core lengths, large residues, more than two defects, and entirely neutral forests remain possible under these necessary inequalities. No universal X bound, no proof of nonexistence in prime-index branch, no H2/Lean closure. Finite regressions are algebraic controls, not a search proving actual solutions.
- Prior arbitrary residual packets and singleton gcd surcharge: https://github.com/miracleyacchi-lab/open-math-research/tree/94eaa9e9c1010668a6b1432c8f22f39fd2288557/Erdos1052/Reports/arbitrary-residual-packets-20261215
- Prior root-connected order exits, actual root order and complete-cut caps: https://github.com/miracleyacchi-lab/open-math-research/tree/145801edfe9ce10e215b6645a052fd5e8473fba8/Erdos1052/Reports/row-frontier-divisibility-20261215 and local order_exit_dispersion/PROOF.md
- Prior compulsory subtree/color constraints: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
