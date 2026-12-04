# Modular resultant obstruction for independent repeated-word compression

2026-12-04 JST. M: paper theorem, C: exact executed controls, P: Lean helpers pending CI, O: original H2 open. Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.

## 1. Domain, motivation and comparison

The saved exact H2 type is [target_H2.txt](../../Research/legacy/phase9/target_H2.txt), blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Use the necessary balance
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p
with a,e>=1 and distinct ordinary primes p outside {2,5}. Unique ordinary supply gives two disjoint complete descending forests D2,D5. Write h=v2(p+1),w=v5(p+1), c=v5(2^a+1)<=2, X=c+sum_D2 w=e-sum_D5 w, Y=sum_D5 h. In particular sum_D2 h=a-Y<=a, sum_D5 w=e-X<=e. For all actual odd e, D2 labels are 1 mod3 (3 supplied by the five source), a=2s with s odd; both signed halves are actual factors of the binary source.

Starting ledger d49f93738b6775614616d46b42aa44f7b84fb0ea, source pointer 2af18641bc79b67323f67bc34727402349b5560e, verification/workflow and active imports checked. Compared previous [root-local compression](../root-local-compression-20261204/PROOF.md) (blob 88db7f1880fd54eb226ae47c7362873f0e078f43), entropy-packet, order-affine-dispersion, cumulative-charge-frontier, [nested repetition](../large-target-balance-20261204/EXCEPTIONAL.md) (blob f015b20e2e2aeeaba4bda8b189562617aa95ec5a), and [path plateaus](../support-cuts-20261204/PATH_PLATEAUS.md) (blob ab66c9229bf1c9bb258f9c2d812a2ed1119ae129). Prior nested-repetition paper theorem bounds the exponent for fixed global syntactic complexity; root-local compression permits growing counts of individual marked exponent sites but uses positive real roots and prime-value irreducibility. Here marked objects can be entire repeated unary motifs with varying repetition lengths and independently growing local/global counts. Their polynomials need not have positive real roots. New modular argument eliminates the irreducibility step altogether. No claim of unrestricted nested-word compression or literature-wide priority. No old-repository writes or official submission.

## 2. General compression domain

Let beta=2 or 5, gamma=7-beta, kappa=3 or 1 respectively, so gamma<=beta^kappa. Take any nonempty collection of disjoint actual complete rooted trees, with each root p_i dividing beta^n+1, n>=1, and total own-base exponent sum <=n. Each ordinary row has p+1=beta^b gamma^d prod children, b,d>=0, and multiplier even>=2.

In each tree choose arbitrarily many pairwise disjoint blocks of expanded unary rows. Each chosen block consists of l>=1 exact repetitions of a nonempty word of unary steps z->beta^b gamma^d z-1. No nesting of marked blocks as overlapping expanded rows; distinct blocks may occur above each other. A single copy has slope M0=beta^s gamma^t, s,t>=0, and affine map M0 z-U, where 1<=U<=M0-1 by composition of steps with multipliers>=2. The block maps its genuine bottom child z to
 (M0^l ((M0-1)z-U)+U)/(M0-1).
The block mark is b=ls, with fixed cross exponent d=lt; M0 and U are the actual word's integers, not approximated. Also allow marking the own exponent of selected individual ordinary rows not in blocks. All marked exponents count disjoint expanded rows, so their total <=n.

For each tree independently choose a prime ell != beta, not dividing its root. Impose these sufficient *actual* residue conditions:
- for every marked block, ell does not divide M0-1 and (M0-1)z=U mod ell for its actual bottom child z;
- for every marked individual row, ell divides gamma^d prod of its actual ordinary children.
No residue condition on unmarked ordinary rows. No need for prime-value irreducibility, nor positive roots of the polynomials. For a tree with no marks, the direct constant estimate is valid without choosing ell.

Define B_i by summing the following over its contracted tree:
  unmarked ordinary row: 1+b+kappa*d;
  marked ordinary row: 1+kappa*d;
  marked repeated-word block: s+kappa*t+2+kappa*d (d=lt).
Thus the block slope exponent of ONE copy is paid once and its entire cross-base exponent remains in the budget. Repetition length l itself does not occur in the own-base residual cost. B=sum B_i, K=sum k_i the total mark count, k=max k_i. All of these quantities are actual and unrestricted.

## 3. Theorem (explicit mass budget; both sources)

For any integer Q>=2 put M=Q^k. Then
 log_beta prod_i p_i <= M B+K n/Q+2M^2+2MK/Q.                    (A)
If K=0 the stronger log_beta prod p_i<=B holds.

In particular if log_beta prod p_i>=n/(2T), with integer T>=1, set Q=4T max(1,K), M=Q^k. For K>0,
 n<=4T M B+8T M^2+2M <=(12T+2)(4T B)^(2k).                    (B)
For K=0, n<=2T B. This permits arbitrary root count, arbitrary branching, arbitrarily long repeated words, independent repetition counts and arbitrary cross-source forest; only the displayed actual structural budget determines the bound. It is not asserted to be uniformly small.

### 3.1 Independent approximations and exact polynomial arithmetic

For tree i, by pigeonhole on the k_i coordinates of the marked b/n, choose 1<=q_i<=Q^k_i and nonnegative integers j such that |q_i b/n-j|<1/Q. If no marks choose q_i=1. Set n=q_i u_i+r_i, 0<=r_i<q_i. For each mark write b=j u_i+delta. Then |delta|<=n/(q_i Q)+j; for unmarked rows j=0,delta=b. This even works for u_i=0. Write m_i=sum marked b, D_i=sum j. The total marked b<=n yields
 sum_i q_i D_i <= sum_i q_i^2 m_i/n + sum_i q_i k_i/Q
                 <= M^2+MK/Q.                                 (1)
This independent-q budget is inherited from root-local compression.

Construct rational f_v(Z) recursively, with value the true label at Z=beta^u_i. At an ordinary row use beta^delta gamma^d Z^j prod child f-1. At a block use
 f_v=[beta^delta gamma^d Z^j ((M0-1) f_child-U)+U]/(M0-1).
Write f_v=P_v/E_v, with integral P_v and positive denominator E_v. In an ordinary row let E0=prod child E, P0=prod child P:
 E_v=beta^delta_- E0,
 P_v=beta^delta_+ gamma^d Z^j P0-E_v.
In a block with child P0/E0:
 E_v=beta^delta_- (M0-1)E0,
 P_v=beta^delta_+ gamma^d Z^j ((M0-1)P0-U E0)+beta^delta_- U E0.
Here delta_+=max(delta,0),delta_-=max(-delta,0).

Let L_v be the sum of the costs of its contracted descendants including itself, taking B_i costs and adding |delta| for marks. Induction gives both E_v<=beta^L_v and ||P_v||_1<=beta^L_v. For an ordinary row the two terms are each <=beta^(L_v-1). For a block, using U<=M0-1<=beta^(s+kappa*t), the norm contribution is at most (2 beta^delta_+ gamma^d+beta^delta_-)*beta^(s+kappa*t) times the child's common bound, hence <=beta^(s+kappa*t+2+kappa*d+|delta|) times that bound. The same bound covers E_v. At a variable block the highest coefficient after subtracting U is positive if the child is constant, because the actual child>1>=U/(M0-1); if child is nonconstant the highest coefficient is unchanged in sign. Ordinary rows and constant blocks preserve positive leading coefficient as well (constant subtrees evaluate to actual positive labels). Thus deg P_i=D_i, and
 L_i<=B_i+k_i n/(q_i Q)+D_i,
 sum q_i L_i<=MB+Kn/Q+sum q_i D_i.                             (2)

### 3.2 NEW: modular certificate replaces real-root/irreducibility reasoning

Work over the residue field F_ell. All denominators E_v are coprime to ell. By induction f_v reduces to a CONSTANT equal to the actual label mod ell. For unmarked rows substitute the known constant child residues. At a marked individual row the multiplying coefficient has residue zero by the hypothesis, so the polynomial reduces to -1, the actual row residue. At a marked block (M0-1) f_child-U reduces to zero and the remaining constant U/(M0-1) equals the actual child and block output mod ell. This holds for every signed delta and j, including j=0. At the root P_i reduces to the nonzero constant E_i p_i mod ell.

Set T_i(Z)=beta^r_i Z^q_i+1. If D_i>0, the integral Sylvester matrix of the linear map
 (A,B) -> A P_i+B T_i, deg A<q_i, deg B<D_i
has dimension q_i+D_i. Mod ell, P_i is a nonzero constant and T_i has unchanged degree q_i and unit leading coefficient. If B is nonzero then deg(B T_i)>=q_i while deg(A P_i)<q_i, so no kernel; hence the determinant is nonzero mod ell, not merely nonzero over Q. This avoids *all* assertions about prime-value irreducibility and positive real roots. Both original polynomials vanish at beta^u_i modulo p_i. The row of evaluations (1,beta^u_i,... ) annihilates the matrix modulo p_i; multiplying by the adjugate and using its first coordinate 1 proves p_i divides the integer determinant. This remains true for composite p_i if all other hypotheses hold. Hadamard on the columns yields
 log_beta p_i<=q_i L_i+D_i(r_i+1)<=q_i L_i+q_i D_i.
For D_i=0 use p_i<=|P_i|<=beta^L_i. Sum and use (1),(2) to get (A). The mass lower bound with Q=4T max(1,K) rearranges (A) to the first inequality of (B). Since B>=K>=1, replace M by (4TB)^k>=B to get the last inequality. No numerical threshold or asymptotic irreducibility lemma was required.

## 4. Genuine source applications and implications for escape

For beta=2, use n=a on D2, or on an arbitrary collection of its actual complete root trees. In odd-e H2, every ordinary D2 label is 1 mod3. Every unary step has multiplier 2^h5^w=2 mod3. Hence any repeated motif with an ODD number of unary steps has M0=2 mod3, U=M0-1 mod3 (the map fixes1), and the required block congruence with ell=3. This covers all constant-multiplier runs (a one-step word), including pure runs with odd dyadic h, and odd-length multi-letter motifs. Even-length motifs are allowed if another prime or direct residue check supplies the stated hypotheses; not automatic.

In ALL parities, the exact v3 balance permits at most one ordinary label 2 mod3, since each such label supplies 3, whose ordinary target capacity is at most one. The only other label not 1 mod3 is 3 itself. On a pure dyadic unary path, a row and its ordinary child both 1 mod3 imply h odd. Excluding rows with either endpoint among the at most two exceptions removes at most four unary rows, by unique parent supply. All remaining pure unary constant-multiplier runs are eligible for ell=3, regardless of the rest of the tree. The tree with root3 is an unmarked constant. A row with ordinary child3 can itself be marked at ell=3 (if present) without a bound on its h. For ell=5, every positive-w individual row is eligible; blocks can be chosen if their actual fixed-point congruence holds at 5. All roots of D2 are coprime5. Choose ell independently for each tree. This does NOT assert all large dyadic exponents or all arbitrary words admit such marks.

For full D2 with a>=16, root product (2^a+1)/5^c has log2>a-5>=a/2, so (B) with T=1 proves a<=max(15,14(4B)^(2k)) for k>=1 (k=0: a<=max(15,2B)). In odd e either individual signed half at a=2s has factor 2^s+1 +/- 2^((s+1)/2)>=2^(s-1) for s>=3, and removing at most 5^2 gives root mass >s-6>=a/4 for a>=24. T=2 gives a<=max(23,26(8B)^(2k)) for k>=1; k=0 gives a<=max(23,4B). The other half can have entirely arbitrary structure. These are explicit upper bounds, not lower bounds from local exclusions.

For beta=5 use ell=2. Every ordinary multiplier has positive dyadic charge, so every individually marked row satisfies the condition. Each repeated unary word has even M0, odd U, and odd bottom label; thus every such block is eligible, with no restriction on word length or parity. On D5 use n=e and T=1 for e>=2, since root product (5^e+1)/2>5^(e-1). Marking all positive w individually recovers the prior local-site regime without Cauchy or irreducibility: B<=2Y, K<=Y<3X, and e<=14(12X)^(2k) when K>0; K=0 gives e=X. More generally mixed repeated motifs can be marked, with actual cross charge paid in B.

For any fixed T, escape n->infinity is impossible if MB=o(n) and M^2=o(n). For fixed k>=1 and B<=C n^theta, C>0, 0<=theta<1/(2k), (B) gives the explicit bound n<=((12T+2)(4TC)^(2k))^(1/(1-2k theta)), with the small-source thresholds above included. In particular fixed k is a local bound only: global mark count, roots, expanded path lengths and contracted size may all grow. More generally if B=O(n^theta) and k log(4T max(1,K))<=lambda log n with lambda+theta<1 and 2lambda<1, there is no escaping sequence. These are conditional upper bounds with a new cost insensitive to repetitions of eligible motifs. They do not assume a bound on X or e separately. B still includes all cross charges, unmarked dyadic heights, and distinct motif costs. In bounded X, arbitrary nonrepeating or highly complicated words remain; in unbounded X, cross charge and complexity may also escape. No argument here proves the requisite budget growth or a uniform absolute upper bound on a.

## 5. Actual verification and limits

[audit.mjs](audit.mjs), commit 49063b597d350ba79f280190cba8fdd7bdd1203f, readback exact blob 8d3da5dbc53e4f995520505a11ad2fd9e5ff751d; [verification.json](verification.json), commit 0e78789d1519159a0a6b9a58820c67b0824a4fc0, readback exact blob 1144b80980a71970614539d1661bb233e2b50089. The first exploratory test had a JS Number/BigInt type error, corrected before the final two deterministic executions, which matched. Exact integer polynomials and fraction-free Bareiss determinants, independently checked by modular Gaussian rank. 240 synthetic trees, 1239 node evaluations/norms/mod-constant checks each, 247 negative offsets, 182 exact determinants/independent modular ranks, 11 small actual prime-source divisibility controls with exact linear resultants, of which 9 have all polynomial coefficients positive (thus no positive real root); 300 aggregate profiles, 728 independent local approximations, 300 degree and 300 aggregate budget checks. Negative control P=T=1+Z has zero determinant without the modular condition. Synthetic labels can be composite/repeated, and small actual controls need not extend to complete H2 solutions. These are regression checks, not the proof of the theorem.

Run in this directory: node audit.mjs > /tmp/modular-run.json; cmp verification.json /tmp/modular-run.json.
Local lean/lake/elan/leanchecker absent. Active Lean helper candidates cover the field-polynomial injectivity step, fixed-point cancellation and division-free rearrangement; the full determinant/Hadamard/tree theorem is not formally verified. Use pinned Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, lake build --wfail and lake env leanchecker ResearchVerification, allowlist as in VERIFICATION.md. Record actual Actions result separately. No official checker or submission, no changed problem ID. Original H2 remains OPEN.

## 6. Compatibility with the parallel distinct-level result

The concurrent ledger now also records [distinct-level compression](../distinct-level-compression-20261204/PROOF.md). Its reuse of equal own-base heights is not a new mechanism of this report. It applies to the contracted repeated-word marks as follows: let k'_i be the number of DISTINCT POSITIVE marked values b in tree i, whether they come from ordinary rows or entire eligible repeated blocks. Use one approximation coordinate per distinct value and assign the same j and delta to all its occurrences. A mark of value zero uses j=delta=0. Put k'=max k'_i. The degree and residual inequalities in (1),(2) still count every OCCURRENCE (K unchanged), but the bound q_i<=Q^k'_i replaces q_i<=Q^k_i. Thus (A),(B) hold with M=Q^k' and k' in the final power bound. If k'=0 all polynomials are constant and n<=2TB. The cost of long eligible repetitions is still charged once per motif plus its actual cross exponent, not once per repeated row. This combined version allows the number of repeated blocks per tree itself to grow when their own-exponent values lie in few levels. The prior ordinary-level theorem and its weighted refinements are credited to the parallel work; no claim to improve its constants in every ordinary-row case. This is a direct paper corollary, not an independently executed extra regression or Lean theorem. It does not prove that every actual H2 forest has bounded k' or small B.
