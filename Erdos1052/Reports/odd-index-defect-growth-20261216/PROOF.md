# Quantitative growth of congruence defects via protected atomic peeling
2026-12-16 JST. Continuation of odd-index-supply-phase, effective-critical and joint-prefix-complexity. New theorem for arbitrary source size, every auxiliary prime q>=7, and every logarithmic cutoff U satisfying 256<=U<=E: either a small nontrivial neutral smooth coefficient exists, or the defect count below exp(U) obeys an explicit quantitative lower bound. For prime-index packets, exceptions for each fixed defect count have polylogarithmic cardinality; outside a sublinear exceptional set the number of defects grows at least (1/24-o(1)) ln q/ln ln q. No absolute bound on X or H2 closure.

## 1. Actual pure chain guard
In the assigned odd-a single-five stratum, ordinary primes are distinct and p+1=2^h 5^w prod(child labels), h>=1,w>=0. Unique ordinary supply gives disjoint actual source forests. If an ascending modal (unary multiplier exactly 2) chain starts at an actual prime P with an ordinary child r, then P=-1 mod r. The j-th ancestor on the chain equals 1+2^j(P-1)=1-2^(j+1) mod r. At j=ord_r(2)-1 this is 0 mod r, but the ancestor is strictly larger than P>r, impossible for a prime. Thus modal chain length <=ord_r(2)-2, independently of P or source size. If there are several ordinary children, take the minimum. If P itself is the guard prime, the return to residue 0 at j=ord_P(2) gives length <=ord_P(2)-1. For the known compulsory components 103->13, 73->37, 61->31, 397->199, the child-based bounds are 10,34,3,97 respectively. This does NOT bound an arbitrary neutral corridor modulo an unrelated index prime: it may contain nonmodal rows.

## 2. Retain all small labels, with no bound on omitted forest
Use the exact nonbase source quotient Q=(b^E+1)/G, (b,E,G)=(2,a,3) for odd binary or (5,e,626) for e=4 mod8, after removing the complete fixed base trees. Let full smooth product A0=2^H5^W, abundance F=prod(1+1/p)<2 and A=G A0=(b^E+1)F. Thus A<3 b^E for E>=256. Every subtree row multiplier divides its subtree smooth product, and these products multiply over disjoint subtrees. These exact identities follow by cancellation. We use q>=7 prime arbitrary (not necessarily a divisor of E for Sections 2-4), normalized coefficient c=2^(h-1)5^w. A defect is a row with c!=1 mod q, irrespective of its label.

For any REAL U with 256<=U<=E, put B=exp(U). Retain all vertices p<=B; this is downward closed, hence a forest of complete actual subtrees. Write F_B for its abundance, D for its number of defect rows. Every prefix root contains a distinct true leaf p=2^h5^w-1<=B, so root count r<=(2U+3)^2: h,w<=2(U+1) by ln2,ln5>1/2.

Partition omitted vertices into ascending paths by selecting one omitted child whenever there is one. A path starts either at a row consuming at least one prefix root (at most r by unique supply) or at a true smooth leaf p>B. A path starting p has log abundance <=2/(p-1) by p_next>=2p-1 and telescoping the factors for the geometric comparison; equivalently this follows by summing 1/p_j. For high leaves 2/(p-1)<=4/(p+1); all pairs (h,w) distinct. Summing 2^(-h/2)5^(-w/2) over h>=1,w>=0 gives <6. Thus
    ln(F/F_B) <= 2r/(B-1)+24 B^(-1/2).
Since E>=U, ln((1+b^-E)F/F_B)<= e^(-U/2)+2(2U+3)^2/(e^U-1)+24 e^(-U/2) <=26 e^(-U/2) for U>=256. (4(2U+3)^2<=e^(U/2), by monotonicity of the ratio from U=256.) Therefore
    0 < delta := A/(b^E F_B)-1 <=52 exp(-U/2)< exp(-U/4).          (1)
No omitted vertex count, total exponent, or transfer bound is assumed.

## 3. If no small neutral coefficient exists, prefix has at most 2D critical rows
Suppose no nontrivial c=2^u5^w (u,w>=0, u+w>0) with c<=B is 1 mod q. For every prefix row, c=(p+1)/(2 prod child labels)<B, so every prefix row with c!=1 as an INTEGER is a defect. All leaves have c>1. Define critical = leaf, branching row, or nonmodal unary row (multipler !=2). Every leaf and nonmodal unary row is a defect. Branch count <=leaf count (exact degree sum), so M=#critical <=D+leaf count<=2D. This argument allows arbitrary branching, charge, and sizes of discarded rows.

Compress every maximal consecutive modal-unary stretch above a critical vertex. For each base critical row, represent the normalized root value f=p/D_v by prod(child normalized values)-1/D_v, where D_v is full local smooth product including every retained descendant. It has one negative atom of denominator D_v. A modal stretch of length k>=1 has lower product D0, upper product D1=2^k D0 and upper normalized value f_top=f0-1/D0+1/D1. It gives two signed atoms. Each critical vertex has at most one such stretch above it; total atoms N<=3M<=6D. Empty prefix allowed with N=0.

Sort all atoms by increasing smooth denominator d_i; at ties take negative before positive. Let f_j be full forest normalized product when only first j atoms are enabled, starting f_0=1 and ending f_N=1/F_B. For every intermediate j, local correction at each modal stretch is nonpositive (negative enabled before its positive), and at each base row is 0 or -1/D_v. Thus every local normalized value <=1. They are also positive: in unnormalized coordinates each base row with multiplier m>=2 and at least one child >=2 produces >=m*2-1>=3, while a leaf multiplier m>=8 yields >=7. Modal stretches produce 2^k(P_partial-epsilon_minus)+epsilon_plus>=2, since lower label >=2 and k>=1. These induction bounds include all intermediate enablements.

By induction each local partial normalized denominator in lowest terms divides its actual local smooth product: child products are disjoint and divide D_v; local d_i divides D_v as well, and the block denominators D0,D1 divide D1. Hence A0 f_j is an integer. Also the denominator divides the product of *enabled* atom denominators, by the same recurrence (coarser but useful for height). Since 0<f_j<=1, its rational logarithmic height <=S_j=sum_(i<=j) ln d_i. Each new atom changes the entire forest normalized product by at most 1/d_i, because along ancestors it is propagated additively through modal stretches and multiplied by sibling normalized values in (0,1] at base rows. Consequently
    |f_N-f_j|<= N/d_(j+1) (j<N).                               (2)
The proof uses linear atom count, not expansion into exponentially many signed smooth terms.

## 4. Protected approximate peeling, no vanishing prefix
Put C=10^13, L=1+ln(4E+16), V=8. Each integer A f_j=G(A0 f_j) is divisible by G, coprime to b, so A f_j!=b^E for ALL intermediate prefixes. Use the rational positive-base specialization of Matveev (same prior dependency as effective-critical). For A f_j/b^E the bases are 2,5,G f_j, exponents H-E or H, W-E or W, and 1. Since A<3 b^E and ln2>1/2, absolute exponents <4E+16. Height parameters 1,2,V+S_j suffice (ln G<7); the rational logarithm absolute value is at most height. The theorem coefficient 1.4*30^6*3^4.5*2 is <C; trivial factors may be omitted, with the smaller-dimensional constants dominated. Thus
    |A f_j/b^E-1| > exp(-CL(V+S_j)).                           (3)
Only Matveev is external; exact integer protection avoids all possible vanishing partial expressions, even though this is an approximate equality.

By (1),(2) and A/b^E<3,
    |A f_j/b^E-1| <= exp(-U/4)+3N/d_(j+1) (j<N).
If U/4<=CL(V+S_j)+ln 2, stop. Otherwise the first term is less than half of (3), giving
    ln d_(j+1)<ln(6N)+CL(V+S_j).
Set Z_N=8+ln(6(N+1)), z_j=Z_N+S_j. Before stopping, z_(j+1)<=(1+CL) z_j<=2CL z_j. At j=N, (1) and (3) force stopping (works also N=0). Thus
    U/4 <= CL z_j+ln 2 <=2CL z_j <=2CL Z_N(2CL)^N.
Both factors increase with N, hence with N<=6D we have proved the new general necessary inequality
    U <= 8 CL [8+ln(6(6D+1))] (2CL)^(6D).                       (4)
It applies for all E and q as above when no nontrivial neutral smooth c<=exp(U) exists. There is no fixed defect-count assumption in (4).

## 5. Prime index consequences: many defects, sparse bounded-defect exceptions
Now E=q in binary or E=4q in five, q>=7 prime. L_q=1+ln(16(q+1)) dominates L, since 4E+16<=16(q+1).
For q>=2^32 take U=q^(1/4) (256<=U<=E). If some neutral nontrivial c<=exp(U) exists, q divides 2^u5^w-1 with 0<=u,w<=ceil(2q^(1/4)), u+w>0. For all q<=Z this exceptional set has at most 4K_Z(K_Z+1)^2=O(Z^(3/4)) primes, K_Z=ceil(2Z^(1/4)); each integer 2^u5^w-1 has <=4K_Z distinct prime divisors because 10^K_Z<2^(4K_Z). Add the finite q<2^32 if desired. Outside this explicit set (4) shows
    q^(1/4) <= 8 C L_q [8+ln(6(6D+1))] (2C L_q)^(6D).
In particular along q->infinity outside the exceptions,
    D >= (1/24-o(1)) ln q / ln ln q.                           (5)
Proof: if D>=ln q, trivial. Otherwise ln(8+ln(6(6D+1)))=O(ln ln ln q) and ln(2CL_q)=ln ln q+O(1); take logs and divide. Here D counts actual defects among p<=exp(q^(1/4)), not an abstract count of reduced cores, and each is actual nonmodal or leaf/branch multiplier c!=1. This is stronger than mere existence of a pair. No inference that actual possible solution indices avoid the exceptional set.

Sharper exceptional count for any fixed defect threshold d>=0: set
    U_d(q)=256+16 C L_q [8+ln(6(6d+1))](2C L_q)^(6d).
If q>=U_d(q) and a prime-index actual source has at most d total defects, applying (4) with U=U_d(q) forces a nontrivial neutral coefficient c<=exp(U_d(q)) (since otherwise D<=d contradicts the strict choice of U). In fact <=d prefix defects alone suffice. For q<=Z, every such bounded-defect index either q<U_d(Z), or divides some 2^u5^w-1 with 0<=u,w<=K'_Z=ceil(2U_d(Z)), u+w>0. Thus the count of these prime indices <=
    ceil(U_d(Z)) + 4 K'_Z (K'_Z+1)^2 = O_d((1+ln Z)^(18d+3)).  (6)
No bounds on neutral rows or modal runs are assumed. The constants are huge. The set, though sparse, is not necessarily finite; no absolute q or X bound follows.

## 6. References and scope
- Previous congruence cores and supply guards: https://github.com/miracleyacchi-lab/open-math-research/tree/190a3bc5969932168a92f3087f87f0138c048cbe/Erdos1052/Reports/odd-index-supply-phase-20261215
- Effective protected signed-term peeling and modal compression: local effective_critical/PROOF.md (prior proof with Matveev). Local joint_prefix_complexity/PROOF.md (prior unrestricted-template atoms and tail). The new combination counts only modulo-q defects, not all critical rows of the full forest, and yields sparse bounded-defect index sets.
- Known compulsory components: local odd_transfer_coloring/PROOF.md, https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Matveev explicit rational product bound: Theorem 3, Bravo-Herrera, Mathematica Bohemica 145 (2020), https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf (prior verified dependency).
- Assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2

No general absolute upper bound on X, a, or e; unknown bounded-defect exceptional indices and growing-defect regime remain. The new alternative is a necessary structural lower bound that applies to arbitrary source sizes; prime-index sparsity is a consequence. No Lean, official submission, or claim of independent worldwide novelty. Finite controls supplement, not replace, the universal proof.
