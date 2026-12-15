# Odd-index terminal charge-branch tradeoff and sharpened scarce-leaf allocation
2026-12-15 JST. Paper-level necessary conditions for the assigned odd-a H2 branch, with no size cutoff on a, d, X or trees. Not an unconditional absolute upper bound; no Lean check or priority claim.

## 1. Definitions and inherited facts
Use n=2^a 5^e prod p, where a is odd, ordinary primes p are distinct, and the exact unitary-perfect equation is (2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p. Ordinary factors have unique suppliers. For each d|a set Q_d=Phi_(2d)(2). The disjoint packet forest consists of its root prime factors and all their ordinary descendants. A row has p+1=2^h_p 5^w_p prod children, with h_p>=1, w_p>=0 and smaller distinct children. For d>1 all rows are 1 mod3, so h_p+w_p is odd. All roots p have order ord_p(2)=2d by squarefreeness and unique supply in 2^a+1. The supplementary law for 2 then implies p=1 or 3 mod8: if p=1 mod4, 2 has order dividing (p-1)/2 and is a quadratic residue; if p=3 mod4 it has even order not dividing the odd (p-1)/2 and is a nonresidue. Thus h_p=1 or 2 at actual roots. In particular roots p=3 mod8 have positive odd w_p. Every root p>=2d+1. These facts are also in odd-ray-charge Sections 1-2.

Let W_d=sum w_p over the packet, X=sum over d>1 W_d. The root 3 in packet 1 has zero charge. Let
 t_d=(2d+1)/4,
 C_d=sum_(p>=t_d) w_p,
 B_d=#{p>=t_d with at least two ordinary children}.
These are resources in the top-size region, not the entire packet. No upper bound on B_d is assumed. Define rho_d=Q_d mod5 in {1,2,3,4}; epsilon_d=0 if Q_d=1 mod8 and 1 if Q_d=3 mod8.

## 2. Root certificate (all sizes)
Every root with residue 3 mod8 has residue 4 mod5 and costs at least one own charge. For roots p=1 mod8 the table of necessary resources is:
 p mod5     alternative resource costs (charge, branches)
    1       (0,0)
    2       (2,0) OR (0,1)
    3       (1,0) OR (0,1)
    4       (2,0)
All witnesses can be taken in the subtree of p, at labels >=p/4. These are lower certificates, not assertions of realizability.

Proof: p=1 mod8 has h_p=1. If p=4 mod5 then w_p is positive even, proving the last row. Otherwise w_p=0. If p has >=2 children it supplies the branch alternative. If it has none, p=2^1-1=1 is impossible. Otherwise its sole child q=(p+1)/2 satisfies q=1 mod4, h_q=1.
- If p=2 mod5, q=4 mod5, so w_q is positive even, at least 2.
- If p=3 mod5, q=2 mod5, so w_q=0. If q is a branch it witnesses the alternative; if q has no children it is 1, impossible. Otherwise its sole child s=(q+1)/2 is 4 mod5, so w_s>=1.
Here q>p/2 and s>p/4. In particular no leaf with zero charge needs to be included as an exceptional resource, unlike the earlier unweighted obstruction. The certificates for distinct actual roots have disjoint subtrees, so their chosen costs can be summed without duplicating any witness. All witness labels exceed t_d or equal a root >=2d+1.

## 3. Complete necessary resource table
Q_d is the product of its actual distinct roots. Number of roots 3 mod8 has parity epsilon_d; pairs of them have product 1 modulo both 8 and 5. Remove pairs from consideration, dropping their resources from the lower certificate. If epsilon_d=1, reserve at least one unit of charge for the remaining such root; then remaining root product mod5 is u=4*rho_d mod5. If epsilon_d=0, u=rho_d. All remaining roots are 1 mod8.

With no branch, the charge costs for u=1,2,3,4 are (0,2,1,2). Indeed a charge budget of 1 can have at most one nontrivial residue, namely 3. With at most one branch, the costs are (0,0,0,1): zero charge and at most one branch can give only residues 1,2,3, not 4. With at least two branches, use lower bound zero. Add epsilon_d to the charge costs. This proves the entire table for C_d given B_d:
 Q mod8  Q mod5    B_d=0      B_d=1      B_d>=2
   1        1         0          0          0
   1        2         2          0          0
   1        3         1          0          0
   1        4         2          1          0
   3        1         3          2          1
   3        2         2          1          1
   3        3         3          1          1
   3        4         1          1          1
This is exact for the abstract resource certificates, not necessarily attainable by actual prime forests. In particular C_d+B_d>=m1 and C_d+2B_d>=m2, where
 Q mod8             m1 for rho=1,2,3,4      m2 for rho=1,2,3,4
   1                    0,1,1,2                 0,2,1,2
   3                    3,2,2,1                 3,2,3,1
Both inequalities and C_d>=epsilon_d hold simultaneously. Example: a squarefree Q_d=1 mod5 with exactly one unit of top-region charge requires at least TWO top-region branches (not just one). This strengthens the single-exception assertion without requiring unary complete forests.

## 4. Cyclotomic residue evaluation with no factorization of Q_d
Write c=d/rad(d), chi(k)=(-1)^((k-1)/2) for odd k. For d>1, use Q_d=prod_(u|d)(2^u+1)^mu(d/u). Mod 8 all factors with u>=3 are 1, and u=1 is 3, so epsilon_d=1 exactly when d is squarefree. Mod 5, 2^u+1 is 3 if chi(u)=1, and 4=3^2 otherwise. Its exponent relative to generator 3 is (3-chi(u))/2. Since sum mu(d/u)=0, the resulting integer exponent is
 E=-chi(c)*prod_(q|d, q prime)(chi(q)-1)/2,   Q_d=3^E mod5.
Thus if any q=1 mod4 then rho_d=1. Otherwise every q=3 mod4. With r_d=omega(d):
 r_d=1: rho_d=3 if chi(c)=1, else 2;
 r_d=2: rho_d=4;
 r_d>=3: rho_d=1.
In particular for squarefree d>1, rho_d=1 except single prime q=3 mod4 (rho=3), or a product of two distinct primes both 3 mod4 (rho=4). Thus C_d+B_d>=3 for all other squarefree d>1; for a sole 3-mod4 prime it is >=2 and C_d+2B_d>=3; for exceptional two-prime d it is >=1. For nonsquarefree d the same general table applies, including nontrivial constraints in prime-power and two-prime layers.

## 5. Fixed-X escape, quantitative joint budget
Use the subsequence and diagonal limit of odd-packet-escape Section 5. Suppose X fixed, a_j=a0*v_j->infinity with r index primes, r0 stable, fixed exponent pattern. Further stabilize their residues mod4. Let s (resp. s0) count 3-mod4 primes among all (resp. stable) index primes. Track all divisors of a_j by exponent vectors, and let D_esc be the escaping ones. Let P be the total own charge of ALL persistent binary rows; 0<=P<=X, since every finite subset of such rows is eventually present. Only finitely many have positive integral charge. Let
 B_*=liminf_j sum_(d in D_esc) B_(d_j),
 with extended value +infty allowed. For sufficiently late j, each threshold t_(d_j) is above every persistent positive-charge row, so sum_esc C_(d_j)<=X-P. All the residue costs in Section 4 are constant on the chosen subsequence. Hence
 X-P+B_* >= sum_esc m1(d),
 X-P+2 B_* >= sum_esc m2(d).
Let N=2^r-2^r0, A=binom(s,2)-binom(s0,2), D=s-s0. Counting only the squarefree escaping divisors gives the explicit necessary inequalities
 X-P+B_* >= 3N-2A-D,
 X-P+2 B_* >= 3N-2A.
Non-squarefree escaping divisors can only strengthen these sums by their nonnegative costs (compute each via Section 4). If large-region branches are absent eventually, X-P>=3N-2A, compared to the preceding bound X-P>=N. If B_* is unbounded, these inequalities need not constrain X-P beyond the separate earlier N lower bound. In all cases X-P>=N remains independently valid. Neither B_* nor P is assumed to be large or small.

For a prime a_j=q_j->infinity, N=1 and A=0. If q_j=1 mod4, X-P+B_*>=3; if q_j=3 mod4, X-P+2B_*>=3. In either case no escaped top-region branching implies at least 3 lost charge. If q_j=1 mod4 and only one charge is lost, at least two top-region branches are necessary. This excludes a specific previously allowed escape mechanism, not arbitrary prime-index escape.

If binary leaf count is uniformly bounded by L, then B_* <= L-tau(a)-beta, where beta is the number of persistent genuine branch vertices in the entire binary forest (finite under this assumption). Indeed the finite forest identity is leaves = roots + sum_branch(k_p-1), with k_p the child count; roots>=tau(a) by nonempty packets. Every persistent branch is eventually below thresholds of the escaping packets, so it is disjoint from the counted high branches. This makes the joint inequalities effective for families with a known leaf bound. Does not prove such a bound or exclude arbitrary jointly escaping rays.

## 6. Improved unconditional global charge allocation
Independently of branching, improve the prior scarce-leaf lower bound for the positive-Mobius squarefree type. Reuse odd-ray-charge Sections 1-5: every index prime >=61, and 79 is absent from binary packets due to the e=4 mod8 theorem for the assigned H2 branch (313->157->79 belongs to five-side). For the packet with none of 7,19,31,127,199, its pure-leaf cap is T=3072/3071 and the per-unit charged-leaf cap is v=1280/1278. Removing a positively charged root of a squarefree packet gives
 F_d<=T*v^(W_d-1)*(1+1/(2d+1)).
If mu(d)=+1 and d>1, at least TWO distinct index primes divide d, so d>=61*67=4087. No need for the cruder d>=61 in this type. Lower bound as before: with eta=1/4096 and lambda=3/2, F_d>=(1-eta)*rho(W_d,lambda), where rho(w,lambda) is the unique 2^z 5^w/lambda in [1,2) for the finite w range checked (verify rho/2<1-eta). Also F_d<3/2. Exact comparisons for 1<=w<=32 imply W_d>=33 for this type, improving 30. Other existing tier entries retained. In order (nonsquarefree, squarefree mu positive, squarefree mu negative), baseline costs become (25,33,20); tier costs with first present scarce token 7,19,31,127,199 are respectively
 (1,2,2), (4,2,5), (13,2,8), (16,5,14), (16,5,14).
A single token can lower the baseline in at most one packet; maximum savings per token are 31,31,31,28,28 (total 149). Thus for r=omega(a)>=1 and T_a=tau(a),
 X >= 25*T_a+3*2^(r-1)-182.
Combine with old X>=25*T_a-164 to keep the stronger bound for small r. The first-present-token matching gives tighter counts: squarefree a for r=1..6 yields X>=2,9,59,242,666,1514 (old 2,9,59,236,636,1436). This is an unconditional lower bound in the assigned stratum, using earlier paper-level e and small-index lemmas, NOT an upper bound on X.

## 7. Verification and scope
Run python3 check.py. It checks the abstract group cost table by exact finite state closure and verifies the root residue implications on all local residues mod40, compares the formula for Q_d mod5 and mod8 with exact Mobius products for 499 odd d, and verifies the refined scarce-leaf comparisons and matching using exact integer/rational arithmetic. Finite controls are supplementary; arbitrary-size claims follow from the proofs above. No exhaustive prime search, Lean check, or official closure. The remaining task is to control escaping branch resources and multiple pure rays, and especially X->infinity. The inequalities are necessary, not sufficient.

Sources:
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Previous charge/leaf and pure-ray report: https://github.com/miracleyacchi-lab/open-math-research/blob/3a2f184cd23eb10d67da7f9c6893a1148453623f/Erdos1052/Reports/odd-ray-charge-20261215/PROOF.md
- Packet limit and normalization: https://github.com/miracleyacchi-lab/open-math-research/blob/9225ef4e68f47f68c386815384280eba9d5372d5/Erdos1052/Reports/odd-packet-escape-20261215/PROOF.md
- Five-side e restriction and roots: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
