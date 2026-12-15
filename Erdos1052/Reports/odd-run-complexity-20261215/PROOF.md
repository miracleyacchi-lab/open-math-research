# Pure-unary run compression and non-dyadic multi-ray density
2026-12-15 JST. All-size paper-level necessary conditions for odd-a single-five H2. Two new quantitative results: (i) polynomial, instead of exponential, complexity bound for finite forests when the non-pure-unary skeleton size is fixed; (ii) a linear lower bound on the product of run complexities of finitely many escaping pure rays whenever positive five-charge is lost. No unconditional absolute bound on X or a, no Lean verification or official closure.

## 1. Setup
Write n=2^a 5^e prod p with distinct ordinary odd primes p outside 5, a odd. Every ordinary p has unique supply. Its row is p+1=2^h 5^w prod children, h>=1, w>=0. Children are strictly smaller distinct ordinary primes. Root 3 is supplied by 2^a+1 and is its own complete packet, charge zero, no children. All other ordinary rows are 1 mod3 and satisfy h+w odd. Let X=sum binary w (2^a+1 is 5-free), Y=floor(log2(5^X)); then a=Y+sum binary h. See odd-packet-escape Section 1 and odd-terminal-budget. Q_d=Phi_(2d)(2) for d|a; all d>1 packets are disjoint complete forests.

In any finite complete ordinary forest, call a row pure unary if it has one ordinary child and w=0 (h can be arbitrary). Every other vertex is a CORE vertex: leaf, genuine branch, or charged unary. This definition differs from previous compressed critical count in effective-critical, which only suppressed unary multiplier 2. Write K for the number of core vertices; T for the number of pure unary rows with h>1. No bound on either is assumed in the statements. For a nonempty forest with L leaves, R roots and charge W, K<=2L-R+W: the number of branches is <=L-R by the exact leaves-roots degree identity, and charged unary vertices number <=W.

## 2. Compress each entire arbitrary-height pure-unary stretch
Assign every pure unary row to the first core vertex reached by following its sole child downward. From one core v upward there is a maximal consecutive stretch of pure unary vertices uniquely assigned to v (possibly empty). Its length is ell_v; in upward order its heights have cumulative sums
 0=s_0<s_1<...<s_ell=H_v.
The highest label associated to core v is
 P_v=2^H_v p_v - sum_(j=1..ell_v) 2^(H_v-s_j).
At the core, p_v=2^h_v 5^w_v prod_(core children u) P_u -1. Thus exactly
 P_v=2^(H_v+h_v)5^w_v prod_u P_u - sum_(j=0..ell_v) 2^(H_v-s_j).       (1)
The core children here are obtained by contracting stretches; their highest labels are the immediate original children of v.

The set {s_0,...,s_ell} is a union of r_v=1+t_v integer intervals, where t_v is the number of h>1 among its pure unary rows; every gap h>1 starts a new interval. For each interval [b,c],
 sum_(s=b..c) 2^(H_v-s)=2^(H_v-b+1)-2^(H_v-c).
So the correction in (1) has a signed dyadic representation of length at most
 c_v=min(ell_v+1,2 r_v).                                              (2)
All powers are nonnegative exponents <=H_v+1<=H_v+h_v. For the empty stretch c_v=1. Unlike treating every h>1 as a separate branching expression, the entire stretch is represented by one leading term and at most c_v signed corrections.

Inductively, let n_v be a bound on the number of signed smooth terms in P_v. From (1), n_v<=prod_u n_u+c_v <=(1+c_v)prod_u n_u. A forest root product is a product of its core-root expressions. Hence it has a signed smooth expansion with at most
 N = prod_core (1+c_v) <= prod_core (3+2t_v) <= (3+2T/K)^K             (3)
indexed terms (last inequality is AM-GM). Every individual term is plus/minus 2^j5^k, with j,k>=0 and j<=H_total, k<=W, by induction on disjoint child subtrees. In particular each term divides the full smooth multiplier in absolute value. The exact leading full smooth term is preserved. No assumption on the lengths or heights of the stretches, the number of children, root sizes, or W. For K=0 the forest is empty and one uses N=1. In the odd-a stratum all pure unary h are odd, so the h>1 counted here are >=3.

## 3. Explicit finite-forest exponent bound for odd a
Let wt_2(m) denote number of ones in the binary expansion of positive integer m. A nonnegative integer expressed as a sum of n signed powers of 2 with nonnegative exponents has at most 2n bit transitions (including zeros appended at both ends). Proof: insert all positive terms then subtract the negative terms. Every intermediate integer is nonnegative because the final integer is nonnegative; adding a power of 2 flips a contiguous run of ones then a zero, or just a zero. Subtracting flips a contiguous run of zeros then a one, or just a one. In either case only the two outer boundaries of that flipped interval can change transition status. Thus each operation increases transitions by at most two, from zero at the initial value.

Apply (3) to the binary forest excluding singleton root 3. Its root product is exactly (2^a+1)/3 (a odd), its charge W=X, and it is nonempty because X>=1. Each smooth term with k<=X expands into at most Y+1=1+floor(log2(5^X)) signed dyadic powers. The quotient has precisely a-1 transitions for odd a>=3: using a=2m+1,
 (2^a+1)/3 = 1+sum_(j=1..m)(2^(2j)-2^(2j-1))
             = 1+sum_(j=1..m)2^(2j-1);
 its lowest bits are 11, the other one-bits isolated. Accordingly
 a-1 <= 2(Y+1) N <= 2(Y+1)(3+2T/K)^K.                              (4)
This is an effective explicit upper bound on a in terms of X,K,T, polynomial of degree K in T when X,K fixed, replacing the exponential-in-T term count of 3^(K+T). Inverting,
 T >= (K/2)*(( (a-1)/(2(Y+1)) )^(1/K)-3).                          (5)
Use zero as lower bound if right hand side is negative. For bounded X and bounded number of binary leaves, K is bounded by the degree identity, even without a bound on branch labels. Thus unbounded odd a requires a power-law growth in the number of pure unary rows with h>1. More explicitly if K<=K0, then (4) implies a-1<=2(Y+1)(3+2T)^K0, so T >= ( ((a-1)/(2(Y+1)))^(1/K0)-3 )/2. This does not bound T, and does not assert a bound in terms of X alone.

Local version: for any q prime, j>=1 and d=q^j|a, let b=q^(j-1), let W_d,K_d,T_d be the charge and core/stretch counts in that packet. Q_d=(2^(b q)+1)/(2^b+1) has at least q-1 bit transitions (its separated blocks of b consecutive ones follow directly from the alternating quotient, with bit 0; for b=1 first block touches bit 0). Since each coefficient 5^w has at most 1+floor(log2(5^W_d)) one-digits,
 q-1 <= 2(1+floor(log2(5^W_d))) prod_(core in packet)(1+c_v).
This gives local polynomial index bounds, not limited to q prime alone.

### 3.1 Conditional numerical upper bound on X from the compressed five-side complexity
Apply Section 2 to the complete five-source forest, with its own core vertices and pure unary runs. Denote its product bound by N5=prod_core(1+c_v), its full smooth multiplier by D5. The exact source identity is 5^e+1=2 R5, with R5 the ordinary root product. Thus A=2D5=(5^e+1)F5, where 1<=F5<2, so 5^e+1<=A<3*5^e. By Section 2 every expanded term divides D5 in absolute value and hence after multiplication by 2 all terms are divisible by 2, the protection coprime to base 5. All hypotheses of the earlier effective-critical protected peeling lemma (Sections 3-4) are met with N=N5, beta=5,G=1,g=2. Invoking that paper-level lemma, which uses the explicit rational-field Matveev lower bound, yields
 X<=e < [(8+4N5)(20*10^12*N5)^N5]^2.                               (4a)
Unlike its previous input 3^(K5+T5), N5 is bounded by (3+2T5/K5)^K5 for nonempty five forest. This is an improved *conditional* effective upper bound on X for specified counts, independent of binary-side complexity. The theorem cannot be read as a numerical absolute X bound until the five-side run complexity itself is bounded independently. This application uses the earlier explicit transcendence-theorem argument as a dependency; it is not a new proof of Matveev or of the earlier lemma.

## 4. Pure-ray product and rational denominator
Recall odd-packet-escape Sections 5-7. Fix X, assume a_j->infinity along actual solutions, track an escaping packet d_j=c*b_j with c stable, b_j>1 all prime factors tending to infinity. Stabilize W=W_(d_j) and z=H_(d_j)-phi(d_j). After diagonal extraction the limit abundance is
 L_d=2^z5^W/lambda_*,
 lambda_*=1 if b_j not squarefree, else f_c^mu(b_j),
 f_c=Q_c/2^phi(c).
In particular v5(lambda_*)=0. Limit forest charge P<=W. If it has finitely many leaves, it has finitely many genuine branches and positively charged rows; choose a complete finite prefix including all of them, all finite components, and initial vertices p_i of its finitely many disjoint infinite rays, i=1..m. An escaping limit is infinite, and by the single-ray irrationality lemma of odd-packet-escape, m>=2 in this finite-leaf case.

Let B be the product of the active roots in that prefix not continuing along any ray (empty product 1), H its total height; the full prefix charge equals P. Its abundance is 2^H5^P/(B prod_i p_i). Along each pure unary ray, h_(i,j)>=1, s_(i,j)=sum_(k<=j)h_(i,k), and
 theta_i=sum_(j>=1)2^(-s_(i,j)), alpha_i=p_i-theta_i.
By telescoping the ray factor beyond p_i is p_i/alpha_i, so
 Z:=prod_i alpha_i = 2^H 5^P/(B L_d)
                  = 2^(H-z)5^(P-W)lambda_*/B.                       (6)
Here B and lambda_* are 5-free (B ordinary prime product). Crucially, if positive charge is lost, P<W, then v5(Z)=P-W<0. Thus the reduced denominator D of positive rational Z is NON-DYADIC; it has odd part D_o>1, divisible by 5. Every squarefree escaping packet loses at least one charge, by its root 3 mod8 and root labels>=2d_j+1 going to infinity (odd-ray-charge Section 6, odd-terminal-budget). Accordingly (6) has non-dyadic denominator in every squarefree escaping finite-leaf packet, and more generally whenever there is any lost charge. No claim that all nonsquarefree packets lose charge.

## 5. Quantitative multi-ray theorem (arbitrary finite m)
The following proof needs only strictly increasing integer cumulative heights on each ray, p_i>=2, positivity, and rational Z=prod_i(p_i-theta_i) with non-dyadic denominator; no primality hypotheses beyond those needed to derive (6). Let D=denominator in lowest terms, nu=v2(D), D_o=D/2^nu>1 and J=floor(log2 D_o)>=1. Put
 C=sum_i prod_(j!=i) p_j, kappa=ceil(log2(DC+1)).
For integer U>=0, let n_i(U)=#{j:s_(i,j)<=U}; let r_i(U) be the number of runs of consecutive integers in this finite set (zero if empty). Define the signed digit complexity
 b_i(U)=wt_2(p_i)+min(n_i(U),2 r_i(U)).
The theorem is
 U <= kappa+nu+J[2 prod_(i=1..m) b_i(U)+1].                        (7)
In particular prod_i b_i(U) >= (U-kappa-nu-J)/(2J), a linear lower bound on a PRODUCT of finitely many run counts, not merely the existence of one infinite ray.

Proof. Truncate theta_i at cumulative height U, obtaining theta_(i,U) and Z_U=prod_i(p_i-theta_(i,U)). Since the omitted positions are strictly increasing positive integers, 0<=theta_i-theta_(i,U)<=2^-U. All factors are positive and <=p_i, so 0<=Z_U-Z<=C 2^-U by telescoping the product difference. If U>=kappa, take n=U-kappa. Then 2^n(Z_U-Z)<=C 2^-kappa<1/D. As D has an odd factor, 2^n Z is noninteger, and its distance to the next integer is >=1/D. Therefore
 floor(2^n Z_U)=floor(2^n Z).                                        (8)
The positive integer I_U=2^(m U) Z_U is a product of m positive integers 2^U(p_i-theta_(i,U)). Each admits a signed dyadic expansion of length <=b_i(U): use the ordinary binary digits of p_i and either each individual selected position or two powers per run, exactly as in Section 2. Thus I_U has <=2 prod b_i(U) bit transitions by Section 3. Since mU>=n, (8) implies the first n fractional binary digits of Z occur in the top part of the digit expansion of I_U, with zero-padding if needed. Their internal transitions are no more than those of I_U, even if the fraction starts with zeros.

After the first nu fractional digits of Z, all binary long-division remainders have reduced denominator D_o and lie strictly between 0 and 1. Every run of zeros has length at most J: k zeros imply remainder <2^-k, but remainder>=1/D_o. Every run of ones has same bound, by considering 1-remainder. For n>=nu, the last n-nu fractional bits therefore consist of at least ceil((n-nu)/J) runs, giving at least ceil((n-nu)/J)-1 internal transitions if n>nu. Combining with (8) proves n-nu<=J(2 prod b_i(U)+1). If U<kappa or n<=nu, (7) is automatic. This proves (7) for every U, with explicit constants.

## 6. Consequences for fixed-X escape in odd-a H2
For each squarefree escaping packet with finitely many limit leaves, apply (7) to its finite ray family using (6). This requires no additional bound on prime sizes, on pure unary multipliers or on branching earlier in the prefix. The constants depend on that limit packet, not on U. If all ray run complexities satisfied r_i(U)=o(U^(1/m)), then the product in (7) would be o(U), impossible. More generally if r_i(U)=O(U^gamma_i) for 0<=gamma_i<=1, then sum gamma_i>=1 is necessary. Thus the formerly possible escape of finitely many jointly sufficiently sparse rays is excluded, including the case s_(i,j)/j^m -> infinity on every ray (which implies n_i(U)=o(U^(1/m))). The restriction uses r_i, not just n_i: arbitrarily long runs of multiplier 2 cost only one run. For two rays, at least one has r_i(U) of order at least sqrt(U) along a subsequence; if one has O(log U) runs, the other must have Omega(U/log U) runs. Every ray in a finite-leaf squarefree escaping packet cannot have o(sqrt(U)) runs when m=2. For general m, at least one fixed ray has Omega(U^(1/m)) runs along infinitely many U (pigeonhole). These are rate obstructions, NOT all possible multiple-ray cases. As a sharp caution about the analytic method, in a purely digit-level model take both rays with periodic heights 1,1,1,17 (so all h=1 mod4), starts p_1=31,p_2=61 (both 1 mod15), and theta=61167/69905. The formal product (31-theta)(61-theta)=8851127287744/4886709025 is rational with denominator divisible by 25, and the rate bound holds. The recurrence preserves type-I mod5 and mod3 of the labels. However these are NOT infinite prime rays: each theta is rational, so the single-ray prime-return obstruction rules them out. This illustrates why the rate bound and congruences alone cannot prove the complete multi-ray exclusion. Dense pure rays, infinite limit leaves, and X->infinity remain open. Neither (4) nor (7) gives an unconditional absolute upper bound on a or X.

## 7. Verification and sources
python3 check.py performs exact symbolic smooth-term expansions for synthetic forests with arbitrary unary heights, charged rows and branches, checks term counts and divisibility, tests the signed binary transition lemma, checks exact odd and prime-power quotient transitions, tests rational-product inequalities on infinite eventually periodic digit sets with manufactured rational alpha products, and includes a specific non-dyadic two-ray example to demonstrate why (7) alone is insufficient. Synthetic labels need not be primes and are NOT actual unitary perfect numbers. All universal claims are proven above, not inferred from finite tests. No Lean kernel check or comprehensive priority audit.

Sources:
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Packet limit, single-ray irrationality and finite-leaf theorem: https://github.com/miracleyacchi-lab/open-math-research/blob/9225ef4e68f47f68c386815384280eba9d5372d5/Erdos1052/Reports/odd-packet-escape-20261215/PROOF.md
- Lost positive charge and ray terminal conditions: https://github.com/miracleyacchi-lab/open-math-research/blob/3a2f184cd23eb10d67da7f9c6893a1148453623f/Erdos1052/Reports/odd-ray-charge-20261215/PROOF.md
- Most recent terminal charge/branch budget: https://github.com/miracleyacchi-lab/open-math-research/blob/4775189721b03f53fb0cceea5acda087fafe5fa6/Erdos1052/Reports/odd-terminal-budget-20261215/PROOF.md
- Prior signed transitions and multiplier-2-only compression: local effective_critical/PROOF.md, Sections 1,2,5.1. The present proof preserves smooth denominator divisibility but compresses full arbitrary-height pure-unary stretches, and separately uses the non-dyadic denominator of the multi-ray product.
- Matveev as used by the prior protected peeling lemma (not reproved here): https://doi.org/10.1070/IM2000v064n06ABEH000314 ; explicit rational-field statement cited in that report: https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf Theorem 3.
