# Transfer-normalized two-atom peeling, weighted defects, and arbitrary index
2026-12-16 JST. Continuation of odd-index-defect-growth. New improvements: linear compression 4D rather than 6D, Matveev parameter depends on transfer X rather than source exponent E, an exception-free bound for arbitrary (including composite) index, weighted neutral-charge alternatives, and sharper prime-index sparsity. No absolute unconditional bound on X or H2 closure.

## 1. Exact normalizations
Use the assigned odd-a single-five H2, e=4 mod8, with isolated base 3 and complete five base 313->157->79. Remove those fixed source components. Each nonbase ordinary forest has quotient Q=(b^E+1)/G, (b,E,G)=(2,a,3) or (5,e,626). Ordinary row p+1=2^h5^w prod(children), h>=1,w>=0. Distinct ordinary primes have one supplier. Let A0=2^H5^W be full local smooth product, F=prod(1+1/p)<2, A=G A0=(b^E+1)F. Global transfer X>=1, Y=floor(log_2(5^X))<3X and X<=E for either source. Previous exact transfer identities give
    S=A/b^E=(1+b^-E)F
     =(3/4) 2^(-Y) 5^X                 (binary)
     =(313/160) 2^Y 5^(-X)             (five).
In particular the exponents of this fixed-rational-constant form are bounded by 3X, not E. This is important even when log E is comparable with X or when E escapes for fixed X.

Take ANY real U with 256<=U<=E and retain all labels p<=exp(U), a forest of actual complete subtrees. Write F_B for its abundance. The omitted-forest estimate from odd-index-defect-growth (Section 2) is valid with no omitted count or size bound:
    0 < S/F_B-1 < exp(-U/4), S<3.                              (1)
We use that proof (partition omitted rows into ascending paths starting either above a distinct prefix root or at a genuine high smooth leaf, use reciprocal sum and geometric series).

## 2. Two atoms per critical vertex, including arbitrary modal chains
A modal row is unary with exact multiplier 2. Critical row = leaf, branch, or nonmodal unary. M=#critical rows in retained forest. Assign each maximal modal run to the critical vertex immediately below its bottom. Base critical v has local smooth product D0 (including all child subtrees), multiplier m_v=2^h5^w, and child normalized product P. Its normalized value is P-1/D0. If k>=1 modal ancestors in assigned run, D1=2^k D0, and their top normalized value equals
    P-2/D0+1/D1 = P-1/(D0/2)+1/D1.                           (2)
Both denominators are positive smooth integers dividing D1, because D0 is even. For k=0 use P-1/D0. This combines the two negative atoms of the previous proof into a SINGLE negative atom. Hence the total atom count N<=2M rather than 3M. Neither the modal lengths nor child sizes are bounded.

Sort all atoms by denominator, negative before positive on ties. Let f_j be forest normalized product with first j enabled; f_0=1, f_N=1/F_B. Negative atom of (2) necessarily precedes its positive; every local correction <=0. Intermediate normalized values are in (0,1]: by induction an unnormalized critical or run-top value for k=0 is m_v prod P_child-epsilon_minus>=2, since a leaf m_v>=8 and a nonleaf has at least one child value >=2. For k>=1 it is 2^k(m_v prod P_child-2 epsilon_minus)+epsilon_plus>=2, by the same bound m_v prod P_child>=4. Thus no intermediate zero or negative value, independently of which atoms have been enabled. Denominators in lowest terms divide each local smooth product by recursion and also divide product of enabled atom denominators. Hence A0 f_j integral and rational height h(f_j)<=S_j=sum_(i<=j) ln d_i. Enabling one atom changes forest product by <=1/d_i (ancestors propagate by multiplication by sibling normalized values <=1). Therefore |f_N-f_j|<=N/d_(j+1) for j<N. All claims hold also for empty prefix (N=0).

## 3. Transfer-normalized protected approximate peeling
Let C=10^13, L_X=1+ln(4X+16), V=8. A f_j=G (A0 f_j) integer divisible by G>1 with gcd(G,b)=1, so A f_j != b^E. Thus S f_j-1 NEVER vanishes, including approximate truncations and partial enablements. Apply the previously used rational positive-base specialization of Matveev (three bases 2,5,g f_j; g=3/4 or313/160). Heights 1,2,V+S_j suffice since h(g)<7 and h(f_j)<=S_j. The absolute exponents are <4X+16. The coefficient 1.4*30^6*3^4.5*2<C, smaller dimensions covered by same constant. It follows
    |S f_j-1| > exp(-C L_X(V+S_j)).
By (1) and atomic tail, |S f_j-1| <= exp(-U/4)+3N/d_(j+1) if j<N; at j=N only first term. Stop if U/4<= C L_X(V+S_j)+ln 2. Otherwise ln d_(j+1)<ln(6N)+C L_X(V+S_j). Set Z_N=8+ln(6(N+1)), z_j=Z_N+S_j. Before stopping, z_(j+1)<=2 C L_X z_j. At final j=N stopping is forced by (1), even N=0. Consequently
    U <= 8 C L_X [8+ln(6(N+1))](2 C L_X)^N.                 (3)
Exact integer protection is unchanged from prior but the improved exponent parameter is L_X rather than ln E. This is a proof of (3) for arbitrary E, not only prime indices. Matveev is the sole external theorem used here.

## 4. Exception-free arbitrary-modulus defect and weighted neutral-charge inequality
For ANY integer modulus m>=2, define c_v=2^(h_v-1)5^w_v, D=#prefix rows c_v!=1 mod m. Let J=#prefix rows c_v!=1 as integer but c_v==1 mod m. Every prefix leaf and every nonmodal unary is among these D+J rows. Branch count <=leaf count, so M<=2(D+J). Define
    B_m=sum_(prefix nontrivial neutral rows) ln c_v.
Each summand >=ln(m+1), hence J<=floor(B_m/ln(m+1)). Set T=D+floor(B_m/ln(m+1)), integer. From (3) with N<=4T,
    U <= K_X(T):=8 C L_X [8+ln(6(4T+1))](2 C L_X)^(4T).    (4)
This requires NO exception set and holds for each modulus, with arbitrary repetitions of neutral coefficients, not just independent ones. If no neutral nontrivial coefficient occurs, T=D. All neutral mass is actual smooth row mass (h-1)ln2+w ln5, not a folded residue approximation.

For any m>=exp(256) with ln m<=E, choose U=ln m. Every retained c_v< m since c_v<=(p+1)/2<= (m+1)/2 <m. Thus J=0 and (4) bounds ln m<=K_X(D_m), where D_m counts modulo-m defects among actual labels <=m. This is **exception-free**, irrespective of the multiplicative orders of 2 or5 modulo m. Apply with m=a (binary) or m=e/4 (five), whether prime or composite. Both m<=E; small m<exp(256) has the stated trivial cap. In particular if D_m<=d (fixed), m<=exp(max(256,K_X(d)))=exp(O_d((1+ln X)^(4d+1))). For X unbounded and ln m>=X^alpha (fixed alpha>0), taking logs yields
    D_m >= (alpha/4-o(1)) ln X/ln ln X.                      (5)
Proof: if D_m>=ln X times a sufficiently large fixed constant the inequality immediate; else ln[8+ln(6(4D_m+1))]=O(ln ln ln X), ln(2CL_X)=ln ln X+O(1). No conditions on factorization of m. If X is fixed and m goes to infinity, (4) forces D_m->infinity. This is not an absolute bound unless the defects and X themselves are bounded.

Another unconditional use of (4): U=X (X>=256), any modulus m>=2. Then T >= (1/4-o(1))ln X/ln ln X as X->infinity. If total D=o(ln X/ln ln X) in this retained prefix, necessarily
    B_m >= (1/4-o(1)) ln(m+1) ln X/ln ln X.                 (6)
In five source B_m<=(Y-6)ln2+ln5 sum_neutral w; in binary B_m<=ln2 sum_neutral(h-1)+X ln5. Thus if ln m>=delta X and the defect count is little-o as above, either source must pay Omega_delta(X ln X/ln ln X) on its OWN base axis (five w or binary h-1) specifically at nontrivial neutral rows of the retained prefix. In particular excluding that amount of own-axis neutral mass would force many defects, even when small neutral coefficients exist. This lower bound does not contradict the actual own-axis budget, which may be as large as E.

## 5. Sharper prime-index count and tunable thresholds
For E=q or4q, q>=7 prime, X<=4q and L_X<=L_q=1+ln(16(q+1)). For 0<theta<1/3 fixed, take U=q^theta (q large so U>=256). If there is nontrivial neutral c<=exp(U), q divides 2^u5^w-1 with u,w<=ceil(2q^theta). For q<=Z, elementary prime divisor bound yields exceptional count O(Z^(3theta)); outside it, T=D and (4) gives
    D >= (theta/4-o(1)) ln q/ln ln q.                      (7)
At theta=1/4 this improves previous coefficient 1/24 to 1/16 with the same exceptional count, and the stronger dyadic count below slightly reduces the exception set.

Optimized threshold U=q^(1/3)/ln q, for q sufficiently large (e.g. q>=exp(60)); then U>=256, U<=E and increases in q. Put K_Z=ceil(2 Z^(1/3)/ln Z). For Z sufficiently large, all exception primes q>sqrt(Z), q<=Z divide some positive nonzero integer 2^u5^w-1 with u,w<=K_Z, u+w>0, so each such integer has <=2 K_Z ln 10/ln Z distinct prime divisors >sqrt(Z). Their total number is bounded by (K_Z+1)^2 times this. Add <=sqrt(Z) small primes and a finite initial interval. Hence
    #exceptions <=sqrt(Z)+2 ln(10) K_Z(K_Z+1)^2/ln Z+O(1)
                 =O(Z/(ln Z)^4).
Outside this explicit larger exceptional set (4) gives
    D >= (1/12-o(1)) ln q/ln ln q.                         (8)
This is a tradeoff, not a claim of stronger exception count than theta=1/4. For general theta, the same counting with q>sqrt(Z) gives O(sqrt(Z)+Z^(3theta)/ln Z). No theorem about distribution of actual solution indices is implied.

For fixed threshold d>=0 define U_d(q)=256+2 K_q(d), where K_q(d) uses L_q in place of L_X in (4). If q>=U_d(q), and prefix or total defects <=d, (4) implies some nontrivial neutral coefficient <=exp(U_d(q)), or contradiction. Thus every candidate prime index <=Z with <=d total defects either q<U_d(Z), or divides 2^u5^w-1 with u,w<=ceil(2U_d(Z)) and u+w>0. The same elementary count as prior gives
    O_d((1+ln Z)^(12d+3))
such indices, improving exponent 18d+3 to 12d+3. This is sparse but not necessarily finite.

## 6. Scope, references
- Prior exact source form, phase and forced defects https://github.com/miracleyacchi-lab/open-math-research/tree/190a3bc5969932168a92f3087f87f0138c048cbe/Erdos1052/Reports/odd-index-supply-phase-20261215
- Prior quantitative defect growth and omitted-tail proof https://github.com/miracleyacchi-lab/open-math-research/tree/33bb3cea34d4c89f8cac13ff88c05572f40bffbe/Erdos1052/Reports/odd-index-defect-growth-20261216
- Earlier arbitrary template prefix transfer complexity local joint_prefix_complexity/PROOF.md, explicit protected signed peeling local effective_critical/PROOF.md. The new two-atom merger preserves the smooth denominator protection; weighted charge and arbitrary index consequences combine this with the transfer-normalized bound.
- Matveev theorem, rational positive product form, Theorem 3 of Bravo-Herrera, Mathematica Bohemica 145 (2020), previously checked https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf
- Assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
All inequalities are necessary; no claim of an absolute unrestricted upper bound on X or exponent, elimination of prime-index exceptions, or full H2 proof. Neither Lean nor official submission. Exact finite arithmetic controls supplement, not replace, the proofs.
