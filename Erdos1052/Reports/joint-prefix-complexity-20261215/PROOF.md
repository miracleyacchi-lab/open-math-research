# Localized unrestricted-template transfer complexity on both source colors
2026-12-15 JST. New localization of prior unrestricted-template-transfer and global-prefix-cover. Even after discarding all labels above 2^X and the fixed source components, EACH remaining source prefix has an effective transfer bound in terms of its own minimum unrestricted-template complexity. Thus along X-unbounded solutions BOTH these small-label prefixes must have atom count >= (1-o(1)) ln X / ln ln X. Arbitrary repetitions, multipliers, total exponents, and omitted trees allowed. Not an unconditional X cap.

## 1. Identities and downward-closed truncation
Use the established assigned odd-a single-five stratum, with a,e>=1, unitary perfection
 (2^a+1)(5^e+1) prod_p(p+1)=2^(a+1)5^e prod_p p.
Ordinary p are distinct primes other than 2,5, with unique supply, row p+1=m_p prod(children), m_p=2^h 5^w, h>=1,w>=0. The two source forests are disjoint. For odd a, X=sum binary w, Y=sum five h, a=Y+sum binary h, e=X+sum five w, and 2^Y<5^X<2^(Y+1). As in global-prefix-cover, isolated binary 3 and complete five root 313 (chain 313,157,79) are fixed separate components in the assigned branch. Their abundances are 4/3 and 320/313. Remove these components; for the remaining complete forests write abundance F_i, and
 rho_2=(3/4)5^X/2^Y, rho_5=(313/160)2^Y/5^X,
 rho_i=(1+beta_i^(-E_i)) F_i, (beta_i,E_i)=(2,a),(5,e).
Both rho_i<2 and beta_i^(-E_i)<=2*5^(-X). Removal of the fixed components is inherited from the previous branch reduction, not a new assertion for all single-five UPNs.

For X>=256 put B=2^X. In each remaining color keep all vertices p<=B. Every descendant is smaller, so these are complete subtrees, with roots not necessarily actual source roots. Write abundance F_i(B), normalized product f_i(B)=1/F_i(B). The following tail argument permits completely arbitrary actual omitted forests.

## 2. Uniform tail with no row bound
Let r be the number of prefix maximal components. Each contains at least one distinct true leaf p=2^h 5^w-1<=B. Since 2^h 5^w<=B+1<2^(X+1), both h,w<=X; hence r<=X(X+1).
Partition omitted vertices into disjoint increasing paths by selecting one omitted child whenever available. Each path starts at a vertex with no omitted child. A start with a prefix child consumes a distinct prefix root by unique supply, so there are at most r such paths. Otherwise it is a true smooth leaf p>B. Every step on a path is q>=2p-1. Writing u=p-1, successive u grow by at least a factor 2. Along any path starting p,
 prod(1+1/p_j) <= (p+1)/(p-1).
Indeed (1+1/p) = (1+2/(p-1))/(1+2/(2(p-1))) and telescoping the geometric comparison yields the bound (equivalently, the worst path has p_j=2^j(p-1)+1). Therefore its log abundance <=2/(p-1). For a smooth leaf with q=2^h5^w>B+1, 2/(q-2)<=4/q. Put t=floor(log_5(B+1))<=X. For each 0<=w<=t, summing 1/q over h>=1 with q>B+1 gives <2/(B+1); for w>t the sum over h,w is <5/[4(B+1)]. Thus
 ln(F_i/F_i(B)) <= 2r/(B-1) + [8(t+1)+5]/(B+1)
                  <=20(X+2)^2/2^X.
Consequently
 0<rho_i f_i(B)-1 <=100(X+2)^2/2^X <= exp(-X/4).            (1)
For the middle inequality use ln(rho_i f_i(B))<=2*5^(-X)+20(X+2)^2/2^X<=21(X+2)^2/2^X<1, then exp(u)-1<=2u. Last inequality follows from 100(X+2)^2<=2^(X/2) for X>=256 (base case and increasing ratio), ln2>1/2. This step is independent of ALL omitted multipliers, row counts, exponents, and prefix-compression choices.

## 3. Atom decomposition on either small-label prefix
Choose ANY representation of this finite prefix by base rows (including every leaf and branch) and disjoint contiguous unary blocks consisting of k>=1 copies of an arbitrary t>=1 multiplier template m_1,...,m_t. Define K=#base+sum t. Products D refer only to the complete descendant subtree inside the prefix. At a base row normalized root value is product(child normalized values)-1/D. For a block, D0 is lower subtree product, M_j=prod_{i<=j}m_i, M=M_t, D1=D0*M^k. The block subtracts sum_{j=1}^t M/[D0 M_j(M-1)]*(1-M^(-k)) from its lower normalized value.
For j<t use the signed subtraction
 1/(D0 M_j)+1/[D0 M_j(M-1)]-1/[D0 M^(k-1) M_j(M-1)];
for j=t use
 1/[D0(M-1)]-1/[D1(M-1)].
Exactly N=#base+sum(3t-1)<=3K signed reciprocal atoms. This is the same unrestricted template identity as the preceding global result, now on the small-label prefix. Sort all denominators d_1<=...<=d_N, negative normalized corrections before positive at ties. Let f_l be the product using the first l atoms only; f_0=1, f_N=f_i(B).
At each block the local partial sum is nonpositive since the positive terms are restored after their paired negatives. Its magnitude is <=1/D0: the sum of all negative reciprocals equals the infinite repeat correction and multipliers >=2 bound it geometrically. Thus the partially restored unnormalized value is >=M^k(P0_partial-1)>=2 by induction. At a base row the partially restored unnormalized value is m prod P_child minus 0 or 1, >=2 (all leaf multipliers >=4). Hence all normalized values lie in (0,1]. Each atom changes the forest product by <=1/d, by propagation through factors <=1; every monomial uses each denominator at most once. With S_l=sum_{j<=l}ln d_j,
 0<f_l<=1, h(f_l)<=S_l, |f_N-f_l|<=N/d_{l+1} for l<N.      (2)
Empty prefix allowed: N=0, f_0=1, S_0=0.

## 4. Transfer peeling with arbitrary template parity
Write rho_i=g 2^b 5^v, (g,b,v)=(3,-Y-2,X) or (313,Y-5,-X-1). All absolute exponents <4X+4. V=6>ln313; C=10^12, L=1+ln(4X+4).
If Lambda_l=rho_i f_l-1 is nonzero, Matveev's positive rational specialization (degree 1, <=3 bases 2,5,g f_l, heights 1,2,V+S_l) gives
 |Lambda_l|>exp(-CL(V+S_l)).                              (3)
The constant 1.4*30^6*3^4.5*2<C. If Lambda_l=0, the reduced rational f_l is 2^(Y+2)/(3*5^X) or 5^(X+1)/(313*2^(Y-5)). For X>=256 both denominators exceed 5^X (second since 2^Y>5^X/2 and 313/64>1). Thus S_l>=X ln5. No coprimality of M-1 with 3 or 313 is required.
By (1),(2),
 |Lambda_l|<=exp(-X/4)+2N/d_{l+1} for l<N.
Stop as soon as X/4<=CL(V+S_l)+ln2; every zero prefix stops. If not stopped, (3) implies ln d_{l+1}<CL(V+S_l)+ln(4N). Set Z=6+ln(4 max(1,N)) and z_l=Z+S_l; then z_{l+1}<=2CL z_l. At l=N stopping is compulsory by (1),(3). Thus
 X<=8CL Z(2CL)^N=4Z(2CL)^(N+1).                         (4)
In particular an explicit localized complexity cap follows with r0=N+1, T=ln X. Since L<=4+T<=4r0 exp(T/(4r0)), (4) gives X^(3/4)<=4Z(8Cr0)^r0. Rounding upwards using Z<=8 max(1,N) gives
 X < [32 max(1,N) (8*10^12*(N+1))^(N+1)]^2.              (5)
For X<256 the same displayed bound is automatic. For each color, (5) applies even when the actual full forest has arbitrarily many additional vertices above 2^X. Taking the minimum of the two color caps is valid.

## 5. Asymptotic localization and disjointness
Let N_2(X),N_5(X) be the minimum atom counts of the respective prefixes over arbitrary template representations, K_2(X),K_5(X) the minimum complexities. Equation (4) applies to all such representations. For N<=ln X, Z=O(ln ln X); taking logarithms in (4) yields
 N+1 >= [ln X-ln(4Z)]/ln(2CL).
For N>ln X the asymptotic bound is automatic. Therefore separately
 N_i(X)>=(1-o(1)) ln X/ln ln X,
 K_i(X)>=(1/3-o(1)) ln X/ln ln X.
Since the two colors share no ordinary prime, the aggregate minimum complexities obey K_2+K_5 >=(2/3-o(1)) ln X/ln ln X. For the special representation compressing maximal unary multiplier-2 stretches, the base rows are precisely leaves, branching vertices and unary vertices with multiplier !=2, so EACH color has at least (1/3-o(1)) ln X/ln ln X such critical vertices below 2^X. Unrestricted template compression gives the stronger necessary obstruction: even arbitrary repeated mixed patterns cannot keep either prefix complexity bounded.
This is a localization of the prior global peeling result, not a proof of uniformly bounded prefix complexity. Neither upper bounds on K_i(X) of smaller order nor any X-independent numerical cap on X,a,e have been established. No Lean proof, H2 closure, or novelty priority claim.

Sources:
- Official H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Prior unrestricted-template-transfer, global-prefix-cover (local PROOF.md files; existing research ledger).
- Product form of Matveev: Bravo-Herrera, Theorem 3, https://www.dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf (live checked).
- check.py exact rational finite arithmetic controls; not the proof of universal boundedness.
