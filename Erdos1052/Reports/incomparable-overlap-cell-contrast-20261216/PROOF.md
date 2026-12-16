# Arbitrary-pair divisor-cell overlap contrast (2026-12-16 JST)

M: paper derivation. C: synthetic exact arithmetic regressions, not proof by testing. O: original H2 and both children still open. Continue comparable-divisor-cell-transfer-20261216 and earlier charge-cancelled-overlap, common-core-defect, overlap-compactness. No comparability, bounded exponent, fixed transfer, bound on support size, or bound on root/leaf counts assumed in theorem 1.

## 1. Exact setting and cell graph
For two actual single-five even UPNs indexed by i=+,-, write
  (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p
with distinct ordinary primes P outside 2,5, e>=2. Unique supply of each ordinary prime follows from its valuation one on the right. Intrinsic ordinary descendants obtained by factoring p+1 are strictly smaller than p, and trees from different source roots are disjoint within a solution. Let F(A)=prod_(p in A)(1+1/p). For b=2 or5 let f_i=a_i or e_i and q=7-b. The exact normalized source values are
  T2=(1+2^-a)F(D2)=5^X/2^Y,
  T5=(1+5^-e)F(D5)=2^(Y+1)/5^X,
  X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1).
Both values strictly between 1 and 2, so Y=floor(X log_2 5), X<=e, Y<=a.

If v2(f_+)=v2(f_-), take g=gcd(f_+,f_-) and M_i=f_i/g, odd and coprime. Remove the common factor b^g+1 and its intrinsic complete ordinary forest, identical at both ends (ordinary supplier uniqueness). For each divisor h>1 of M_i use the cell C_(i,h)=Phi_(2h)(b^g), of degree-normalization d_(i,h)=g phi(h). Otherwise choose separately g_i=2^v2(f_i), M_i=f_i/g_i, and retain ALL divisors h of M_i including 1; same definitions with g_i. In the common-core case put g_i=g. Every cell C>1; factors need not be pairwise coprime at special primes, but each ordinary prime root occurs in exactly one cell of its endpoint. Let P_v denote the complete ordinary forest of the roots of cell v. Thus all residual ordinary vertices split into disjoint cell forests. Set
  m_v=g_i h/rad(h), epsilon_v=(4/3)b^(-m_v).
By divisor inversion of b^(g_i h)+1, with x=b^(-m_v),
  C_v/b^d_v=prod_(j|rad(h))(1+x^j)^mu(rad(h)/j),
  |log(C_v/b^d_v)|<=x/(1-x^2)<=epsilon_v.
This includes h=1. By exact ordinary cancellation,
  R_v=C_v F(P_v)/b^d_v=b^z_v q^c_v,
  c_v=v_q(C_v)+sum_(p in P_v)v_q(p+1)>=0,
  z_v=v_b(C_v)+sum_(p in P_v)v_b(p+1)-d_v.
All z_v are integers, possibly negative. Build bipartite graph on cells of the two endpoints, joining opposite vertices iff their ordinary forests share a prime. Any shared p has a shared intrinsic leaf descendant (in particular if p itself is a leaf). Distinct edges have distinct such leaves, since cells at each endpoint are disjoint. For each connected component G put P_G^i=union_(v of side i in G)P_v, and define
  R_G=prod_+ R_v/prod_- R_v = b^z_G q^c_G,
  c_G=sum_+ v_q(C_v)-sum_- v_q(C_v)
       +sum_(P_G^+ minus P_G^-)v_q(p+1)
       -sum_(P_G^- minus P_G^+)v_q(p+1).
Let E_G=sum_(p in symmetric difference P_G^+,P_G^-) log(1+1/p),
  u_G=E_G+sum_(v in G)epsilon_v.
Then |log R_G|<=u_G, by cancelling all shared ordinary factors before estimating the signed abundance. The sum of E_G is exactly the log-edit mass of the full coloured forest pair (the removed common core cancels), because each shared prime is in the same component. Sum_G c_G=Delta X for b=2 and Delta Y for b=5 (the direct v2 of 5^e+1 is always 1, and cancels). Also prod_G R_G=T_b^+/T_b^- (removed factors and their normalizations cancel).

## 2. Quantified local contrast
When 0<u_G<ln2, c_G=0 implies z_G=0. Otherwise, if R_G!=1, let v=|c_G|>=1. Exponents z_G,c_G have opposite signs, and |z_G|<=4v (from |z_G ln b+c_G ln q|<=u_G). The positive rational number min(R_G,1/R_G) differs from 1 by at least q^(-v) exp(-u_G), since its larger numerator/denominator is <=q^v exp(u_G). Its difference is at most u_G. Thus
  |c_G| >= L_q(u_G)=max(1,(-ln u_G-u_G)/ln q,u_G^(-1/K)/(4 exp(1))),
  K=10^9.
The last term uses Matveev in Q, in Bugeaud-Mignotte-Siksek theorem 9.4: the lower bound exp(-K(1+ln(4v))) for the nonzero difference is valid since K exceeds 1.4*30^5*2^(4.5)*ln2*ln5. If u_G=0 then R_G=1 trivially. L_q decreases on (0,ln2). This is signed *contrast*, not a lower bound for the signed total Delta X without controlling cancellation. Unconditionally,
  sum_G |c_G| <= sum_(p in D_b^+ symmetric difference D_b^-)v_q(p+1)
                  +sum_residual_cells v_q(C_v)
              <= K_b^++K_b^-,
where K_2^i=X_i, K_5^i=Y_i+1. Sharper local charge cap:
  |c_G| ln q <= max_i [sum_(v in G side i)d_v ln b
                                  +sum_(v in G side i)epsilon_v+ln F(P_G^i)].
Indeed positive and negative gross charges each satisfy the corresponding inequality by exact cancellation; their difference is bounded by their maximum. Thus any component whose cap is <L_q(u_G) ln q is neutral. This is a local forced-neutrality rule without nesting.

## 3. Isolated cells and forced overlap
Let Lcap be number of common intrinsic leaves in residual forests. Number of edges <=Lcap, and at most 2 Lcap vertices are nonisolated. Every isolated five cell is nonneutral: C>1 is coprime to 5, so either its direct 2 charge or an ordinary root's 2 charge is positive. For binary isolated neutral cells, if m>=3, the pure-neutral-cell argument in comparable-divisor-cell-transfer-20261216 applies unchanged to each cell: it must contain the Mersenne leaf 2^(m+1)-1 and m must be even. For completeness, for x=2^-m the leading Mobius sign must be negative and
  x-x^2/2-x^3/(1-x^2)<=ln F(P_v)<x.
Then p>2^m-1 throughout, and every leaf is Mersenne with prime exponent >=m+1. If exponent m+1 is absent, all leaf exponents are odd and >=m+2. The path-cover bound sum_{j=m+2,m+4,...}2/(2^j-2)<=(2/3)x/(1-x/2)<=32x/45 contradicts the lower band (>0.9x).
Across isolated cells of BOTH ends the required leaves are distinct (an opposite-side shared label would create an edge). Therefore at most one neutral isolated cell per possible even m>=3. In same-dyadic case g>=3, if g odd then none; if g even then the set of possible m is g times the union of the defect sets {h/rad(h):h|M_i,h>1}. The defect sets intersect only possibly at 1 by coprimality. Define P=number of distinct possible even m>=3 plus number of cells with m<3 (safe exceptions) for b=2, and P=0 for b=5. If total vertices N, at least max(0,N-2 Lcap-P) isolated cells must be nonneutral. If all their u_G<=eta<ln2 then
  sum_G |c_G| >= max(0,N-2 Lcap-P) L_q(eta).
For comparable endpoints with common base forest the graph loses one side; this recovers the divisor-cell logic. For incomparable endpoints it explicitly accounts for shared leaves and signed charge.

## 3a. Every same-dyadic component has an exclusive ordinary root

In the same-dyadic case, after removing b^g+1, the two residual source quotients have no common ordinary prime factor: gcd(b^f_++1,b^f_-+1)=b^g+1 since the quotients of exponents by g are odd and coprime: a Bezout combination of the two odd quotients equal to 1 has odd sum of coefficients, and b is invertible modulo the gcd. Hence b^g is -1 modulo the gcd. Any ordinary prime in the gcd factor already has its unique supplier there, so cannot also occur in either residual quotient. Every residual cell has an ordinary root. For b=5 this follows from C>1, C odd, 5 coprime to C. For b=2 the only alternative would be a pure power of 5. If 2^g is not -1 mod 5 then no odd d can make 2^(gd)=-1 mod 5 (the possible orders are 1,2,4); if it is -1 mod 5, LTE gives v5(2^(gd)+1)=v5(2^g+1)+v5(d). Mobius inversion gives v5(C)=1 for h a positive power of 5, zero otherwise for h>1. In the former case 2^g>=4, and C=(y^5+1)/(y+1)>5 for y=2^(g h/5)>=4. Thus in neither case can C be a pure power of 5.

Each nonempty component G consequently contains at least one ordinary label. Its largest label pmax must be a root in every cell containing it, since an ordinary parent in that cell would be larger. As the residual root sets across endpoints are disjoint, pmax is exclusive, and E_G>=ln(1+1/pmax)>0. In particular, for any number of components, every component contributes a distinct exclusive root label (not just a leaf); a graph of complete shared cell forests cannot occur. If the complete coloured prefixes through T agree, the exclusive roots must exceed T. The bound is in terms of the variable root label and does not bound transfer.

## 4. Cutoff graph and uniform edit-tail bound
One can instead join cells sharing a label <=T, T>=3. All shared small labels then cancel inside components, but shared large labels may reside in different components and contribute twice to the summed E_G. The local formula in section 1 and signed contrast in section 2 are unchanged. If the two original coloured prefixes through T agree, all surviving terms in every E_G have p>T. Uniformly for each endpoint:
  sum_(p>T)1/p <= U(T)
  U(T)=2 H(W+1)/(T-1)+4(2(W+1)+5/4)/(T+1),
  H=floor(log_2(T+1)), W=floor(log_5(T+1)).
Proof: partition intrinsic forests into ascending paths by selecting one child at each internal vertex. Each starts at a distinct leaf l=2^h5^w-1, h>=1,w>=0. Along path p'-1>=2(p-1). At most H(W+1) leaves <=T; their high suffix reciprocal sums <=2/(T-1). For leaves >T the full sum <=4/(l+1). For w<=W the sum of 2^-h5^-w over h>=1 with 2^h5^w>T+1 is <=2/(T+1) for each w. Remaining w>W contribute <=5^(-W-1)*5/4<5/(4(T+1)). This proves the claimed bound. Consequently sum_G E_G<=2U(T), independent of either transfer. One must additionally control the cyclotomic errors, or use the following elementary rigidity; no automatic bound on foreign valuations follows from small edit abundance.

## 5. Mixed neutral component: coefficient rigidity
Same dyadic case, x=b^-g. For any component G with s=number of its cells, normalize signed cyclotomic product:
  log f_G=sum_(d>=1) k_d log(1+x^d),
  k_d=sum_(v=(i,h) in G,d|h) sign(i) mu(h/d).
This identity follows from ordinary Mobius inversion; sum finite and |k_d|<=s. If x<=1/(8s), and d0 is the least d with k_d!=0, the leading term has abs >=x^d0 (1-x^d0/2) and tail abs <=s*x^(d0+1)/(1-x). Therefore |log f_G|>=x^d0/2. For neutral G, cancellation gives |log f_G|<=E_G, so
  E_G < x^D/2 and x<=1/(8s) imply k_1=...=k_D=0.
For h>1 maximal under divisibility within its own side in G, coefficient k_h=sign(i): the opposite side cannot contain a multiple of h because gcd(M_+,M_-)=1. Hence any such h<=D precludes neutrality under the two displayed hypotheses. Every cell h<=D in a neutral component must have a proper same-side multiple of h within G with index >D (take a maximal multiple). In particular the overlap graph must connect it to a larger cell, necessarily via opposite-side shared labels. This is a signed rigidity constraint even when neither exponent divides the other. It uses no fixed support-size prior bound, but its numerical threshold depends on s. It does not forbid large neutral components.

## 6. Scope and remaining obstruction
New theorems 1-5 apply to arbitrary pairs of actual solutions, including unequal dyadic valuations for 1-4. No restriction to equal X, t=1 quotient, or finite parameter search. Unconditional lower bound on total absolute contrast is not an absolute upper bound on X: neither Lcap, number of cells, nor exclusive high prime valuations have uniform bounds, and signed c_G cancel in the total. Small edit mass does not bound v_q(p+1): high labels may carry large valuation. In particular, even if contrasts become large, this is consistent with X_i tending to infinity. Sections 4-5 cannot supply a uniform cutoff T or force all components to be neutral in every actual solution. H2 remains open and no proof-completion percentage is claimed.

Sources: exact target https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; prior comparable-divisor-cell-transfer-20261216/PROOF.md, charge-cancelled-overlap-20261206, common-core-defect-20261206, overlap-compactness-20261209, exact-target-prefix-20261215. Bugeaud-Mignotte-Siksek Ann. Math. 163 (2006), Thm 9.4 https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf ; Subbarao-Warren 1966 DOI 10.4153/CMB-1966-018-4; Graham 1989 https://www.fq.math.ca/Scanned/27-4/graham.pdf ; Maciejewski bounded-box arXiv:2605.20475. Targeted review of prior research and recent reports, not exhaustive independent reproof or claim of worldwide novelty. No Lean verification, official submission or assignment changes.
