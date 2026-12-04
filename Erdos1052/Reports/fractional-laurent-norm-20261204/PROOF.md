# Erdős 1052 — fractional Laurent norm without a quadratic denominator penalty

2026-12-04 JST. M: elementary mathematical derivation; C: exact executed regressions; P: Lean arithmetic candidates; O: original H2 open.

## 1. Scope and provenance

Exact unchanged target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Read saved exact statement blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, starting shared ledger 06a988c4bcdef93ca9dbeeec01bb2b365495d77f, LEDGER_SOURCE, RESEARCH_WORKFLOW, VERIFICATION and active imports. Compared order-weighted-resultants, modular-run-compression, distinct-level-compression, root-local-compression, cumulative-charge-frontier, lattice-norm, support-antichain (exact proof blob 8e9af005b6cfb4d0af46c1373075769100280f10), recurrent-path and related source budgets. Reviewed all recent section headings and targeted prior results, not every archival file line by line. Public problem https://www.erdosproblems.com/1052 and Formal Conjectures original statement still list the problem open. Graham's squarefree odd-part theorem (1989, https://www.fq.math.ca/Scanned/27-4/graham.pdf) does not cover the present repeated 5. No literature-wide priority claim.

Use exact balance E:
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
with ordinary distinct primes P excluding 2,5. Unique ordinary supply gives disjoint complete decreasing forests D2,D5. Set c=v5(2^a+1), X=c+sum_D2 v5(p+1), Y=sum_D5 v2(p+1). Cancellation gives Y=floor(log2(5^X)), 2X<=Y<3X, 1<=X<=e, sum_D2 v2(p+1)=a-Y, sum_D5 v5(p+1)=e-X; both forest products F(A)=prod_(p in A)(1+1/p) are <2. The ordinary root product in D5 is (5^e+1)/2; in D2 it is (2^a+1)/5^c. The inherited H2 bound is c<=2. No absolute bound on X, a, e, levels, width, root count or complexity is assumed.

## 2. Fractional Laurent norm at ANY denominator

Let beta=2 or 5, gamma=7-beta. For one complete ordinary prime tree with root p|beta^n+1 (n>=1), write p_v+1=beta^h_v gamma^w_v prod_children p_c. Take arbitrary integer q>=1 and arbitrary integer j_v>=0. Define
  f_v(Z)=beta^h_v gamma^w_v Z^(-j_v) prod_children f_c(Z)-1.
Then f_v(1)=p_v. Put J=sum j_v. Optional: choose marks containing all j_v>0; collapse every subtree with no mark to its actual constant ordinary label, so the active tree is the ancestor closure of marks. If there are no marks, just use the actual root value as constant. Let I be the number of ancestor-closed ideals (including empty) of the active tree. The Laurent expansion has one signed term per ideal, including its selected inactive child constants; these are ordinary primes, hence beta-adic units. Write H_I,J_I for the active own-height and j sums in an ideal, and put
  m=min_I (q H_I-n J_I),
  S=sum_active max(0,q h_v-n j_v).
The uncollapsed choice is always allowed; I<=2^N with N total vertices. Along a leaf-path partition of the active tree with lengths l_i, I<=prod_i(l_i+1). These bounds include I=1 for the empty active tree.

The integer polynomial P(Z)=Z^J f_root(Z) has P(1)=p. Let T(Z)=Z^q+beta^n and D=Res(T,P), equivalently determinant of multiplication by P in the basis 1,Z,...,Z^(q-1) of Q[Z]/(T). Since T is monic, D is integer. Evaluation at Z=1 modulo p defines a nonzero linear functional on the quotient over F_p; multiplication by P maps to zero under it. Hence p divides D. The same argument holds for composite labels modulo a prime divisor, but applications here use actual primes.

**Valuation bound.** For a term of P contributed by ideal I and multiplied by column Z^i, reduction modulo T produces a row Z^r, r=(i+J-J_I) mod q, with beta-adic coefficient valuation
  H_I+n floor((i+J-J_I)/q).
This follows because every other coefficient factor is a beta-unit. Adding the row-column weight n(r-i)/q yields H_I+n(J-J_I)/q, at least (nJ+m)/q. In every determinant term the row-column weights cancel, so
  beta^(nJ+m) | D.
The integer nJ+m is nonnegative: H_I>=0 and J_I<=J. If the minimum ideal is unique, its monomial acts by a scalar times a signed permutation of the basis, and has a determinant term of exactly that valuation. Every other contribution to the determinant expansion has strictly larger integral valuation. Consequently D is nonzero and v_beta(D)=nJ+m in this case. This uses neither degree bounds nor positive real roots nor prime-value polynomial irreducibility.

**Nonvanishing for beta=5 WITHOUT a height condition:** all w_v=v2(p_v+1)>=1. Thus every active node's Laurent polynomial is -1 modulo 2. P is congruent to Z^J modulo 2 (including constant odd roots), while T is Z^q+1 modulo 2; multiplication by Z is invertible in this quotient. Therefore D is odd, in particular nonzero. There may be extra factors of 5 in D; the lower valuation bound alone is sufficient.

**Binary nonvanishing criterion:** if beta=2 and total h over the whole tree is <n/gcd(n,q), the minimum ideal is unique. At any active node compare empty ideal weight 0 with rooted minimum weight qh_v-nj_v plus the independently minimized child weights. A tie would give qH=nJ' for a nonempty ideal, with 1<=H<=sum_tree h<n/gcd(n,q), impossible by divisibility. Induction gives uniqueness. More generally it suffices that no nonempty ideal in any active subtree has H divisible by n/gcd(n,q), or simply that the minimum at the root is unique (testable by the recurrence). No such condition is assumed automatically for unrestricted composite n.

Optional exact tied-minimum criterion for beta=2: let g=gcd(n,q), n0=n/g, q0=q/g and fix a minimizing ideal I0. For other minimizing ideals, J_I-J_I0=q0 t_I and H_I-H_I0=n0 t_I. In F2[Y]/(Y^g-1) put L=sum_min Y^(t_I mod g). If gcd(L,Y^g-1)=1, the same exact valuation and nonvanishing follow. Indeed in the algebraic closure of Q2 at each root alpha of T, v2(alpha)=n/q. Divide P(alpha) by the reference minimizing monomial's beta power and alpha power. The other minimum terms reduce to L(u), where u is the residue of 2^n0 alpha^(-q0), u^g=1; odd signed coefficients reduce to 1. All higher-weight terms have strictly positive valuation. Thus the normalized value is a unit for every alpha. Multiply over all q roots to recover nJ+m. Failure of this sufficient criterion is NOT proof of a zero resultant; the audit contains genuine zero resultants from small actual local binary closures, so unconditional binary nonvanishing cannot simply be asserted.

**Archimedean norm.** Every complex root alpha of T has |alpha|=beta^(n/q). An ideal term of f has magnitude at most beta^((qH_I-nJ_I)/q+H_inactive) gamma^W, where H_inactive sums h over all collapsed inactive vertices and W sums all w. To justify the bound for inactive constants, exact tree cancellation gives ordinary subtree root < beta^(sum h) gamma^(sum w); disjoint inactive subtrees are included at most once per term. Every active weight <=S. Hence
 |D|=prod_alpha |P(alpha)| <= beta^(nJ+S+q H_inactive) gamma^(qW) I^q.
When D!=0, p is coprime to beta and divides D/beta^(nJ+m). Since S-m<=sum_active |qh_v-nj_v|, we conclude
 **log_beta p <= sum_all |q h_v-n j_v| + q[W log_beta gamma + log_beta I].**       (L)
This is an exact fractional-scale estimate. No choice of an integer scale, no balanced remainder, and no additional O(q^2) term. It applies to ANY q and j in the five-source case, and the proved sufficient nonvanishing conditions in the binary case. A constant collapsed tree obeys (L) directly by cancellation. For beta=5, W=sum dyadic valuations>=N and I<=2^N, so 2^W I<=4^W<5^W for nonempty trees. Thus
 **log_5 p <= sum |q h_v-nj_v| + q W.**                                     (F)
Here h denotes own FIVE-adic exponents and W denotes cross DYADIC charge. No level-count or multiplicity hypothesis in (F).

## 3. Independent simultaneous compression, linear denominator cost

Any collection of disjoint actual trees rooted in beta^n+1. Mark vertices arbitrarily. K_i marks in tree i, K=sum K_i, k=max number of DISTINCT marked h values in any one tree (mark only positive own h; zero h has j=0). Let A_i=sum unmarked h, B_i=A_i+W_i log_beta gamma+log_beta I_i, B=sum B_i. May replace B by any explicit upper bound, e.g. ceil log_2 I_i and 3W_i in base2, A_i+W_i in base5. Take integer Q>=2, M=Q^k. By partitioning the unit cube into Q^k boxes, each tree independently admits q_i between 1 and Q^(local distinct count), j nearest with |q_i h/n-j|<1/Q for every marked level. With no marks q_i=1. Unmarked j=0. Thus for each tree satisfying nonvanishing,
  log_beta p_i <= q_i B_i + K_i n/Q.
Summing:
 **log_beta prod p_i <= M B + Kn/Q.**                                      (G)
There is no Q^(2k) overhead. In particular if mass>=n/(2t), t integer>=1, Q=4t max(1,K), then **n<=4t M B**. Choose B>=1 for nonempty trees if an integral convenient bound is needed.

For beta=5 this holds unconditionally as an inequality on actual parameters; for beta=2 use the nonvanishing criterion per root. If n is prime and sum_tree h<n for every root, either n<=4tMB already, or q_i<=M<n and hence gcd(n,q_i)=1, so the bound follows. The same holds if every prime divisor of n exceeds M; or if each tree's own-height sum is <n/M (then n/gcd(n,q_i)>=n/M). In odd-e H2 with a=2s, s prime>=7, the prior positive-charge lemma in support-antichain section 2 gives W_+,W_->0 for the two signed halves. Their f_±=1±2^(-(s-1)/2)+2^-s and F<3/2 imply f_± F<2; 2^(H_±-s)5^W_±=f_± F forces H_±<s. Hence if a>4tMB, q_i<s and gcd(a,q_i)<=2, every root meets the height condition. The bound applies to either actual signed half alone with t chosen for its mass, or the full D2 with t=1 for a>=14 (root mass>a-5). For odd a prime with exact E, sum_D2 h=a-Y<a and full mass>a-5, use t=1 when a>=10. Other binary cases have genuine possible ties and are not claimed universally nonzero.

For a fixed k and actual marks K=O(n^delta), B=O(n^theta), the new cap rules out escape when k delta+theta<1 in the above arithmetic branches, with no extra condition 2k delta<1. This is a strict improvement in some growing-mark regimes, not an established bound on K,B in actual general solutions.

## 4. All five-source exponents: improved polynomial cap in distinct levels

Use (F) on D5 with all positive own charges w marked. Let K=#positive-w vertices, l=max distinct positive w values in any single root tree. Then K<=Y, B<=Y. If K=0, e=X. If K>0 take Q=K+ceil(K/l), M=Q^l. Since root mass log_5((5^e+1)/2)>e-1 and G holds for all q, e(1-K/Q)<MY+1. Therefore
 **e<(l+1)(Y [K+ceil(K/l)]^l+1).**                                         (A)
For fixed l, e=O_l(X^(l+1)), regardless of the number of roots, repeated levels, depth, branching or e parity. Earlier general distinct-level compression had exponent 2l in X; for l>=2 the new power l+1 is smaller. Prior exact-order gcd estimates are better for some single-level or bounded-normalized-average cases; take the minimum. Not an assertion that l is uniformly bounded.

For any l0>=1 and eta in (0,1) rational, choose integer Q>=max(2,2Y/eta). Apply G only to trees with <=l0 distinct levels, B<=Y, K<=Y. If e>=2Y Q^l0/eta, their total log_5 root mass <=eta e. Complement mass > (1-eta)e-1. As log_5 p_i = W_i + c5 H_i - log_5 F_i with c5=log_5 2 and c5 Y<X, complement own-five-charge > (1-eta)e-1-X. This forces high-level concentration for relative regimes e/X^(l0+1) large. It does not imply such relative growth must occur.

## 5. Stronger bound using multiplicities BELOW each tree's maximum

This further removes the maximum-level occurrence count from the exponential base. Let one five-source root p have own charge W=sum w_v>0, cross charge H=sum h_v>=1, m=max w_v<=W<=n, n=e (or n=d=ord_p(5)/2 for a true root, since p|(5^d+1)/2, F(tree)<2 and H>=1 imply W<d). Let k=#positive w<=H, l=#distinct positive w, K'=number of positive w strictly below m. If K'>0, choose Q=ceil(8n K'/W); approximate q0 w/m simultaneously for the l-1 distinct smaller positive values by integers j within 1/Q, q0<=Q^(l-1), using j=q0 for maxima and j=0 for zero values. If K'=0, q0=1 and all positive j=1. Now let q be a nearest integer to n q0/m. Since n q0/m>=1, q>=1 and q<=3n q0/(2m). The weighted errors satisfy
 sum |q w_v-n j_v| <= W/2 + n K'/Q <=5W/8
(with zero extra term if K'=0). Apply (F) at this q, without any coprimality condition. Exact cancellation gives log_5 p = W+c5 H-log_5 F > W-c5, where c5<1/2. Thus 3W/8 < qH+c5 <= (3/2)qH. In particular W<4qH, and
 **m W<6n q0 H,  W^2<6n q0 H^2.**                                         (B)
The second inequality uses W<=k m<=H m. Unlike integer-scale anchor compression, the factor q0 appears to the FIRST power.

Globally let K' be sum of the below-maximum positive occurrence counts, l the maximum local distinct count. If e>=2X, total W_i=e-X>=e/2. Discard trees with K'_i>0 and W_i<e K'_i/(4K') (if K'=0 discard none). Their total own charge is <e/4 when nonempty; retained charged trees have charge >=e/4. For each retained tree use n=d_i=ord_(p_i)(5)/2<=e (or n=e), so Q_i<=32 K' whenever K'_i>0. Hence q0<=M0=(32 max(1,K'))^(l-1), with M0=1 when l=1. By B,
  e/4 <= sum_retained W_i < sqrt(6 M0) sum_retained H_i sqrt(d_i).
Consequently
 **e^2<96 M0 (sum_retained H_i sqrt(d_i))^2**,
 **e<96 Y^2 [32 max(1,K')]^(l-1).**                                      (C)
If e<2X, the latter bound is automatic for K>0, Y>=2X. If K=0 use e=X. This improves the earlier anchor-based cap [92Y(256 max(1,K'))^(l-1)]^2 in its exponent on K'. It permits arbitrary multiplicity of each tree's maximum, and growing K' and l subject only to the explicit actual budget. There is no asserted global upper bound on K' or l. For single-level roots the earlier order-weighted sharper constant remains available.

## 6. Exact execution and limits

- audit.mjs (commit e54ce64ee918f785c820fabc3a6fa7e634e5442a, blob 2aae8b109736282206d16bdec1028c988bae25fc) and verification.json (commit b09da7f82d49553972b73378930845c9544f1224, blob 2e6f258ac4a3db311814899e0051c94374b4cdeb): two identical executed outputs, 661 synthetic trees, 545 unique-minimum and 41 nonunique-leading-criterion cases among 725 tests, 139 failed sufficient criteria including 9 zero determinants from actual local binary closures, 2175 independent modular determinant comparisons, 6 actual local binary closures, 53 actual root-divisibility tests with successful nonvanishing criterion (of 64 actual root/denominator tests), 3000 nearest and 3000 budget controls.
- five_audit.mjs (commit d12e6b9e7cef1c64d4b9039a6c3f3a1a9aab0c3a, blob 18fcaf5ad6a104499eb5a57e794ee5c7ed6fab9c), five_verification.json (commit 3d2480a82b89254ef2e1d7d1375bb23c06d5458e, blob 8809adb37f95bc09a37b3f756024c50a1bfd43f2): two identical executed outputs, 600 synthetic and 24 actual-root controls from 3 local five-source closures, 388 zero-own-charge nodes counted with repeats, all 624 determinants odd; 608 exactly at valuation lower bound, 16 with additional five-adic divisibility. 500 anchor profiles, 2499 weighted rounding terms, 5000 local cap controls. Exact BigInt Bareiss determinants and integral norm upper bounds. The two scripts are complementary, not independent proofs of the general theorem. Some synthetic labels equal 1 or are composite/repeated and are not actual H2 solutions. Numerical tests do not replace the paper proof. Reproduce: node audit.mjs and node five_audit.mjs; compare to saved JSONs.

Local Lean/Lake/Elan unavailable (command-v returned no path). Only arithmetic consequences are candidates for Lean, not the full determinant/forest theorem. No official checker, assignment, lease, beat, note or old-repository operation. Original H2 and #1052 remain OPEN. In the bounded-X branch e already has bounds; the new five-source cap does not eliminate the remaining arbitrary binary forests. Binary prime-index conditional compression still needs actual small B or sufficient rational approximation; composite indices can have critical ties. In the unbounded-X branch e=O(X), or increasing local distinct levels with dispersed residuals, is still compatible with all new estimates. No absolute bound on a,e,X,level count or complexity and no progress-percentage increase claimed.

### Independent exact negative-control classification

A separate SymPy resultant calculation on all 64 actual binary local root/denominator cases (n in {1,2,6,10,18,22}, q=1..8) independently finds exactly nine zero determinants: n=1,p=3 for q=1..8, and n=6,p=13,q=4. The remaining synthetic cases had no zero determinants. The latter is a particularly useful true obstruction: 13 is an ordinary root of 2^6+1, its child is 7, and the nearest assignments are j_root=1,j_child=2. Then P=16-2Z^2-Z^3=-(Z-2)(Z^2+4Z+8) and T=Z^4+64=(Z^2-4Z+8)(Z^2+4Z+8). They have a common factor. This local tree occurs in the known a=6,e=1 balance, outside H2. Thus the binary nonvanishing issue is real, not merely an artifact of composite synthetic labels. We did not extend the binary theorem to unrestricted composite a. The independent Python script is negative_controls.py.
