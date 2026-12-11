# Local leaf-incidence sieve with moving repeated bases (2026-12-11)
M/C/O: paper-level proof, classical Brun sieve/Mertens dependence, exact arithmetic regressions only. No Lean/kernel/axiom/official checker or submission, no solved node. Original target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and .R2.H1/.R2.H2; general theorem covers both parities and 8|e sibling without any filters. Start main 3169435a7ffe4c34fa9ccc9bbdbac4772e18e9d7. Workflow, pins, ledger/source, R3 parent, R3.H1.R1 and top R1 retrieved; current R2 fetch returned HTTP 429 and PR page was inaccessible. Previous ledger records #169273 as merged reduction, not proof of either child. No comprehensive current exact child/lease/notes/priority audit. Focus B/C rather than exact 50/30/20.

## 1. Result
For any UPN, x=p^f runs over distinct prime-power components and prod(x+1)=2 prod x. H={odd q:f_q>=2}; ordinary vertices are odd primes of exponent 1. An actual leaf l is an ordinary vertex with no ordinary factor of l+1. Put
m_q(t)=#{actual leaves l<=t:q|l+1},
R_n,g(t)={q in H:q<=t,m_q(t)>g(q)}, C_n,g(t)=sum_R 1/q.
Here g:[3,infinity)->[1,infinity) is nondecreasing, log g(t)=o(log t), and integral_3^infinity log g(t)/(t log^2 t)dt<infinity. Logs natural. Examples g(t)=exp((log t)^alpha), 0<alpha<1, and exp(log t/(log log t)^(1+eps)) for large t with monotone constant extension, eps>0. Exact valuations imply m_q(t)<=f_q.

For integer B sufficiently large depending on g, X_j=2^j B, t_j=2X_j+1, T(c)=(1+c)^2 exp(c),
sum_{x>B}1/x << B^(-1/8) + sum_{j>=0}
[1+log log(3X_j)+log g(t_j)+T(C_n,g(t_j))]/log^2 X_j.
Implied constant absolute. In particular, if each total leaf incidence is <=g(q) (sufficient: f_q<=g(q)), then tail tends uniformly to zero, even with unbounded hub count/bases and harmonic hub mass. This is NOT proved for all UPN. No leaf, nonleaf, depth, or exponent cap in the general inequality.

## 2. Uniform pair sieve, new mean
For even A>=2 set W(A)=prod_{p|A,p>2}(p-1)/(p-2). Classical Brun gives #{r<=Y:r,Ar-1 prime} << W(A)Y/log^2 Y for Y>=3. Indeed sieve r(Ar-1): rho(p)=1 if p|A, 2 otherwise, rho(2)=1; CRT discrepancy <=rho(d) for squarefree d. rho(p)/p<=2/3 and sum rho(p)log p/p<=2log z+O(1), uniformly. Use fixed z=Y^delta with delta small enough that Brun error O(z^c2)<=O(sqrt Y), exceptions r or Ar-1<=z cost O(z+1). Mertens product and (1-2/p)<=(1-1/p)^2 give singular factor W(A). This pair bound is inherited.
NEW W(A)=sum_{d|A}h(d), h(d)=prod_{p|d}1/(p-2) for odd squarefree d, zero otherwise. Thus sum_{A<=Z}W(A)/A <= (1+log Z) prod_{p>2}(1+1/[p(p-2)]) <= exp(1/2)(1+log Z), since sum over all odd k>=3 of 1/[k(k-2)]=1/2 by telescoping.

## 3. Low-incidence factor (new)
Fix large X, t=2X+1, R=R_n,g(t), Z=(log X)^3 g(t)<=sqrt X. Count ALL actual leaves l<=2X having at least one odd factor q|l+1 outside R; such q belongs to H and q<=t. If any such q<=X/Z exists, each has at most g(q)<=g(t) leaves <=t, so union count <=X/log^3 X. Otherwise choose such q>X/Z (not necessarily largest, and multiplicity irrelevant), l=Aq-1 with A even, A<=3Z. Y=(2X+1)/A satisfies log Y>=log X/2-O(1). Apply pair sieve and mean in section 2, summing over ALL even A<=3Z. Poor count <=O(X[1+log log(3X)+log g(t)]/log^2 X). Mixed poor/rich factors included.

## 4. Remaining leaves (inherited estimate, new alphabet)
Their successors are supported entirely on {2} union R, where R is fixed at t. Earlier harmonic-hub report proves count in (U,2U] <<T(C)U/log^2 U+U^7/8. Reproof: factor successor 2^h s d, s odd squarefull, d odd exponent-one part. Large 2^h>U^1/4 or s>U^1/4 cost O(U^3/4) or O(U^7/8) (squarefull count O(sqrt V)). Otherwise d>sqrt U, k=omega(d), largest q|d has q>=U^(1/(2k)); write l=Aq-1, log((2U+1)/A)>=log U/(2k), k<=1+omega(A_odd). Sum pair bound over supported even A via exact Euler moment:
sum W(A)(1+omega(A_odd))^2/A=Z_R[(1+mu)^2+sum theta_q(1-theta_q)], Z_R=prod(1+1/(q-2)), theta_q=1/(q-1), mu=sum theta_q. Z_R<=exp(C+1), mu<=C+1/2. Hence O(T(C)). For cumulative count <=2X use SAME R for all lower dyadic intervals; split off <=sqrt X trivially, then log U>=log X/2-O(1) and sum geometric weights. Bound O(T(C)X/log^2 X+X^7/8).

## 5. All components
Exact ordinary valuation one means unique supplier; ordinary child q of ordinary p is smaller, p>=2q-1. Choose one child per nonleaf and partition forest into disjoint upward paths from actual distinct leaves. Each path meets (X,2X] at most once (integral X and p>X imply next>=2X+1); its leaf <=2X. Therefore sections 3/4 bound ordinary count in interval; divide by X and sum dyadic intervals. Repeated odd component tail O(B^-1/2) by splitting base at sqrt B, binary tail <=1/B. This proves section 1; g terms tend to zero by dyadic integral comparison. For exp((log t)^alpha) tail contribution O((log B)^(alpha-1)), for second example O((log log B)^(-eps)). When R empty, T=1.

## 6. Finite persistent core escape
For pairwise distinct UPN sequence take diagonal subsequence stabilizing membership of every fixed component. If persistent set P0 finite, F0=prod_{P0}(1+1/x)<2 since eventually all P0 and at least one extra component occur. Choose integral B_i->infinity slowly so all components <=B_i exactly P0. Then sum_{x>B_i}1/x>=delta=log(2/F0)>0.
For every fixed admissible g and eta>0, for each sufficiently large i some scale t_i=2^(j+1)B_i+1 satisfies
C_n_i,g(t_i)>log log t_i-(3+eta)log log log t_i.
Otherwise rich term/log^2 X_j <=O(1/[log X_j (log log X_j)^(1+eta)]) for all j; its sum tends to zero, as do all other terms, contradicting delta. By Mertens C_n_i,g(t_i)/(sum_{3<=q<=t_i prime}1/q)->1. This strengthens prior local harmonic saturation: almost all prime reciprocal mass at this scale consists of q having >g(q) DISTINCT ACTUAL LEAF SUPPLIERS THEMSELVES <=t_i, not merely repeated q. In particular f_q>g(q). Take g=exp(log t/(log log t)^(1+eps)); this exceeds exp((log t)^alpha) for all fixed alpha<1 eventually.
Further exact budget: prod_{q in R}q^m_q(t) divides prod_{l leaf,l<=t}(l+1), so L_<=t log(t+1)>=sum_R m_q(t)log q>sum_R g(q)log q for nonempty R. If c>3+eta and s_i=exp(log t_i/(log log t_i)^c), Mertens gives harmonic mass of (s_i,t_i] =c log log log t_i+o(1), missing mass <=(3+eta)log log log t_i+O(1); hence rich q>s_i exists, L_<=t_i>g(s_i). Indeed interval rich harmonic mass >=(c-3-eta)log log log t_i-O(1), giving L_<=t_i >= s_i g(s_i) log(s_i)/log(t_i+1) times this positive lower bound.

## 7. Limits and checks
Original H2 single-five has C_n,g<=1/5 so finite-persistent-core escape impossible, already known by stronger single-five tail. No new uniform a,L,K,e,X cap, no official child/parent closure. General infinite persistent core (ordinary or repeated) and near-saturated rich profile remain open. Prior harmonic-hub-tail, local-harmonic-profile-dyadic-screen and local-mark-sparse-leaf-sieve reports credited. Targeted ledger search found no prior leaf-incidence sieve; no worldwide priority claim. Local Python SymPy and independent stdlib checks twice identical: divisor512, harmonic9, CRT224, synthetic partition288, known UPN cutoffs20; saved BigInt replay executed twice with same counts. These verify arithmetic, not analytic theorems; synthetic sets not actual UPN.
Sources: https://www.erdosproblems.com/1052 ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean ; Brun Theorem8.5.2 printed p50, text/image checked https://pub.math.leidenuniv.nl/~evertsejh/Fundamental%20Lemma.pdf ; classical Mertens.
