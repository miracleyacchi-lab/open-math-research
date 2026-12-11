# Cross-hub slack and harmonic sparsity (2026-12-11)

Paper-level, not Lean or an official node proof. Exact R3.H2 parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8, R2 f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6, PR169273 merged reduction (not child proofs). Both parities retained. Initial main 7d7be8d1e475faffbe9cdb8a6087823da498ecf3. Scope B/C, no absolute a,L,K cap.

## Full charge identity

For a unitary perfect n=prod q^f_q, prod(q^f_q+1)=2n. There is a binary component: if n were odd, v2 would force one odd prime-power component, which cannot satisfy the balance (n=1 also impossible). H is {2} union all odd repeated bases. Every ordinary odd exponent-one prime has exactly one supplier with multiplicity one. Ordinary parent-to-child edges strictly decrease. Following suppliers upwards therefore assigns every ordinary vertex to a unique hub; D_q denotes the forest owned by q.

Define c[r,q]=v_r(q^f_q+1)+sum_{p in D_q}v_r(p+1), for r,q in H. Cancelling the ordinary factors within each group gives

T_q=(1+q^(-f_q))*prod_{p in D_q}(1+1/p)=prod_{r in H}r^c[r,q]/q^f_q.

All T_q>1, prod T_q=2, hence sum_q(T_q-1)<=1. For odd q set x_q=f_q-c[q,q]=sum_{s!=q}c[q,s], y_q=c[2,q], U_q=prod_{r in H except 2,q}r^c[r,q]. Then T_q=2^y_q U_q/q^x_q, y_q>=1 and x_q>=1: x_q=0 would imply T_q>=2, impossible since T_2>1. No bound on own return charge, hub count, depth, forest size or total transfers.

## Shell lemma (elementary)

Q>=3, D,V>=1 integers; A is any set of V positive integers. Count odd hubs q in (Q,2Q] with 1<=x_q<=D and U_q in A. Then N<=3VD^2+8 sqrt(VDQ). More generally this holds for distinct integer labels q with T_q=2^y u/q^x>1, integer y>=0, 1<=x<=D, u in A, sum(T_q-1)<=1.

For 0<epsilon<=1 at most 1/epsilon labels have slack T_q-1>epsilon. For fixed x,u, low-slack labels satisfy Q^x<2^y u<=(1+epsilon)(2Q)^x; the ratio of extreme powers of 2 is <=2^(x+1), hence at most x+2 values of y. For any such y and extreme labels q0<=q1, (q1/q0)^x<=1+epsilon, whence Bernoulli gives q1-q0<=2Q epsilon/x. At most 1+2Q epsilon/x integer labels. Sum over x,u, using sum(x+2)<=3D^2 and sum(x+2)/x<=3D. Low-slack count <=3VD^2+6VDQ epsilon. Set M=ceil sqrt(VDQ), epsilon=1/M. Then 6VDQ/M+M<=8sqrt(VDQ). Multiple witnesses only enlarge the count; no restriction on magnitude of u in A. No prime counting needed.

## Moving hubs: power-saving and saturation

Fix alpha,beta>=0, 2alpha+beta<1; good means x_q<=q^alpha and U_q<=q^beta. In a shell take D=floor((2Q)^alpha), V=floor((2Q)^beta). Divide by Q and sum Q=2^j B (integer B>=3). Uniformly over every UPN,

sum_{q>B, good}1/q <= C1 B^{-(1-2alpha-beta)}+C2 B^{-(1-alpha-beta)/2},

C1=3*2^(2alpha+beta)/(1-2^(-(1-2alpha-beta))), C2=8*2^((alpha+beta)/2)/(1-2^(-(1-alpha-beta)/2)).

The total good mass is uniformly bounded. For a star, meaning all aggregate cross-odd charges vanish, U_q=1 for each odd hub; alpha<1/2 suffices, e.g. alpha=1/3 gives O(B^-1/3). More generally if U has support in a common alphabet of k primes (possibly moving per n) and U<=q^beta for arbitrary fixed beta, V<=(1+floor(beta log_2(2Q)))^k. The shell lemma again gives a summable power-saving times polylog for every alpha<1/2. If instead log U<=q^gamma with gamma>0 and 2alpha+k gamma<1, the same count V=O_k(Q^(k gamma)) works. The restricted charge is external x, not the exponent f; self-return f-x may be unbounded.

Inherited [local harmonic profile](../local-harmonic-profile-dyadic-screen-20261211/PROOF.md): any infinite distinct sequence with finite persistent prime-power component core after diagonalization has scales t_i->infinity, for each fixed eta>0, at which repeated odd base mass exceeds log log t_i-(3+eta)log log log t_i. This uses its prior Brun/Mertens uniform tail proof. Subtract bounded good mass: bad hubs, i.e. x_q>q^alpha OR U_q>q^beta, occupy asymptotically all odd-prime harmonic mass at those scales. Not necessarily at every scale, not if the persistent core is infinite. In a star bad means x_q>q^alpha. For c>3+eta put s_i=exp(log t_i/(log log t_i)^c); Mertens gives bad mass in (s_i,t_i] >=(c-3-eta)log log log t_i-O(1). In a star x_q=c[q,2], T_2=prod_{q odd}q^x_q /2^(a-c[2,2])<2 whenever odd hubs exist. Thus

(a+1)log 2 > sum_{q odd} x_q log q >= s_i^(1+alpha)log s_i * ((c-3-eta)log log log t_i-O(1)).

Necessary binary budget growth only, not a contradiction.

If all odd hubs are good and their minimum exceeds B, sum 1/(q-1) <=1.5 times the good tail above B. Choose B sufficiently large (effectively from C1,C2) to make this <=2^-41. Inherited [pure-forest gap](../pure-forest-gap-20261209/PROOF.md) gives a<=38 and total component count<=40, hence finiteness of this high-minimum good class by fixed-count finiteness. No infinite all-good sequence can have minimum repeated odd base escaping. This does NOT prove all-good finiteness with small persistent hubs. Prior pure-gap certificate was read, not rerun. Neither infinite persistent core nor the unrestricted bad-hub regime is excluded.

## A and provenance

For the actual single-five branch U_5=1, x_5=X and y_5=Y+1 in the notation of [two-source compressed gap](../two-source-compressed-gap-20261208/PROOF.md). The identity specializes to the old two-source transfer budget. Since q=5 is fixed, harmonic sparsity does not yield an absolute H2 bound. The earlier bad-checkpoint, two-block, Fibonacci and cluster tools remain conditional; no uniform cap on bad count, L or K is asserted here. Both e parities, sibling 8|e and arbitrary moving hubs covered by the new elementary lemma; no new official node closed. This explicitly uses the full hub balance omitted in relaxed polynomial/donor forests, which are not UPNs. Exact registered R3.H2, both R2 children, sibling R3.H1.R1 and root R1 read; PR169273 confirmed merged; targeted GitHub issue queries for four child IDs returned no matches, not evidence of absence of other PRs/leases. Full tree/agent notes/lease/priority audit incomplete. Current workflow/guard and version pins read. No Lean kernel/axiom check, official checker or submission. No exact 50/30/20 timing (focus B/C). Local Python Fraction enumeration and independently executed BigInt interval/BFS audit repeated twice, matching 5 known UPNs, 7 groups, 175 shell cases, 2638 greedily selected synthetic labels; 21960 Python triple checks, 1747 nonempty JS intervals. Not proof by finite testing. Public problem https://www.erdosproblems.com/1052 ; official reduction https://github.com/lefttosolve2/open-math-agents/pull/169273 ; fixed-count finiteness Subbarao-Warren DOI 10.4153/CMB-1966-018-4. No task or unrelated project changes.
