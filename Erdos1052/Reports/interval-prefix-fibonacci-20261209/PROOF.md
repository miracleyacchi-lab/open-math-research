# Interval prefix-defect congruences and certified nine-row Fibonacci bound

2026-12-09 JST. M/C/O: elementary reduction and exact rational computer-assisted inequalities for block lengths 1..9; assigned H2 OPEN. Start ledger ee8bc37064d29a8a4d1e80b4d355b8f61087a8a3, 5369 lines fetched. Literal TARGET_H2.txt reread, blob b9ea54b770ec502f2dc5884bfa3e4178546b9985. Related paired-prefix-defect-20261209, charged-prefix and terminal-frontier earlier reports compared. The prefix recurrence is inherited; the arbitrary-length congruence, zero-difference analysis, homogeneous interval system, and verified block bounds are the new steps. Targeted archival comparison only, not independent reproof of every report or literature-wide priority claim.

## 1. Setting and main result

Use exact E: (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p, a,e positive, P distinct ordinary primes outside {2,5}. Unique ordinary supply gives disjoint complete forests D2,D5. X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1)=floor(log2(5^X)), X<=e. In either source write (beta,gamma,N,Z,B)=(2,5,a,Y,X) or (5,2,e,X,Y+1). T=gamma^B/beta^Z=(1+beta^-N) F(S), 1<T<2, F(S)=prod(1+1/p). Let r=|S| and C=max(2,ceil(log_beta(8 max(1,r)))). Let Fibonacci numbers f_0=0,f_1=1,f_(n+2)=f_(n+1)+f_n, and G(r)=89^floor(r/9) f_((r mod9)+2).

**N+2C <= G(r)(Z+2C).** In particular for the five source one may take C5=max(2,ceil(log5(8(Y+1)))) and r replaced by Y:
e+2C5<=89^floor(Y/9) f_((Y mod9)+2)(X+2C5).
Thus e=O(X*5^((log2 89/9) X)), log2(89)/9=0.7195259367740442... versus previous paired-prefix exponent 0.792481250360578... . Keep the minimum with earlier charge-sensitive bounds. Binary consequence: a+2C2<=G(|D2|)(Y+2C2); at fixed e, |D2|>=9 log_89(a)-O(log log(a+2)). These are relative, not absolute bounds. No uniform |D2|, X, ancestor-order or a bound follows.

## 2. Prefix identities and uniform single-row estimate

Order each forest increasingly by actual prime label p_i, zero-based i. Prefix root product R_i; accumulated own charge H_i and cross charge W_i. Put z_i=Z+H_i, Q_i=gamma^(B-W_i) R_i and delta_i=Q_i-beta^z_i. Then Q_i/beta^z_i=T/F(prefix)=(1+beta^-N)F(remaining)>1, Q_i coprime beta, delta_i positive integer and gcd(Q_i,delta_i)=1. At full completion z_r=N, delta_r=1. At row i let p_i+1=M_i beta^h_i, with M_i=gamma^w_i times product of children, so M_i divides Q_i. Then z_(i+1)=z_i+h_i, Q_(i+1)=Q_i p_i/M_i and delta_(i+1)=beta^h_i delta_i-Q_i/M_i.

For remaining rows, all p>=p_i; complement-product inequality yields delta_i<=2r beta^z_i/(p_i+1)+2 beta^(z_i-N). For beta5 discard only trailing zero-own-charge rows after z first reaches N; retained rows (including earlier h=0) have z_i<N and 2 beta^(z_i-N)<=2/5. Thus M_i delta_i<=4r beta^(z_i-h_i). For beta2, h_i>=1. The same holds when N-z_i>=2. If N-z_i=1 then this is the last row h=1, delta_(i+1)=1; M_i delta_i=(Q_i+M_i)/2<=Q_i<2*2^z_i<=4r*2^(z_i-1), so bound holds there as well. Empty retained forest is trivial.

## 3. Arbitrary intervals, including the binary cancellation exception

For i<j in retained rows, let P_ij=prod_(i<=t<j) p_t, M_ij=prod_(i<=t<j) M_t, h_min=min_(i<=t<j) h_t. Then M_ij Q_j=Q_i P_ij, and
beta^min(z_i,h_min) divides D=M_ij delta_j-(-1)^(j-i) delta_i.
Indeed each p_t=-1 mod beta^h_min and z_j>=z_i. For odd length D>0. For even length with D!=0, beta^min(z_i,h_min)<=|D|<=2 max(M_ij delta_j,delta_i). On five side each M_i is even, so D=0 at even length is impossible since then M_i divides delta_i but also divides Q_i.

Binary side, even length and D=0: M_ij divides delta_i. If M_ij>1, a prime factor of it divides Q_t for some t in the interval; by recurrence all prime factors of Q_t belong to Q_i or prior newly inserted labels in the interval. The former are excluded by gcd(Q_i,delta_i)=1. Hence delta_i divisible by one new p_t>=p_i>=2^h_min-1. Therefore h_min<=log2(delta_i)+1.

If M_ij=1, all rows in interval are distinct pure Mersenne primes 2^h_t-1. Then delta_j=delta_i. Put H=sum h_t, P=prod(2^h_t-1); Q_i(P-1)=2^z_i(2^H-1). Since length is even and h_t distinct, v2(P-1)=h=min h_t, giving z_i=h. If h=2 the inequality h_min<=log2(delta_i)+2 is immediate. If h>=3, all h_t are distinct odd prime exponents, other h_t>=h+2, hence H>=2h+2 and sum 2^-h_t<=4*2^-h/3. Set U=prod(1-2^-h_t), x=2^-h. Then 1-U>=x and <=4x/3, and
delta_i=(1-U)/(x(U-2^-H)).
This is strictly >1, and <=(4/3)/(1-4x/3-2^-H)<2 since x<=1/8 and 2^-H<=1/256. Contradiction to integrality. This exhausts all cancellation cases.

Write l_i=log_beta(delta_i), m_i=log_beta(M_i). The single-row estimate gives h_i+m_i+l_i<=z_i+log_beta(4r), and h_min<=z_i+log_beta(4r). The nonzero congruence and the zero cases therefore yield for all intervals
h_min <= max(l_i, sum_(i<=t<j) m_t+l_j)+C.
Define d_i=l_i+C, v_i=z_i+2C. Then
h_i+m_i+d_i<=v_i; v_(i+1)=v_i+h_i;
min_(i<=t<j) h_t<=max(d_i, sum_(i<=t<j)m_t+d_j).
All variables nonnegative. Intervals ending at the last row state need not be used.

## 4. Certified homogeneous block lemma

For n rows normalize by v_0>0. Variables h_0..h_(n-1), m_0..m_(n-2), d_0..d_(n-1) are nonnegative reals; omit the last multiplier to weaken the constraints. For each row i:
h_i+d_i+(m_i if i<n-1 else 0)-sum_(t<i)h_t<=1.
For every 0<=i<j<=n-1:
min_(i<=t<j)h_t<=max(d_i,sum_(i<=t<j)m_t+d_j).
Then **sum h_i<=f_(n+2)-1 for each 1<=n<=9**.

The attached checker generates an exhaustive branching proof: each interval constraint is the disjunction over ALL 2(j-i) alternatives h_k<=d_i or h_k<=sum m_t+d_j. At a terminal linear branch Ax<=b,x>=0, the proposed dual multipliers are converted to rational numbers. It verifies exactly lambda>=0, A^T lambda>=c, b^T lambda<=f_(n+2)-1 where c is the coefficient vector of sum h_i. The resulting inequality follows by summing, so floating-point solver decisions are not trusted as proof. At every nonterminal split all disjuncts are recursively covered. The root covers all feasible vectors. This is a finite certificate of UNIVERSAL real inequalities, not a numerical search over exponents, prime labels or UPN.

The factors in order n=1..9 are 2,3,5,8,13,21,34,55,89. Scaling back, v_(i+n)<=f_(n+2)v_i. Group rows in blocks of nine and one final shorter block, giving N+2C<=G(r)(Z+2C). G is increasing on nonnegative integer r, so the removal of trailing zero rows in the five case is harmless; r<=Y. A theorem for EVERY block length is not asserted. The pattern of Fibonacci numbers for n>9 is an open direction, not a proven bound.

## 5. Exact verification and scope

Actual in-process SciPy-assisted generator with Fraction leaf verification completed n=3..9, including n=9: 11151 visited nodes, 7373 terminal certificates, 107511 nonzero rational dual weights, maximum branch depth 11. Separate n=1,2 exact checks passed. See verification.json for counts from these runs. A separate container rerun (optimized by clearing denominators and single-thread option) passed n=1..8 but timed out before finishing n=9. We do not claim a full independent replay or a stored full certificate tree. The compact checker reproduces the branching strategy and checks each rational certificate; its choice of numerical LP branch/dual may vary with solver version, and failed rational checks cause an abort. No Lean/kernel proof, no official checker or submission, no old-fork or assignment change. The new exponent bound is a conditional relative estimate, not closure of either unrestricted bounded-X or unbounded-X branch of H2. Public problem remains research-open: https://www.erdosproblems.com/1052 and Google DeepMind FormalConjectures 1052.lean. Classical fixed-component finiteness: Subbarao-Warren DOI10.4153/CMB-1966-018-4. No completion percentage claimed.
