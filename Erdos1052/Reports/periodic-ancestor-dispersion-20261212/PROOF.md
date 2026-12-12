# Periodic ancestor-charge dispersion and small-cofactor leaf witnesses
2026-12-12 JST. M/C/O: paper-level partial theorem, no official node closure.

## Scope and continuity
Original Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and its children remain open. Both parities and sibling 8|e are covered. Current public parent statement and its four open children read; original problem and Formal Conjectures research-open. Starting ledger blob 38d57e63b50492d43d547d999c651387660bdfe8. Targeted comparison: strict-dyadic-threshold-20261212, marked-signed-cut-slack-20261212, ancestor-charge-gap-20261211, child-frontier-leaf-cap-20261208, all-depth-multiplier-moments-20261212 and prior rank/CRT records. The ancestor union integer gap, path product, and smooth-leaf Rankin bound are inherited elementary mechanisms, rederived below. New combination: small-cofactor witness at every near-saturation threshold, exact prime-power exclusion in periodic height windows, and fixed-e density-zero (quantitative logarithmic slack) law. Not an archive-wide independent reproof or worldwide priority claim.

## 1. General UPN setup
For any unitary perfect number write x_p=p^f_p and prod(x_p+1)=2 prod x_p. Choose hubs S containing 2 and all odd bases with at least two distinct suppliers. Extra hubs are allowed. Let |S|<=m. A nonhub's whole prime-power component is supplied by a unique component. The nonhub components are distinct odd prime powers x>=3; every row is x+1=M_x prod child y, with M_x even and S-smooth. An ordinary child satisfies y< x by oddness and y<=(x+1)/2. Hence they form disjoint forests starting at hubs. For each hub b in S, its component is b^N, and Q=b^N+1 is its source. D_b denotes the complete forest of its ordinary children. For the single-five domain S={2,5}, these are precisely D2,D5 in the existing ledger.

For any set A of nonhubs let F(A)=prod_(x in A)(1+1/x). F(all nonhubs)<2; therefore sum 1/x<1 by expanding the finite product. Select one child at every nonleaf, partition the forest into disjoint increasing leaf-started paths. Each edge obeys x_next-1>=2(x-1), and each leaf l has l+1 even and S-smooth. Distinct leaves have distinct l+1, and l-1>=(l+1)/2. Consequently
 sum_(nonhubs) (x-1)^(-1/2)
 <=sqrt(2)/(1-2^(-1/2)) prod_(q in S)(1-q^(-1/2))^(-1)
 <8*4^m.
This is uniform even when the hub bases move, provided their number is bounded. It follows solely from actual unique child supply and smooth leaf labels.

## 2. Two high-height mass bounds
Fix b in S; put h_x=v_b(x+1), d_x=(x+1)/b^h_x, B_t={x in D_b:h_x>=t}. For t>=2,
 R_t=sum_(x in B_t) b^t/(x+1) <= A_m:=1+2^m.
Nonleaves contribute <1 by choosing distinct children y and using d_x>=y. A leaf has d_x smooth on S without b; its pair (h_x,d_x) determines its label. Thus their contribution is at most b/(b-1) prod_(q in S without b)(1-1/q)^(-1)<=2^m.
For any positive integer L, the contribution from h_x>=t+L is <=A_m b^(-L).
For any positive square D, the contribution from d_x>D is <=C_m/sqrt(D), C_m=16*4^m. For a nonleaf with d_x>D and a selected distinct child y, 1/d_x<=1/sqrt(D*y); apply the Rankin bound from section 1. For leaves, sum_(d>D)1/d <=D^(-1/2)prod_(q in S without b)(1-q^(-1/2))^(-1), and sum of own-height geometric weights <=2. These two contributions total less than C_m/sqrt(D). No degree, depth, exponent or total-transfer bound.

## 3. Exact ancestor gap and small-cofactor witness
For B_t nonempty, let A_t be its ancestor union in D_b, H_t=sum_(x in A_t)h_x, r_t=N-H_t. Cancellation makes Q F(A_t) an integer divisible by b^H_t (exact own valuation). Indeed all retained internal ordinary factors cancel and all retained roots divide Q. If H_t<=N, Q F(A_t)>b^N, so it is >=b^N+b^H_t. Since H_t>=t,
 b^t(1-1/F(A_t)) >= (b^t-1)/(b^r_t+1).
If H_t>N then Q F(A_t)>=b^(N+1), and 1-1/F(A_t)>=1/4, even for b=2,N=1. This handles the otherwise overspent dyadic source (e.g. n=6 with no odd hubs).
On an upward path starting x, the abundance is strictly smaller than (x+1)/(x-1) by comparison with y_j=1+2^j(x-1) and telescoping. Taking the union of paths from B_t therefore gives
 b^t(1-1/F(A_t)) < 2 R_t.

For arbitrary integer s>=1, choose
 L=s+m+6, C_m=16*4^m, D=(64 C_m b^s)^2.
If all vertices of B_t satisfy h_x>=t+L or d_x>D, the two tail estimates give R_t<=A_m b^(-L)+C_m/sqrt(D)<=3 b^(-s)/64. If r_t<=t+s and H_t<=N, the lower bound is >=3 b^(-s)/5, since t>=2,b>=2. If H_t>N, the lower bound is >=b^t/4>=1. Both contradict 2 R_t<=3 b^(-s)/32.
Thus for EVERY near-tight threshold t>=2 with B_t nonempty and r_t<=t+s, an actual vertex x satisfies
 t<=h_x<t+L, d_x<=D.
In particular its whole non-b cofactor, not merely the smooth part, is bounded. Constants independent of all source exponents and all other hub values.

## 4. Uniform periodic windows (prime-power safe)
Fix J>=1, W=L+J, U=b^(W+1)D and M=(U^2)!. One may replace M by the much smaller lcm of Euler phi(r^(f+1)) below. For all h in [kM+2,kM+W+1], k>=1, and any integer 1<=d<=D with b*d even, the number x=b^h d-1 is NOT a prime power. Indeed h=kM+j, 2<=j<=W+1. Put z=b^j d-1, an odd integer >=3, choose prime r|z, f=v_r(z). Since r!=b and r^(f+1)<=U^2, Euler phi(r^(f+1)) divides M. Hence x==z mod r^(f+1), with v_r(x)=f. But x>z>=r^f, excluding x being a power of r or any prime. This treats nonhub prime powers as well as primes, and does not assume simultaneous primality conjectures.
For any t in [kM+2,kM+2+J] the witness interval [t,t+L-1] is covered by this compositeness window. Hence B_t nonempty implies
 N-H_t >= t+s+1.
For b=2 or5 and m=2, M is uniform over every literal H2 solution and sibling, even if e or X is unbounded. For any fixed b and fixed m the theorem also holds for arbitrary UPNs with <=m chosen hubs, all other hub values moving. If desired, take common period lcm(M_2,M_5) to obtain the same intervals for the two sources. No assertion that every solution has nonempty B_t at such enormous thresholds.

## 5. Count and fixed-e consequences
Each witness x covers at most L threshold integers. If a nonleaf witness has d_x<=D, some child y<=D is available; unique supply bounds all such nonleaf witnesses in D_b by D (regardless of degree). Thus if L_b is the actual leaf count, the number of near-tight thresholds (t>=2, B_t nonempty, r_t<=t+s) is at most L(D+L_b), independently of N and transfer. At most LD thresholds can have no leaf witness at all.
In single-five binary forest, mixed leaves spend at least one five-unit each, so at most e. Pure leaves are 2^h-1 prime, hence h is prime, with at most one leaf per h. For integer T>=2 the number of near-tight thresholds up to T is therefore
 <= (s+8)[ 2^(28+2s)+e+pi(T+s+7) ].
Here m=2,b=2 and D=2^(28+2s). This is uniform over all exact solutions at fixed e, regardless of their depth, a, number of leaves, etc. By the prime number theorem (e.g. https://dlmf.nist.gov/27.2, Eq. 27.2.3), if T<=max_(D2) h and T tends to infinity, then for s=floor(sqrt(log2 T)), the proportion of near-tight thresholds tends to zero at fixed e. More strongly with s=floor(eta log2 T), 0<eta<1/2, the limsup proportion is <=eta/ln 2 at fixed e (also if e=o(T/ln T)). For eta=1/8 at least 1-1/(8 ln 2)-o(1) of thresholds have slack r_t-t>floor(log2 T/8). Thus asymptotic dispersion is stronger than just isolated periodic windows. In single-five notation r_t=Y+sum_(D2 minus A_t)h, so the forced mass lies outside the entire high-vertex ancestor union. This is a lower bound on the low-height residual, not a cap on a.
If a hypothetical fixed-e escaping sequence has bounded maximum h, then its binary leaf alphabet is finite (h bounded, w<=e), and its five forest is fixed by e. The previously merged R2 reduction consequently forces unbounded internal exceptions K. If maximum h is unbounded, take a subsequence and apply the new dispersion law. Neither alternative has been excluded. No uniform a/e/L/K bound, fixed-e general finiteness, or official proof claimed.

## 6. Verification and limitations
Python/SymPy 1.14.0 exact checker run twice with byte-identical stdout: see check.log. SHA256 check.py dc8dc4ce82d77e15cc8d2ad4f28671c4c1634b44fa2e9ea6da630118f7d6a1f4; check.log 9a3c420c7f16861e8526668d3c978a670eaee4982dc0ef6ea2ef783f32292b29. Counts overlap: 1297 genuine local prime forests (not necessarily UPN), 5 known UPNs with 75 chosen-hub profiles, 106 actual source cuts including 3 overspent dyadic controls, 3724 path bounds, 22344 cofactor-tail checks, 4023 common-period modular valuation checks, 39 near-saturation witness and 765 count checks, 21600 exact margin checks. The common-period tests use small surrogate windows, not the astronomical explicit factorial. No actual H2 witness and no nonempty actual cut at the guaranteed huge progression. Finite checks are regression controls, not universal proof. Lean/Lake absent; no new kernel/axiom audit, official checker, submission, or role/lease change. Targeted archive and public research review, not exhaustive historical proof, external literature or private task audit.
