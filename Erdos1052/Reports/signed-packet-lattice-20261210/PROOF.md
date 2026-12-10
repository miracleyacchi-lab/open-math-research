# Signed-packet lattice gap and Fermat-core dichotomy

2026-12-10 JST. M/C/O; no new official node closed. Start main 2701b1b8f0da6ab9a8c9dc8dc682b5d1dd681513. Exact parent/R2 blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread, PR169273 merged, public H2 four children open. Both e parities, all exact predicates and sibling distinction preserved. Workflow, verification, storage guard reviewed. Prior reports and independent affine replay checked, not a complete reproof of all archives. No priority claim.

## 1. Packet normalization

For any UPN use special bases 2 and repeated odd primes, ordinary odd exponent-one primes. Valuation one at each ordinary prime gives unique supply. Partition one source beta^N+1 into integer factors A_i with product beta^N+1. Assign each ordinary true root and its whole descendant tree to its unique factor, and distribute special prime factors with multiplicity. For a downward-closed processed prefix let V_i be the remaining packet vertices, H_i=sum_{p in V_i} v_beta(p+1), choose integer scales n_i summing N, and k_i=n_i-H_i. The positive integer frontier Q_i (remaining cross charge times processed ordinary frontier roots), coprime to beta, satisfies
 Q_i/beta^k_i=(A_i/beta^n_i) prod_{p in V_i}(1+1/p).
Individual k_i may be negative. Q=prod Q_i, k=sum k_i, d=Q-beta^k, g=d/beta^k. Whole abundance gives 1+g=(1+beta^-N)prod_{p in V}(1+1/p)<=2. Terminal k=N,d=1. Any unprocessed p is at most its true root and hence its packet factor; g>1/p. These identities do not require a fixed repeated alphabet. See ../independent-block-defect-20261210/PROOF.md section4.

## 2. Pure negative signed packet impossible

Let a=2s, s odd>=5, L=(s-1)/2, epsilon=2^-L, eta=2^-s=epsilon^2/2. Coprime odd factors A_±=2^s±2^(L+1)+1 multiply to 2^(2s)+1, with scales s. If the minus packet is entirely pure (no direct or descendant cross charge), its total height H has 1<2^H/A_-<2 by abundance, forcing H=s because 2^(s-1)<A_-<2^s. Every leaf 2^h-1 has factor at most F=1/(1-epsilon+eta); hence h>=L+1. Two leaves cost >=2L+2>s; exactly one leaf, all vertices on one unary chain. Its binary affine expansion 2^s-A_- is a sum of distinct powers of two at exponents s-S_j with strictly increasing positive cumulative heights S_j ending at s. Since 2^s-A_-=2^(L+1)-1, all those exponents are L,L-1,...,0. Thus leaf height h=L+1 and subsequent L heights all1; prime labels p_j=1+2^j(2^h-2), 0<=j<=h-1.
h must be prime. h=3,5,7 gives composite p_2=25,121,505. For h>=11 the ten labels j=0,...,9 exceed11; ord_11(2)=10 implies 2^h-2=0 mod11, else one label divisible by11. Thus 10|(h-1), and x=2^((h-1)/5)>=2. The label p_(h-2)=x^10-x^5+1 has the proper divisor x^2-x+1 (mod it x^3=-1, x^6=1, x^10=-x, x^5=1-x). Contradiction. This rederives earlier pure-minus arithmetic without any restriction on repeated alphabet or mod3.
Consequently Q_->1 at every prefix: nonempty processed ideal has nonempty frontier, and empty ideal with Q_-=1 would be the excluded pure packet.

## 3. Global quadratic defect theorem

For every proper binary prefix of every UPN with a=2s, s odd>=5, **4d^2>2^k and d>=3**. No ordering, charge, vertex-count or depth hypothesis.
Q_->1 and Q odd imply Q>=3, hence k>=1 since Q/2^k<=2. d is positive odd. If g>1/4, 4d^2>=4d>2^k. Otherwise put R_i=Q_i/2^k_i. R_->=1-epsilon+eta, R_+>=1+epsilon+eta, R_-R_+=1+g. Both ratios <2 since epsilon<=1/4 and g<=1/4. Q_->1 and R_+>1 force k_-,k_+>=1: an exponent <=0 with integer numerator >=2 gives ratio>=2, numerator1 gives ratio<=1 or>=2.
Write r=R_- -1+epsilon, t=R_+ -1-epsilon; both positive. Then
 g+epsilon^2=(1+epsilon)r+(1-epsilon)t+rt.
If k_->=L, 2^k_- r is positive integral. If k_-<L, epsilon 2^k_-<=1/2 and Q_--2^k_- is integral >-1, nonzero by oddness. Thus always r>=2^-k_-. Similarly t>=2^-k_+ for k_+>=L; otherwise t>=2^-k_+-epsilon>=2^(-k_+-1) and t>=epsilon.
Some remaining p<=A_+, so g>1/A_+ and epsilon^2=2^(1-s)<(41/16)g since A_+/2^s<=41/32.
If k_+>=L, weighted AM-GM gives g+epsilon^2>2 sqrt(1-epsilon^2)2^-k/2>=sqrt(15)/2*2^-k/2. Left side <(57/16)g and (57/16)^2<15, so g>2^-k/2/2.
If k_+<L, g>(1-epsilon)t-epsilon^2>=epsilon(1-2epsilon)>=epsilon/2, hence epsilon^2<2epsilon g<=g/2. Also g+epsilon^2>2^-k_-+(3/8)2^-k_+>=sqrt(3/2)2^-k/2. Thus g>(2/3)sqrt(3/2)2^-k/2>2^-k/2/2. Both cases give the quadratic bound, stronger than the intermediate cubic estimate.
If d=1, strict inequality implies k=1,Q=3. Q_->1 implies Q_-=3,Q_+=1; R_+>1 forces k_+<=-1,k_->=2, contradicting R_->3/4. Hence d>=3.
For good d<=D2^(alpha k), D>=1, 0<=alpha<1/2, every proper good k<K0=(2+2log2 D)/(1-2alpha). In particular D=1,alpha<=.30 gives k<5 and d<=2^1.2<3: no proper good prefixes.

## 4. Bad-run consequences, exact single-five setting

Let r=|D2|, G=number of good proper prefixes (empty counted), J=overlapping consecutive triples of bad proper prefixes. Strictly increasing k gives G<=G0=ceil K0; the at most G+1 bad runs contribute sum max(0,l-2)=J, so r<=J+3G+2. D=1,alpha<=.30 gives J=max(0,r-2), independent of ordering. Bounded J bounds r in the signed branch with no leaf or exception hypothesis.
Use the inherited first-good Matveev estimate from ../exceptional-defect-checkpoints-20261209/PROOF.md sec3 at the actual terminal prefix m=r (f=1, D=1, alpha=.15 in that estimate). If J<=J0, set M=J0+3G0+2, C_M=ceil log2(4 max(1,M)), r0=2(M+1), L0=2*10^12(2+6r0), M0=1+L0+C_M, A0=L0 M0^M, Xstar=max(2,4A0^2). Inherited X<Xstar and Y<3Xstar, then inherited elementary terminal jump (alpha=0,D=1) gives a<=2^M(3Xstar+C_M)+1. Both child counts are bounded conditionally since total ordinary count<=a by exact 2-valuation. This does not bound J universally. Same conditional finiteness for a fixed repeated alphabet using its inherited Matveev estimate; moving alphabet not covered by that finiteness implication.
Quantitatively exact single-five X<=Y/2<=a/2,r<=a. The inherited final bound .85 a<=1+L(1+L+C_r)^r with L=2*10^12(1+ceil log2(3X)), C_r=O(log a), implies r>=(1-o(1))ln a/ln ln a along an a-divergent signed family. Same lower bound for J at fixed D,alpha; some bad run length >=(r-G0)/(G0+1) diverges. At fixed X the inherited Fibonacci terminal estimate gives r>=log_phi a-O(log log a). Necessary escape, not contradiction.

## 5. Base-packet dichotomy

For a prime source beta^N+1 with N=m*t0, t0 odd>1, m>=1, let A_+=beta^m+1, A_-=(beta^N+1)/A_+, scales m,N-m. Assume Q_->1,k>=1. If the base packet still has an unprocessed vertex, **4d^2>beta^k**. Proof g>1/4 trivial by integral d. Else epsilon=beta^-m<=1/2, R_->1/(1+epsilon)>1-epsilon, R_+>1+epsilon, g>1/A_+=epsilon/(1+epsilon), hence epsilon<(3/2)g. Both ratios <2, so k_i>=1. Same lattice estimates r=R_--1+epsilon>=beta^-k_-, t=R_+-1-epsilon>=beta^-k_+/2 (if k_i<m use epsilon beta^k_i<=1/beta<=1/2, coprimality). Thus g+epsilon^2>=r+t/2>=beta^-k/2 by AM-GM; epsilon^2<(9/4)g^2<=(9/16)g, yielding g>(16/25)beta^-k/2>beta^-k/2/2.
In single-five binary a=b*u with b=2^v2(a)>=4 and u odd>1, Q_->1 throughout by prior pure-quotient closure (../pure-quotient-closure-20261209/PROOF.md). An empty pure quotient of baseline b>=3 is impossible. No e,u bound. Once base packet complete Q_+=2^b+1, d=-2^k mod (2^b+1). For j=k mod2b<b residue 2^b+1-2^j>=2^(b-1)+1; for j>=b residue 2^(j-b), even unless j=b. Since d odd, d<2^(b-1) forces d=1,k=b mod2b. This last congruence holds for arbitrary repeated alphabets if base complete.
Combine: a good k>=K0 with alpha k+log2 D<b-1 must have completed base and d=1,k odd multiple of b. Such proper prefix is an exact smaller UPN by replacing the binary source with Q=2^k+1, all other special exponents unchanged. Unique supply and charge conserved; in single-five same e,X,Y, same dyadic layer, all literal H2 hypotheses preserved (odd a residue exclusions automatic for even k). Not a prohibition of incomparable smaller exponents. For fixed u>=3 and alpha*u<1, at sufficiently large b all proper good k beyond K0 among <=(u-1)/2 exact odd multiples of b. Thus bounded J again gives conditional finite a via sec4 with extra (u-1)/2 good count. u=1, moving u, arbitrary J and the moving-alphabet Q_->1 premise remain open.

## 6. Previous affine terminal degeneracies

For terminal f=1 in ../affine-dependent-antichain-20261210/PROOF.md sec1, even-m first equality A=R d implies d=1 by gcd(A,d)=1. Odd-m remaining equality P=R' d_s implies d_s=1 by gcd(P,d_s)=1. Both are actual proper prefixes in the terminal application, impossible by signed theorem. Constant equality f=CR gives C=R=1, each offset R_i=1 means single binary row (a connected component with internal inserted child has offset>=3 since the top multiplier is even and child product is strictly less than uncorrected product). The previous independent theorem covers that case. No claim about arbitrary nonterminal degeneracies or B_i=1 components.

## 7. Verification and status

Python standard-library check.py executed twice, byte-identical check.log; 100038 signed and 74794 base arithmetic profiles, 90900 completed-core residues, 167 prime-height controls, 32767 bad-run words. 5 known UPN identities, 35 actual signed proper prefixes, 4 actual incomplete-core and 1 complete-core low-defect prefix. Known examples outside literal H2; synthetic data are not H2 witnesses or all-size proofs. Prior affine independent.py replay exactly matched prior stdout. Lean/Lake absent locally; report-only arithmetic draft, no active import, kernel, axiom, official checker or submission. No new official closure or universal a,L,K,J cap. Remaining: exclude unbounded bad runs for signed branch, incomparable d=1 prefixes in high-dyadic branch, u=1, moving u, odd a and arbitrary repeated alphabet. No percentage claim.

Sources: https://github.com/lefttosolve2/open-math-agents/pull/169273 ; https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; inherited Matveev theorem as cited in its report.
