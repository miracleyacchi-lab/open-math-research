# Separated unary return charge budget (2026-12-13)

Elementary paper theorem, no Lean/kernel/checker or official closure. Exact target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, R2 children, both e parities and 8|e sibling. Official main parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and R2 blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6; PRs #42923 and #169273 merged reductions, not child proofs. Initial research head 917c6e72563e6b275eed63ed08bdabba93377ef6. Prior two-root-switch-20261209, two-block-switch-20261209 and exceptional-defect-checkpoints-20261209 credited. Here only four endpoints are controlled; arbitrary intervening rows, not a pure stretch.

## Exact source history
For any UPN, choose hubs containing 2, all repeated odd prime bases and at least one odd prime factor. A UPN cannot be odd or a power of 2 by prod(p^f+1)=2n. The other primes are ordinary odd exponent-one primes. Each ordinary prime has exactly one supplier and ordinary children are smaller. Ordinary forests are thus uniquely assigned to hub sources. Fix a hub beta with component beta^f. Let M be total foreign-hub transfer product in its source row and all its ordinary descendants. Each ordinary row z+1=H u J0 has H=beta^h, u foreign transfer, J0 product of ordinary children. Set Y=f-sum h. Cancellation gives T=M/beta^Y=(1+beta^-f)F(full), F(S)=prod_{p in S}(1+1/p). Another hub exists, so 1<T<2 and Y>=0. For downward-closed bottom-up prefix S, C=M/prod_{z in S}u(z), R=product of frontier vertices, k=Y+sum_{z in S}h(z), Q=CR=beta^k T/F(S), d=Q-beta^k>0. Initial Q=M, final Q=beta^f+1,d=1. A row updates Q'=H Q-A=A p and d'=H d-A with A=(C/u)(R/J0)>0. Integers throughout, h=0 allowed for odd beta.

## Four-endpoint theorem
A separated unary return is ordinary p created in row i and consumed in row j>=i+2 as the only ordinary child of its parent. Birth can branch. No intervening row touches p. Let d0,d1 be defects before/after birth, d2,d3 before/after consumption. U=beta^k just after birth, V=beta^(intervening own height), H,J own powers at birth/consumption, u foreign transfer at consumption. If all four defects are in [1,D], D>=1 integer, then

**U <= 128 u^2 D^8.**

A=H d0-d1>0, B=J d2-d3>0, Ap=U+d1, uBp=UV+d2. At least one intervening row subtracts a positive integer, hence E=Vd1-d2>0. Thus p(VA-uB)=E, p<=E<VD, U<AVD, H<=p+1. No restriction on intervening defects.

Power-gap lemma: for beta>=2 integer, integers c,d in [1,N], z integer, R=beta^z c/d and |R-1|<1/(2N), necessarily R=1. If z>=0 the denominator is <=N; otherwise R>1/2 gives denominator beta^-z d<2c<=2N. A nonzero integer numerator difference is at least one.

Suppose U>128u^2D^8. Put rho=uB/(VA); 0<rho<1, 1-rho=E/[V(U+d1)]<=D/U. For R1=uJd2/(VH d0), |R1-1|<=D/U+uD/(VH)+D/H<=2uD^3/U+D/H, using V>U/(AD), A<=HD. If H>8uD^2, the bound is <1/(2uD); gap lemma (N=uD) gives uJd2=VH d0. Now VA-uB=u d3-Vd1>0, so p<=E<Vd1<uD and H<=p+1<=uD, contradiction. Thus H<=8uD^2 and A<=A0=8uD^3.

For R2=uJd2/(VA)=rho+u d3/(VA), |R2-1|<=D/U+uD/(VA)<=2uD^2/U<1/(2A0), as VA>U/D. Gap lemma N=A0 gives uJd2=VA. Then E=p u d3 and A V d1-u d3 U=A d2+u d3 d1=Cstar, with 0<Cstar<=9uD^4. Both U,V powers of beta, so min(U,V) divides Cstar. Since U>Cstar, V<=Cstar, yet U<AVD<=72u^2D^8, contradiction. QED.

## At most two high returns
In ANY such source history, at most two separated unary returns have four defects <=D and U>2^23 D^24. For each, u^6>=U^3/(2^21 D^24)>4U^2, hence u^3>2U>=2 beta^Y>M. Consumption rows distinct and their transfers' product divides M. Three would force product>M. No cap on M or intermediate defects.

Let J_D count prefix states with d>D, R_D count ALL separated unary returns above the high cutoff (including bad endpoints). Each but at most two has a bad endpoint. Each prefix adjacent to at most two rows, each row birth and unary consumption of at most one return each. Thus R_D<=2+4J_D. This is a lower bound on necessary bad states, NOT an upper bound. Consecutive unary steps, branching consumers, leaves without ordinary unary consumer may escape count. R_D is not official K. No forced return count, no uniform a/e/L/K/M cap or official closure.

Single-five binary source M=5^X, u=5^w: w >= (k-7-8 log_2 D)/(2 log_2 5). Pure w=0 implies k<=7+8 log_2 D. Five-source M,u powers of 2, U=5^k and h=0 permitted. Both e parities and sibling apply, arbitrary moving hub sets too. No leaf/depth/branching/charge/alphabet upper bound. Remaining obstacle: force relevant returns or cover consecutive runs and leaves, and control bad states. Existing fixed-D/J envelope theorem does not supply those unconditionally.

## Verification
Independent local Python Fraction and Node BigInt tests twice matched: actual histories 1150, actual returns 2612, actual rows 7476 (five known UPNs, allowed hub sets, all topological orders); synthetic boundary cases 33134, gap checks 25532, leading equality 606, small-cofactor equality 756. Synthetic cases not H2 solutions. Compact replay included here is an additional independent boundary regression; finite tests not proof of high threshold. No external theorem invoked. No Lean environment, formal checker, submission or merge. Full official tree/lease/other proofs and archive-wide priority not verified; no exact 50/30/20 accounting.
