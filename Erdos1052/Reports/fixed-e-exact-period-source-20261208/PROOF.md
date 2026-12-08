# Exact periodic source factorization and residual-charge obstruction

2026-12-08 JST. Status M/C/O: paper proof, exact finite regression, general fixed-e finiteness and H2 OPEN.

## Continuity and scope

Start ledger 2868c3efc7be5ef0ec8eda0d4f23261540bf882b retrieved in full (5011 lines, 1,569,552 characters). Target declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985 reread, unchanged including both e parities and all exclusions. Compared previous periodic-phase reduction, joint valuation cone, direct-source cluster, branched/multiray returns, zero-charge quotient, terminal-ray return (immutable blob 80e2c350a0ea03d7bf28d934763643b2cf2ced6b). The single-ray exact return mechanism, prime-quotient factorization and canonical return word are related to prior work; the main new deduction here is the simultaneous residual inequality using *actual* source roots, positive middle terms and normalized dyadic deficit, including arbitrary input subtrees and no sign assumption on mu. Not an archive-wide independent reproof or literature priority claim. Public #1052 currently listed OPEN at https://www.erdosproblems.com/1052; external working report https://www.erdosproblemaday.com/report/1052 and classical Subbarao-Warren DOI10.4153/CMB-1966-018-4 (bibliographic information) checked. Previous literature audits retained; no new deep external theorem used.

## 1. Exact source identities

Assume positive a,e and exact E:
(2^a+1)(5^e+1)prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
P distinct primes outside {2,5}. Ordinary valuation one gives disjoint source forests D2,D5. For complete subforests write H=sum v2(p+1), W=sum v5(p+1), F=prod(1+1/p). Put c=v5(2^a+1), X=e-W(D5), Y=H(D5). Then H(D2)=a-Y, W(D2)=X-c, X<=e, Y>=1 and F(D2)=5^X/[2^Y(1+2^-a)]. Write l(w)=floor log2(5^w), including l(0)=0; Y=l(X), since 1<5^X/2^Y<2 by the two-source identities.

Choose r>=1 DISTINCT true binary roots q_i, each with an actual pure unary top block of k_i>=1 repetitions of an arbitrary positive integer word of own heights. Each block row has no side children or 5-charge. Its starting prime p_i is below the block, and its COMPLETE intrinsic input subtree has H_i,W_i; no assumptions about this subtree's structure or size. Distinct input subtrees disjoint automatically. Period map f_i(p)=A_i p-B_i, A_i=2^s_i with s_i the sum of one word's heights, B_i=sum of the suffix powers of 2, odd, 1<=B_i<=A_i-1. Let y_i=k_i s_i, D_i=(A_i-1)p_i-B_i>0. The previous condition mu_i=v2(D_i)-H_i>=0 need not be assumed in the new theorem: use
u_i=min(H_i,v2(D_i)), d_i=H_i-u_i>=0,
T_i=H_i+y_i, t_i=u_i+y_i=T_i-d_i, delta_i=D_i/2^u_i positive integral.
Thus delta_i<(A_i-1)2^d_i5^W_i by p_i<=2^H_i5^W_i, and
(A_i-1)q_i=2^t_i delta_i+B_i.

Residual C0 consists of all other complete true-root components, H0,W0 its charges, Q0 product of its true roots (1 if empty), R=5^c Q0. Put
S=sum_i s_i, T=sum_i T_i, D=sum_i d_i, W_A=sum_i W_i, m=min_i t_i,
L=prod_i(A_i-1), B=prod_i B_i.
Then
a=Y+H0+T, X=c+W0+W_A, R=2^H0 5^(X-W_A)/F(C0)<=2^H0 5^(X-W_A).
The exact source equation is
**R prod_i(2^t_i delta_i+B_i)=(2^a+1)L.** (E1)
No approximation or periodic limiting model is used.

## 2. Simultaneous residual charge: theorem

Constant difference C=RB-L is divisible by 2^m from (E1), since a>=m.

If C!=0 and m>=S, then C>-L>-2^S>=-2^m, so C>=2^m. Therefore
**RB>=L+2^m, R>2^(m-S), H0>=m-S-l(X-W_A).** (E2)
Combining with a=Y+H0+T and l(X)>=l(W_A)+l(X-W_A) gives
**T+m<=a+S-l(W_A).** (E3)
If C!=0 and m<S, (E3) holds immediately from T<=a-Y and Y>=l(W_A). Thus (E3) holds for EVERY nonresonant group, with no size assumption on m.

If C=0 and r>=2, divide (E1) by R, use L=RB, expand the product and remove the common constant B. Dividing by 2^sum t_i yields the positive integer identity
B 2^(a-sum t_i)-prod_i delta_i
 = sum_(empty != J proper subset of [r])
    (prod_(i in J) delta_i)(prod_(i notin J) B_i)2^(-sum_(i notin J)t_i).
Every term on the right is positive. The left is an integer because a-sum t_i=Y+H0+D>=1. The right is strictly less than 2^-m prod_i(delta_i+B_i) < 2^(S+r+D-m)5^W_A. Hence
**m<=S+r+D+l(W_A).** (E4)
In particular if m>S+r+D+l(W_A), then C!=0 and the exponential residual cofactor bound (E2) must hold. For all r>=2, irrespective of C,
**T+m<=a+S+r+D**; also **T+min_i T_i<=a+S+r+D+max_i d_i**. (E5)
For all nonnegative mu_i, d_i=0 and this becomes T+min_i T_i<=a+S+r. These are all-r bounds, no bound on the count, sizes, depths or complexity of input or residual trees.

## 3. Single-block constant cancellation: actual descent and no repeat

Suppose r=1 and RB=L=A-1. Then (E1) gives delta=B*2^(a-t). With b=a-ks=Y+H0+H>=2, input p=(2^b+1)/R and every actual period endpoint p_j=(2^(b+js)+1)/R. Removing the top block leaves an exact positive E with same e,X,Y, since only pure rows removed, ordinary supply preserved, and R p=2^b+1. Do not claim all literal H2 filters automatically pass to b.

R=1 implies B=A-1, hence every word height=1 (binary suffix powers uniquely determine word). Then p=2^b+1 prime forces b even, but first row 2p-1=2^(b+1)+1 composite, contradiction (b=1 would produce forbidden 5, also b>=2 here).

R>1. Consecutive endpoints p,p_1 are distinct primes, gcd(2^b+1,2^(b+s)+1)=R. The elementary plus-power gcd identity gives g=gcd(b,s), R=2^g+1, b/g odd and s=2g m0 with m0>=1. Hence
B=(2^g-1)sum_(j=0..m0-1)2^(2gj).
The binary ones occur in g consecutive positions per 2g block; suffix-power gaps uniquely recover the actual period word as m0 copies of the primitive word (g+1,1,...,1) (g-1 ones). Every primitive-cycle endpoint is actual prime (2^(b+2gj)+1)/(2^g+1) for 0<=j<=m0 k. Its odd index v=b/g+2j must be prime >=3: index1 yields label1; an odd composite index yields a proper geometric-quotient divisor.

If an odd prime ell divides g, choose one of the first two distinct prime indices v with v!=ell, put g=ell u. Polynomial (Z^v+1)/(Z+1) divides (Z^(ell v)+1)/(Z^ell+1): modulo the former, (-Z)^v=1 and multiplication by ell permutes the v residue exponents in the alternating sum. Evaluation at 2^u gives a proper integer divisor of the corresponding endpoint (strict size follows from x^(v-1)/2 < (x^v+1)/(x+1) < x^(v-1) for x>=2). Contradiction. Thus g is a power of 2.

If m0 k>=2, the first 3 consecutive odd indices must be prime, hence are 3,5,7. For g>=16 (dyadic), each primitive block from p has labels
q_l=1+2^l(2^g p-1), l=1,...,g.
All labels exceed 11. Since ord_11(2)=10, if 2^g p-1 is nonzero modulo 11, one of the first ten labels is divisible by 11. Otherwise all are 1 modulo 11, including endpoint p'. At the next primitive block 2^g p'-1=2^g-1 mod11 is nonzero since 10 does not divide dyadic g. Contradiction. For g=1, b=3g and the first three endpoints 3,11,43 would give R=3 and an ordinary source factor 3 repeated in descendants of 43; violates unique supply. For g=2 the first endpoint is 205=5*41; for g=4 the first internal label is 7711=11*701; for g=8 the initial p=65281=97*673. All excluded. Therefore
**C=0 with r=1 forces k=m0=1, s=2g, R=2^g+1 with g dyadic, and b/g, a/g consecutive odd prime indices.** (E6)
This rederives the no-double-return restriction in the particular pure-period setting; related prior terminal-ray return theorem is credited. No large repeated-period resonance can occur in ANY positive E, without a bound on e. Exact descent when k=1 is not automatically excluded.

## 4. Consequences for genuinely repeated top blocks

For any single selected block with k>=2, the constant difference is nonzero by E6, and m=t>=s, even when mu<0. Hence
**2T_i<=a+s_i+d_i-l(W_i),**
or equivalently **H_i+u_i+(2k_i-1)s_i+l(W_i)<=a.** (E7)
For mu>=0, the full subtree charge of any genuinely repeated top block satisfies T_i<= (a+s_i-l(W_i))/2; it cannot consume most of a with s_i=o(a).

More generally E5 applies to every group of >=2 such true-root blocks. With fixed e, if selected groups have r bounded, each k_i->infinity, every T_i>=epsilon*a, and D=o(a), then S<=T/min k_i=o(a), and E5 implies limsup (T+min T_i)/a<=1. In particular finitely many macroscopic genuinely repeated top blocks with small dyadic deficit cannot cover a-o(a). More quantitatively when m>S+r+D+l(W_A), (E2) forces H0>=m-S-l(X-W_A), not merely the earlier logarithmic-in-repeat-length lower bound. No assumption that Q0 bounded. This is an exact source arithmetic strengthening.

For ANY collection with k_i>=2 and arbitrary r>=1, set K=S+r+D+Y+max d_i, actual initial residual H0. From any nonempty subset J of remaining blocks, either C!=0 and m_J<=S_J+H0(current)+Y (also if m_J<S_J), or C=0 with >=2 blocks and m_J<=S_J+r_J+D_J+Y by E4. Single-block C=0 impossible. Thus at least one full T_i<=H0(current)+K. Remove it from selected group and add its entire complete tree to residual; then H0(new)<=2H0(current)+K. After r steps,
**a<=Y+2^r H0+(2^r-1)K.** (E8)
This bounds a given period total heights S, dyadic deficits D and residual height H0; r<=S. No bound on input-subtree size, number of vertices, leaves, branch count, or repetition count assumed in E8. In particular D=0 (all mu>=0) gives a cap depending only on e,S,H0. It is NOT an e-only bound. No proof every actual forest admits such a covering with uniformly bounded S,D,H0; general nonperiodic growth and arbitrary distributed root masses remain. General fixed-e finiteness, H2 and #1052 still open.

## 5. Verification

Exact Python/SymPy audit executed twice after corrections, byte-identical outputs (verification.json). Primary finite checks: 1799 exact source identities/constant congruences, including 1794 artificial integer factor models and 5 genuine local source/block combinations; 330 constant cancellations (142 single,188 positive-middle); 208 residual lower-bound checks; 72 local source indices tested,6 admissible,5 phase-compatible,4 actual root-period descriptions,4 genuine single nonresonant,1 genuine pair,3 known E outside H2. 96 canonical-word checks,512 affine/gcd checks,208 composite-index factors,366 odd-factor quotient obstructions,4960 mod11 controls,4 small dyadic double-return controls,2 local three-prime endpoint arithmetic cases (not actual double returns in E). All genuine examples in regression have k=1; zero actual H2 or genuine single-descent witnesses. Counts overlap. First code attempt incorrectly used cumulative step j in an already-updated exponent; fixed to increment by exactly 2g at each iteration and reran. Mathematical proof uses fixed increments. Synthetic coefficient controls are not claimed prime trees or E witnesses. No proof by finite testing. Local lean/lake absent; no new kernel/axiom check, no official submission, assignment/lease/automation/old-repository change. No completion-percentage increment.
