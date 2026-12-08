# Grouped exponent gaps above arbitrary frozen cores, with count-independent error
2026-12-08 JST. Status M/C/O: mathematical proof and finite exact regressions; general fixed-e finiteness and H2 remain open.

## Continuity and scope
Start ledger 6ea84985d9443ec32f2a2954ba60322a99089e52 (5030 lines, 1578827 characters) retrieved. Interrupted preceding exact-period-source proof and audit are present, proof blob f2cb3f24bed749696f64e58f15343d8182dfbc5b; prior two-source-compressed-gap proof blob 9df6625e88152197adc2e4e01817b1059bc81dae checked. Targeted ledger comparison with grouped direct-source rank, five-source grouped low-height gap, primitive packet gaps, nested unary grammar, periodic valuation cone, exact periodic residual bounds, and adaptive alphabet. Exact H2 declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985 reread unchanged, both parities of e and all filters. LEDGER_SOURCE, RESEARCH_WORKFLOW, VERIFICATION retrieved. Not a reproof of entire archive or worldwide-priority claim. Public Erdős Problems #1052 https://www.erdosproblems.com/1052 and Formal Conjectures research-open checked; working report https://www.erdosproblemaday.com/report/1052 has the classical fixed-number-of-components literature audit. No new deep external theorem used. The new contributions are the arbitrary frozen core, multiplicity-sensitive sorted coordinates for compressed constant runs, count-independent approximation via intrinsic prime tails, and resulting local lower budget and explicit product bound. Earlier gap and grouped-height methods are credited, not counted as new.

## 1. Statement
Assume any positive a,e and exact E
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
P distinct primes other than 2,5. Ordinary supply is unique, giving complete disjoint forests D2,D5. Let c=v5(2^a+1), X=e-W(D5)=c+W(D2), Y=H(D5), H(S)=sum_(p in S)v2(p+1), W(S)=sum_(p in S)v5(p+1), F(S)=prod_(p in S)(1+1/p). Then H(D2)=a-Y, F(D2)=T/(1+2^-a), T=5^X/2^Y, 1<T<2, Y=floor log2(5^X)>=2X, X>=1, X<=e. The five-source nonempty and both source-corrected abundance factors >1 follow from the exact identities.

Take ANY downward-closed subset C of D2, including empty and whole D2. Its internal structure is unrestricted and is kept fixed. Partition the upper complement into individual rows and arbitrary disjoint pure constant-multiplier unary blocks of length ell>=3 and multiplier 2^h. Blocks may start just above a core root or an individual/other block endpoint. No side children in block rows. No requirement that all eligible constant runs be compressed, no periodicity of the overall sequence. Mark all rows outside the chosen blocks individually. Define coordinate multiset: h of each individual row, h and y=h*ell for each compressed block. Equal actual positive integer values z_1<...<z_d have multiplicities m_i. Let
A_0=Y+H(C), A_j=A_0+sum_(i<=j)m_i z_i, P_j=prod_(i<=j)(1+m_i), P_*=P_d.
Empty multiset gives P_*=1. The actual H(D2 minus C) counts row h and block y, NOT block h a second time; hence a<=A_d.

**Theorem M1. For every occupied level z=z_j and A=A_(j-1),**
2^(z-A) < 64(z+X+1), z < A+12+log2(A+1).
In particular,
**a <= 2 P_* (H(C)+Y+12+log2 P_*).**
No bound assumed on C size, upper forest topology, heights, number of pieces, block lengths, or number of distinct levels. This is a structural upper bound, not an e-only one.

## 2. Intrinsic uniform tail
In any complete ordinary-prime forest of total five-charge <=X, select one child at each internal vertex. Selected edges partition it into disjoint ascending paths starting at distinct leaves. Successive labels satisfy q-1>=2(p-1). For b>=1 the sum of reciprocals on each path beyond 2^b is <=2/2^b; its entire sum if its leaf is 2^h-1, h>=2, is <=4/2^h. There are at most b-1 pure leaves with h<=b, at most one pure leaf for each h>b, and at most X charged leaves. Therefore
**sum_(p>2^b)1/p <= (2b+2+2X)/2^b.**
This elementary tail bound specializes the inherited distinct-smooth-leaf path argument to bounded five-charge. It does not require a leaf or width bound. Also sum_(p in D2)1/p<=F(D2)-1<1.

## 3. Simultaneous large-coordinate limit and rational gap
Fix a level z of the multiset. Freeze all coordinates <z at their original values, increase each >=z to infinity (e.g. add the same real t). A block base h<=y remains so, since both move if h moves and y cannot stay fixed while h moves. The deformation need not preserve primality, integrality, number of expanded rows, or source equation. It is used only to define a rational comparison number.

A block from input p to q has
A=2^h, V=2^y, theta=1/(A-1),
q=V(p-theta)+theta, block abundance Vp/q=p/(p-theta+theta/V).
Both are the exact affine constant-run identities. During the positive real deformation labels are nondecreasing (theta nonincreasing, V nondecreasing) and at least their original positive values; each piece's output either stays fixed or grows unboundedly. For a single row, q=2^h5^w prod_children p_i-1. For a run whose base increases, y increases, hence its output grows; if its input increases, output grows too. A fixed piece has all its input pieces fixed.

Let C_* be the downward-closed subset of original primes consisting of C, fixed individual rows and fully fixed blocks. A block with fixed input and fixed base h but growing y is called active. Its input p is a distinct root of C_* by unique supply. All other growing pieces contribute factor 1 to the limiting abundance; fixed pieces contribute their original abundance factors. Let I be the active inputs, R_* product of roots of C_*, R_other product of roots not in I. The comparison number is exactly
G=F(C_*) prod_(i in I) p_i(A_i-1)/[(A_i-1)p_i-1]
 =2^H(C_*)5^W(C_*) N/D,
N=prod_(i in I)(A_i-1),
D=R_other prod_(i in I)((A_i-1)p_i-1).
Both N,D are positive integers. If active nonempty, actual length>=3 forces h odd (even h gives q->q-1 mod3 and hits0 in <=3 steps, all outputs>3). Odd h forces p=1 mod3 (0 or2 hits0 in <=2 steps). Thus 3|D but 3 does not divide N. Since 3 is outside {2,5}, G cannot equal T. If no active and C_* nonempty, F(C_*) has an ordinary root in its reduced denominator, also G!=T. Empty core and no active gives G=1<T.

Every active input factor replaces p by (A-1)p-1 in the denominator, so
D<=R_* prod_(i in I) 2^h_i <=2^[H(C_*)+sum_(i in I)h_i]5^W(C_*).
The last inequality is exact telescoping F(C_*)>=1. Let A0=Y+H(C)+sum_(coordinates <z) coordinate. Fixed core charges and active fixed base h are included in this sum, without undercounting (some base charges may be counted extra); W(C_*)<=X. In the difference |5^X D - 2^[Y+H(C_*)]5^W(C_*) N|, nonzero integer numerator divisible by 5^W(C_*). Therefore the rational gap is
**|T-G| >= 5^W(C_*)/(2^Y D) >= 2^-A0.**
This removes the extraneous factor exponential in X from the rational gap and involves only the fixed lower height and low grouped coordinates.

## 4. Approximation independent of the number of pieces
For z>=3, each original label that grows in the comparison is >=2^z-1 by induction through the marked rows and blocks, since its large initiating h or y is >=z. The original high labels therefore lie above 2^(z-1). For individual growing row the absolute log ratio of original abundance factor to limit is <=1/p. For run with growing input p it is <=1/(p-1)<=3/(2p). Input labels of disjoint runs are distinct (though one may also be a marked row); each type contributes at most one copy per label. By section 2 the aggregate of these two classes is <=10(z+X)2^-z. For fixed input and growing base, theta<=2^(1-z), log factor <=theta/(p-theta)<=3*2^-z/p. For fixed input and active run, ratio of limit to original =1+theta/[V(p-theta)], so log ratio <=2^-z/(p-1)<=3*2^-z/(2p). Combined fixed-input contributions <=3*2^-z by distinct inputs and sum 1/p<1. All fixed pieces exact. Consequently
**|ln(G/F(D2))| <= epsilon=12(z+X+1)2^-z**.
If epsilon<=1/2, exp(epsilon)-1<=2epsilon and F(D2)<2 give |G-F(D2)|<=4epsilon. Since some actual coordinate is z, a>=z (a counts y>=h for each block), and |T-F(D2)|<2*2^-z. Thus |T-G|<64(z+X+1)2^-z. Combine with rational gap to get 2^(z-A0)<64(z+X+1). If epsilon>1/2, then 2^z<24(z+X+1) already gives this. For z=1,2 it is automatic since A0>=Y>=2. This covers all levels, not just a subsequence or large z.

Since X<=A0/2 and A0>=2, at z=2A0+24 we have 2^(z-A0)>64(z+X+1) by 2^A0>=A0+1, and the ratio of left side to right side increases with integer z. Thus z<2A0+24. Substitution gives z<A0+12+log2(A0+1), using 64(2.5A0+25)<=4096(A0+1). This proves M1's local bound.

## 5. Grouped recurrence and consequences
A_j <(1+m_j)A_(j-1)+m_j(12+log2(A_(j-1)+1)).
Divide by P_j and sum. The coefficients m_j/P_j telescope as 1/P_(j-1)-1/P_j. As all A_j<=A_d,
A_d/P_* <= A_0+12+log2(A_d+1).
Put x=A_d/P_*, B=A_0+12+log2 P_*. Then x<=B+log2(x+1). Since B>=14 and log2(x+1)<x/2 for x>=6, x<=2B. Hence the advertised bound. If no upper pieces, a=A_0 and the bound holds directly.

New local consequence: for every integer L>=1 with some compressed coordinate >=L, apply the first local inequality to the smallest such z. The function t-log2(64(t+X+1)) is increasing for t>=1, so
**H(C)+sum_(coordinate < L) coordinate > L-Y-log2(64(L+X+1)).**
All high pieces may be numerous; the lower-charge budget is independent of their count. A large upper coordinate cannot be paid for just by other equally large coordinates. Unlike treating all doubling rows individually, a long constant run contributes only its base height and total height; small budget can count the base without counting the entire long run.

If M=sum m_i and d>=1, P_* <=(1+M/d)^d<=2^M. Thus for fixed e and bounded H(C), a<=O_e(P_* log(2P_*)) and log2 P_*>=log2 a-log2 log2 a-O_e(1) along an escaping sequence. For fixed d this implies M=Omega_(e,d,H(C))((a/log a)^(1/d)). More generally, H(C)>=a/(2P_*)-Y-12-log2(P_*); if P_*<=a^theta for fixed theta<1 and fixed e, the lower-core charge is Omega(a^(1-theta)). This is not a proof of bounded multiplicities. If all multiplicities equal one, bound becomes O((H(C)+Y+d)2^d), improving the conditional threefold gap estimate in the corresponding binary-only setting. If upper constant-run description count is bounded and H(C) bounded, a finite cap follows (related earlier qualitative results retained). No claim all arbitrary upper structures have such description. In particular cannot infer general fixed-e finiteness or original H2; arbitrary nonperiodic branching and unbounded level count/multiplicity are open. No completion-percentage increment.

## 6. Verification
Local actual Python/SymPy 1.14.0 audit.py executed twice, identical JSON output via cmp. Counts: 3 known exact E outside H2, 40 downward-closed binary cuts, 80 exact E representations and bound checks, 148 actual group-gap checks, 350 local genuine forest controls, 13 local long-run controls, 443 total representations, 986 exact rational limit/gap checks, 13 active-run limit checks, 26 run telescopes, 441 uniform tail controls, 17 small-error controls, 499 threshold controls, 5000 exact recurrence controls. Counts overlap. Local long runs are genuine distinct prime successor rows with local closure, not actual E/H2 witnesses; no extrapolation from finite tests. SHA256 audit.py 99c01fc2a047bcaab041ec6e3efc402d2c63a7a83c02065106fdda6496bdf2a4; verification.json a1b8ffbe2c5c9cbf41671461a4143f67c0ac7d96d6b657b1a91cae6311ccbb65. Local Lean/Lake unavailable, no new kernel/axiom audit. No official checker/submission, old repo, assignment/lease or automation change.
