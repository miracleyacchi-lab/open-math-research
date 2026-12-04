# Global grid token transport: arbitrary mark counts and a perfect family beyond every bounded-batch orientation

2026-12-04 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical. Starting ledger blob 85e5c9806250148b257ff9d212325998fbd0f820; recorded original source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Read VERIFICATION.md, RESEARCH_WORKFLOW.md, common-row-growth (61936116b83bcfb5a3223832a0f13b41240b7511), uniform-common-row (149c1c3dbebe24bd2fdc6dfbbcfe1db0ef54b909), source-star-routing (58e2f1090906d63f26ec177e210e3c784759ad1a), repeated-mark (33d356ede2d77bcf5224c6f5ee95c29851832ba4), and double-mark-path (1a5d0ea07a6f72635833476f0e1c57b1f7f09acc). The earlier two-sided saturated chart is already in the ledger; it is NOT claimed as new. This proof replaces its common spare directions by independent first-axis perturbations and ordered second-axis token directions. It directly uses all r marks, including repeated rows and columns, without a spare row or column. It does not depend on any unproved previous geometric theorem. Original conjecture remains open; no Lean acceptance or literature priority claim.

## 1. Arbitrary grid and token routing

Let a,b,c be positive, 1<=r<=ab. Use an arbitrary set of r distinct marked cells M in [a] x [b]. Label them by i=(p,q). Write d_p for the row degrees, C_q={p:(p,q) in M}, e_q=|C_q|. For each column q choose an ordering i_1,...,i_(e_q) of its labels. For each j<e_q assign the token consisting of the unordered pairs {i_j,i_l}, l>j, to a target column s=s(q,j) such that C_q intersect C_s is empty. A token has e_q-j unordered pairs, or 2(e_q-j) directed equations. Each pair is assigned once; no token is needed when e_q<=1.

For a hole (p,s) (an unmarked cell), let mu_ps count the labels i=(p',q) contributed by all routed pairs whose other endpoint is (p,q) and destination s. These labels are distinct: within a source q every partner p' occurs in exactly one unordered pair, and different source columns have different labels. Their rows differ from p and their column is not s. Define
    B_ps = [c-d_p-e_s-mu_ps]_+,
    I_s = sum_(p in C_s)(d_p-1).
Then the generic corank of the original r-term tensor differential has the following upper bound:
    corank J <= sum_s [sum_(p not in C_s) B_ps - I_s]_+.       (1)
In particular zero right side gives generic rank <=r, with equality at the expected ceiling. This is an actual rank-one-factor theorem at every mark count, not an assumption about independent abstract boundary subspaces.

## 2. Proof of the global rank bound

Use common actual factors
    x_i(eps)=e_p+eps u_i,
    y_i(eps,tau)=f_q+eps v_i(tau),
with u_i arbitrary in A. If i=i_j in column q, put v_i(tau)=tau^j f_s(q,j) for j<e_q; for the last label put v_i=0. Take z_i in C^c. For nonzero eps,tau let H be a dual tensor annihilating the full differential; write F_i=H(-,-,z_i). Third-arm equations are H(x_i,y_i,-)=0. First/second-arm equations say F_i(x_i,-)=F_i(-,y_i)=0.

At eps=0 the third-arm equations set H(e_p,f_q,-)=0 on every marked cell. For a hole (p,s), the ordinary row/column arm equations give H(e_p,f_s,z_i)=0 for each label i in row p or column s. These d_p+e_s labels are distinct because the cell is a hole.

If i,j share marked row p, subtract F_i(x_i,y_j)=0 from F_i(x_j,y_j)=0 and divide by eps. This gives the actual additional equation F_i(u_j-u_i,y_j)=0, whose eps=0 limit is F_i(u_j-u_i,f_q) for j=(p,q). If i=i_j,j'=i_l share a marked column q, j<l, subtract the corresponding evaluations at the two second factors. Dividing by eps*tau^j gives F_i(x_(j'), (v_(j')-v_i)/tau^j)=0 and the reversed equation for F_(j'). At eps=0, then tau=0, these are (up to a nonzero sign) H(e_(row j'),f_s(q,j),z_i)=0 and H(e_(row i),f_s(q,j),z_(j'))=0. Because the destination support is disjoint, both are evaluations at holes. This is precisely the token allocation. For each nonzero eps,tau all transformed equations are consequences of the actual tangent equations. After the divisions their coefficients have the required finite iterated limits. A nonzero rank minor at the double limit lifts first to nonzero tau and then to nonzero eps. There is no use of a falsely enlarged singular normal space.

Take generic z so every subset of at most c columns is independent (ordinary Vandermonde is one witness). After imposing all base and routed equations the remaining variables at hole (p,s) have dimension B_ps, because the row, column, and routed label sets are mutually disjoint. The remaining first-axis equations for a fixed s are indexed by pairs (i,j) with j=(p,s) marked and i another mark in row p. Their number is I_s, and all i are distinct for this s. Their source labels lie in rows C_s, outside column s, and hence are disjoint from the already imposed labels at EVERY hole in column s: base row p is outside C_s, base column is s, and all token labels come from supports disjoint from C_s.

For a fixed s, choose any min(I_s,sum B_ps) of these equations and allocate them to holes in that column, at most B_ps to each hole. For each row p' in C_s the single mark j=(p',s) is fixed. Set u_j=0 and independently set each participating u_i to minus the coordinate vector of its assigned hole row. Different rows p' have disjoint sets of these marks, so the differences u_j-u_i can be prescribed simultaneously for THIS s. The equations at the allocated hole are exactly evaluations against the allocated distinct z_i, independent on its residual space by the generic z property. Thus a nonzero minor gives rank min(I_s,sum B_ps) in the common u,z parameters. Separate s may use different witnesses; the nonzero minors are in the same irreducible affine parameter space and hence their product is nonzero. In particular we are not assuming independent choices of differences for all s at a fixed specialized witness. The domains of the first-axis equations of distinct s are disjoint hole-column spaces at the limit. Thus the limiting system has corank exactly the right side of (1) for generic u,z, and the rank-minor lifting above gives (1) for the original tensor differential. The r-term sum polynomial map is dominant if that differential has full rank; its constructible image contains a nonempty open set over C. The usual lower bound ceil(abc/(a+b+c-2)) then proves the claimed generic rank.

## 3. Useful exact capacity calculation

If d_p+e_s+mu_ps<=c at every hole (no over-allocation), define T_s=sum_(p not in C_s) mu_ps, the number of directed equations routed into s. The expression inside the outer positive part in (1) simplifies to
    X(e_s)-T_s,    X(e)=(a-e)(c-e)-(r-e).
Indeed sum_(p notin C_s)(c-d_p-e_s-mu_ps) - I_s = (a-e_s)(c-e_s)-r+e_s-T_s. In particular it suffices to route at least X(e_s) directed equations to each column without over-allocating any hole. In perfect formats r(a+b+c-2)=abc, put S=a+c-2, d=ac-r, so db=rS. Then
    X(e)=e(e-1)+d-eS,
and the total X over the columns equals sum e_s(e_s-1). Thus for a perfect budget the route must exactly balance every column, not only the total. This criterion is sufficient for general formats but is NOT asserted feasible for all graphs or all formats.

## 4. Uniform integer-transfer theorem for nonuniform column degrees

Take a,b even, a perfect format with r(a+b+c-2)=abc. Write r=b*m+Q, P=b-Q with 0<Q<b, P,Q even, and Q=lambda*P for a positive integer lambda. Assume 2(m+1)<=a. Set S=a+c-2, d=ac-r,
    Bstar=((m+1)*S-d)/2 >0 integer,
    Astar=(d-m*S)/2=lambda*Bstar.
Suppose there are positive integers ell,M satisfying
    ell<=M<=m,
    ell(ell+1)/2 <= Bstar <= ell*M-ell(ell-1)/2,
    lambda*ell <= m+1,
    c-ceil(r/a)-2m-1 >= M+lambda*ell.                  (2)
Then generic rank is r.

To prove, partition the a rows into two halves of size a/2, and the b columns into two color classes, each with P/2 columns of degree m and Q/2 columns of degree m+1. Within each color class assign column supports consecutively in a cyclic list of its own a/2 rows, using lengths m or m+1. This makes every row degree floor(r/a) or ceil(r/a), since the total marks in a color is r/2. Opposite colors have disjoint row supports, as needed in (1).

Start by assigning every source column's entire token list to a bijectively matched target column of the opposite color and the same size. A degree m target needs 2Astar more directed equations than its baseline m(m-1). A degree m+1 target needs 2Bstar fewer than its baseline m(m+1), by section 3. In each source color divide its Q/2 large donors among the P/2 small opposite targets, lambda per target. Move from each donor a subset of ell tokens of distinct weights (unordered-pair counts) in [1,M] with sum Bstar to its assigned small target. Such a subset exists by the range condition (2): sums of ell distinct integers in [1,M] attain every integer between the extremal sums, by successively filling the increasing integer sequence from the right. Every remaining token goes to the original matched large target. Then each small target receives 2lambda*Bstar=2Astar extra equations, each large target loses exactly 2Bstar, and T_s=X(e_s) everywhere.

To ensure no hole is over-allocated, order the marks of each large donor so the pivots of its moved tokens are chosen from its m+1 supported rows, distinct not only within that donor but among all lambda donors of its small target. Greedy choice works: at most (lambda-1)ell previous rows are excluded and lambda*ell<=m+1. Put the chosen rows at the positions corresponding to the distinct moved token weights and fill remaining positions arbitrarily. At any hole the baseline matched source gives at most m evaluations (one for each other mark of that source). Among moved tokens at a small target a given row is a pivot at most once, contributing at most M equations; its contributions as a later mark total at most lambda*ell, one per token. At a large target there are no moved incoming tokens. Thus mu_ps<=m+M+lambda*ell at all holes. Row degree <=ceil(r/a), column degree <=m+1, and the last inequality in (2) gives the no-over-allocation condition. Section 3 and (1) yield zero corank. There is no assumption that any local batch fits in a or b labels. Both m and lambda are arbitrary within the hypotheses. All geometry in this theorem is explicit first-order equations and actual rank-one factors, with a finite iterated limit.

## 5. An unbounded perfect family with an all-axis bounded-batch obstruction, now proved

Let t=20j+15, j>=1 (t>=35, t odd, divisible by 5 and congruent to 3 mod 4). Define
    A=3t^2+6t+1, B=3t^2+3t+2, C=3t^2+3t+1,
    x=3t+1, y=3t+2, z=3t+3,
    (a,b,c;r)=(B*y,C*z,A*x;A*B*C).
These are the same perfect-format polynomial expressions as the previous all-axis obstruction, BUT an odd parameter progression rather than the earlier t=10j progression. Expanding gives Ax+By+Cz=xyz+2, hence r(a+b+c-2)=abc. All a,b,c,r are even. The differences b-a=3t^2-1 and c-b=3t^2-3t-2 are positive. The axes lie between 9t^3 and 35t^3, so a<=b<=c<=(a-1)(b-1), and r>c (the product of the other two coefficient factors exceeds each linear factor). Thus this is an actual critical perfect family.

All-axis obstruction still holds: evaluating 3A,3B,3C at 3t=-2,-3,-1 respectively in the relevant divisibility calculations gives gcd(AC,y)=1, gcd(AB,z) divides 4, gcd(BC,x) divides 4. Specifically mod y: 3A=-5,3C=1 and y=2 mod 5; mod z: 3A=-6,3B=6, and AB is coprime to 3; mod x: 3B=4,3C=1. Therefore gcd(r,a)=B, gcd(r,b)<=4C, gcd(r,c)<=4A. The least disjoint exact-budget Gale batch sizes r/gcd(r,w) for w=a,b,c are at least AC, AB/4, BC/4 respectively. They exceed the maximum of the remaining axes, and their ratios to those maxima tend to infinity (lower bound min(A,B,C)/(4 max(x,y,z))). Thus no fixed multiple of a matrix side can serve as the independent-batch cap for all these formats.

Nevertheless section 4 proves the expected rank of EVERY member. Direct division gives
    m=3t^3+6t^2+3t+1,
    r/b=m+1-4/z,
    P=4C, Q=(3t-1)C, lambda=(3t-1)/4,
    S=a+c-2=z*(6t^2+6t+1).
Hence P,Q even, Q=lambda*P and Bstar=2*(6t^2+6t+1)=12t^2+12t+2. Also 2(m+1)<=a. Choose ell=13, M=t^2. Then 91<=Bstar<=13t^2-78, 13<=t^2<=m, and 13lambda<=m+1, for t>=35. The identity
    r/a=3t^3+7t^2+(10/3)t+7/9-5/(9(3t+2))
gives
    c-ceil(r/a)-2m-1 >= 2t^2-t/3-34/9 >= t^2+13(3t-1)/4.
All inequalities (2) hold by these elementary estimates. Hence
    grank_C(B(3t+2), C(3t+3), A(3t+1))=ABC
for all t=20j+15, j>=1. This includes t=35 with axes (404674,408348,411916), r=55568797412, and exact minimal independent batch sizes (14692966,3674213,7149871). No dense elimination of those enormous matrices is attempted or needed for the mathematical proof. The result is specifically beyond every bounded-disjoint-batch proof method, not a claim of novelty relative to all prior literature. The earlier even-t all-axis family is not solved here.

## 6. Additional small perfect family and scope

A separate explicit example of nonuniform grid routing uses any m=1 mod 4, m>=5. Set a=2m+1, p=(m^2+1)/2, b=3p, r=(3m+2)p, c=(3m^2+5m+2)/2. Take p degree-m columns supported on the first m rows and 2p degree-(m+1) columns on the remaining m+1 rows. Each small column is assigned two large columns. Both large lists go wholly to that small target. Partition the weights 1,...,m-1 of a small origin into two equal sums m(m-1)/4 using complementary pairs of sum m (m-1 divisible by 4); route each part to one of its two large targets. Direct substitution gives X(m)=2m(m+1), X(m+1)=m(m-1)/2 and perfectness. The largest count at a hole in a small target is 2p+m+2m<=c; at a hole in a large target it is at most p+(m+1)+(m-1)<=c. Thus (1) gives full rank. This is only an illustration, not claimed outside all prior methods.

The global theorem (1) applies to arbitrary r, degrees and valid token routings; the integer-transfer theorem (2) is a general sufficient criterion, not a universal routing existence theorem. In particular odd deficits, columns without disjoint destinations, nonintegral transfer ratios, capacity over-allocation, and other group patterns are still open. Higher-order or mixed directions may be necessary. We have moved beyond the bounded-batch restriction by a genuine global construction, but have NOT proved all formats. No new Lean validation or official submission. Executed audit in AUDIT.md. Primary references: Friedland https://arxiv.org/abs/0805.3777 ; formal target https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; prior two-sided marked chart and global proof-method obstruction. No external GM-MDS theorem assumed, since product nodes and coupled perturbations cannot simply be treated as independently generic coordinates.
