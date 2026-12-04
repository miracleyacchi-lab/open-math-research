# Mixed terminal-pair transport and rational donor ratios

2026-12-04 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical remains open. Starting ledger blob 8d80d89c0ad6794f4bdeaffb49bc252c0e4d7204; source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Read verification/workflow and prior global-grid-token-transport/PROOF.md (174231f0a341a6e863baf968e36642ee3bc2f51f), uniform-common-row and double-mark-path. This note extends the actual grid degeneration, not an abstract independent-edge assumption. The two extensions below are independent sufficient constructions, not a universal routing theorem. No new Lean acceptance or official submission; no literature-priority claim.

## 1. General mixed terminal-pair lemma

Use the arbitrary marked grid M of the preceding global-grid theorem: r distinct marked cells (p,q), column support C_q, column degree e_q, row degree d_p. Order each column's marks. A pure token at index j consists of all pairs of its mark with the later marks. Its destination s needs only to have support disjoint from the pivot AND all later rows involved in that token; earlier rows need not be disjoint from C_s. This weaker hypothesis suffices in the earlier proof: every resulting directed evaluation is at a hole, its evaluating label lies outside the target support and has column q!=s. All evaluations at the same hole are distinct labels, since their unordered pair is used once. Thus ordinary row/column evaluations, routed evaluations, and row-correction labels in that target column are disjoint. The prior generic-z and independent fixed-column first-axis correction proof applies unchanged.

Now designate any number of terminal tokens (weight one, the last two marks of their respective source columns) as mixed. For each such pair i=(p,q), j=(p',q), choose distinct destinations s,t with
    C_s intersect C_t = empty,
    {p,p'} intersect (C_s union C_t) = empty.
Assume the destination pairs form a matching on columns (no target column appears in two mixed pairs). All other tokens are pure and satisfy the preceding support condition. A terminal token is realized by choosing the second-axis perturbation of its earlier endpoint to have leading direction f_s+f_t, rather than a single coordinate. More explicitly x_i=e_p+eps*u_i; y_i=f_q+eps*v_i(tau), where the pivot at position j has v_i=tau^j f_destination for a pure token, or tau^j(f_s+f_t) for a mixed terminal token; the last mark has v_i=0. The same iterated limits eps->0 then tau->0, using divided actual tangent equations, give two mixed equations
    H(e_p,f_s+f_t,z_j)=0,
    H(e_p',f_s+f_t,z_i)=0
in addition to the ordinary equations and the pure transported equations. These equations are consequences of the actual tangent-annihilation system for nonzero parameters before taking limits; as in the prior proof divide the same-column differences by eps*tau^j. No division at zero or arbitrary choice of specialized normal spaces.

For a hole (p,s) write B_ps=[c-d_p-e_s-mu_ps]_+, counting only pure routed labels. Write I_s=sum_(p in C_s)(d_p-1), R_s=[sum_(p outside C_s) B_ps-I_s]_+. Suppose for every mixed pair above
    sum_(u outside C_s) B_us = I_s+1,
    sum_(u outside C_t) B_ut = I_t+1,
    B_ps>=1, B_p't>=1.
Then the generic corank of the original differential is at most
    sum_s R_s - 2 * (number of mixed pairs).
This is a rank lower bound on the original differential and an exact corank for the displayed limiting system under these hypotheses.

Proof: choose full-spark z, so each hole's base/pure residual dimension is B. At a particular mixed destination pair, allocate all I_s first-axis row-correction equations individually to the holes of s to kill every variable except one in (p,s), and all I_t corrections to kill everything except one in (p',t). Such assignments exist by the displayed capacity identities. For a fixed column, the correction equations have distinct evaluating labels, disjoint from all previously imposed labels in that column. Setting the u of the mark in that column to zero, and each other mark in its marked row to a suitable signed coordinate vector, realizes all allocated corrections. For s and t this prescription is simultaneously possible because the sets of marked rows C_s,C_t are disjoint; this is the essential new compatibility check. In each designated residual hole the total number of distinct imposed z labels is c-1. The mixed evaluation against the partner label is nonzero on the one-dimensional residual: that label is not a base label, not a pure token evaluation label (the pair is mixed), and not a row-correction label (its row is outside C_s union C_t). Full spark gives the nonzero evaluation. The two mixed equations now kill the designated residuals independently, since p!=p' and the opposite cross-hole residual has already been killed. Thus a nonzero full-rank minor for that pair of target columns exists in the actual common u,z parameters. Each other mixed pair can have its own witness; all their minors and the ordinary single-column minors are nonzero rational functions on the same irreducible parameter space. Multiply them (clear the fixed nonzero chart denominators) to achieve the ranks simultaneously. Different target clusters use disjoint hole variables at the limit, so the rank adds. A nonzero minor persists at some nonzero tau, then at some nonzero eps, exactly as before. The lemma works for arbitrary r and does not impose a one-axis mark cap. In particular odd capacities can be repaired, but the disjoint-support matching and residual requirements are real conditions, not proved universal.

## 2. An unbounded perfect family in which ALL column demands are odd

For every even integer P>=6 set
    a=3P+3, c=6P+1, S=a+c-2=9P+2,
    b=P*S, r=P*(2S-1)=P*(18P+3), d=ac-r=2S-1.
Then r(a+b+c-2)=abc (since ac=(P+1)(2S-1) and db=rS), and after sorting (a,c,b) is critical since a<=c<=b<=(a-1)(c-1), r>b. The previous pure-token budget identity gives X(1)=S-1=9P+1 and X(2)=1: every column demand is odd for degrees 1 and 2, so pure even-token transport alone cannot prove this perfect configuration.

Construct P singleton columns on the same row. The other g=(a-1)/2=(3P+2)/2 disjoint pairs of rows support Q=b-P=P(9P+1) double columns. Allocate q_i double columns to pair i, q_i=floor(Q/g) or ceil(Q/g), sum Q. Since Q/g=6P-10P/(3P+2), we have 6P-4<=q_i<=6P-2. The residual hole capacity per row of pair i in a singleton target is L_i=6P-q_i in [2,4], with sum_i L_i=5P. Choose integers 0<=v_i<=L_i, sum_i v_i=P/2, v_0>=1, possible since sum capacities=5P and L_0>=2. Put u_i=L_i-v_i. For each singleton target use u_i distinct pure donor columns of pair i, routing their weight-one token wholly to this target. The number of required donors in each pair is P*u_i<=4P<=q_i. The total pure supply to a singleton is 2 sum u_i=9P, so its remaining deficit after row correction is exactly one. At both holes corresponding to pair 0 it has B>=1. No double target receives pure tokens. A double target has remaining deficit one by X(2)=1, and at every hole in another pair block the base residual capacity is L_i-1>=1. The singleton row also has nonnegative capacity. No pure over-allocation occurs, so the exact X-minus-pure budget identity applies.

There are q_0-P*u_0>=3P-4>=P remaining donor columns in pair 0. Choose P of them, and pair every singleton target with a distinct double target of pair 1 (q_1>=P); use one selected pair-0 donor as the mixed token for each. Both target supports are disjoint, and both donor endpoints are outside them. The residual-hole requirements are satisfied.

It remains to match all other double targets in pairs to the remaining donor columns. There are T=b/2-P=9P^2/2 donors and 2T targets: total mixed supply Q-9P^2/2 equals b/2. Each label has its pair-block color; no color has more than 6P donors or more than 6P targets. Divide remaining targets arbitrarily into two lists of T. Match donors to the first list forbidding their own color. Hall holds: a subset of one color has <=6P elements and >=T-6P neighbors; a subset with at least two colors has every target as a neighbor. Here T>=12P. Match the resulting donor-left-target pairs to the second list, forbidding both their colors. Each pair forbids <=12P second-list targets; each target is forbidden by <=12P pairs (at most 6P donors of its color plus at most 6P first-list labels of its color). Since P>=6, T>=24P; the balanced bipartite graph has minimum degree >=T/2 on both sides. Hall follows directly: subsets of size <=T/2 have sufficient neighbors, and larger subsets meet every opposite vertex's neighborhood. Thus a perfect matching exists. Each mixed triple has three distinct colors, so the mixed terminal lemma applies to all columns, with a chosen residual at the appropriate endpoint. All deficits are killed. Full tangent dimension and parameter count give
    grank_C(3P+3, P(9P+2), 6P+1)=P(18P+3)
for every even P>=6. P=2 and P=4 also have concrete exact reduced rank certificates in the audit, not used as inductive bases. This is a genuine global all-r construction with odd capacity, not a proof of all possible odd budgets, and no priority against earlier literature is claimed.

## 3. Elementary splitting lemma for nonintegral donor ratios

Let B,M,L,ell positive integers with
    ell<=L, 2L+ell+1<=M,
    B>=2L+2,
    floor(B/2)<=ell*L-ell*(ell-1)/2,
    B<=ell*M-ell*(ell-1)/2.
Then for any decomposition B=x+y into nonnegative integers, one can choose disjoint subsets of {1,...,M} with the prescribed sums, each using at most ell distinct elements. Take x<=y. The smaller x can be represented by at most ell distinct elements of [1,L], since sums of q distinct elements fill [q(q+1)/2,qL-q(q-1)/2]; these intervals together with zero have no gaps for 0<=q<=ell<=L. The larger y>=ceil(B/2)>=L+1 is representable by at most ell distinct elements of [L+1,M]. Here the q-element sum intervals are [q(L+1)+q(q-1)/2,qM-q(q-1)/2]. Consecutive intervals overlap or touch for q<ell because q(M-L-1)>=L+q^2, following from M-L-1>=L+ell. Their last endpoint is >=B. The two palettes are disjoint. The sum-interval assertion itself follows by starting with the q least elements and increasing the entries from right to left by consecutive unit amounts, preserving strictly increasing order. The same argument handles an unsplit donor (x=0). No divisibility condition on x,y or B.

## 4. Rational transfer theorem for global grid transport

Use a perfect format with a,b even, r=b*m+Q, P=b-Q, P,Q positive even, Q>=P, 2(m+1)<=a. Here S=a+c-2,d=ac-r. Assume both S and d even, and put
    B=((m+1)S-d)/2, A=(d-mS)/2.
Then B,A are positive integers; the budget identity is P*A=Q*B, hence A>=B. Set D=ceil(A/B)+1. Suppose there exist ell,L,M satisfying all of section 3's splitting inequalities and
    M<=m,
    2ell+ell*D-1 <= m+1,
    c-ceil(r/a)-2m-1 >= M+ell*D.
Then the expected generic rank equals r. This removes the previous requirement Q/P be an integer, but not the stated other inequalities.

Proof: the two half-row, two equal-color grid from the previous integer-transfer theorem works with exactly P/2 small and Q/2 large columns per color, cyclic supports of sizes m,m+1. Row degrees floor or ceil(r/a), opposite-color supports disjoint. Baseline route each entire token list to a bijectively matched opposite-color target of the same size. A small target needs 2A extra directed equations; a large matched target needs 2B fewer. In each source color partition an interval of length (Q/2)B=(P/2)A into donor slots of length B and small receiver slots of length A. Each donor intersects at most two receiver intervals, since B<=A. Each receiver intersects at most D donors. Positive integer overlap lengths give exactly its demanded amount A. For each donor, use section 3's two disjoint palettes to choose token weights realizing its overlap sums, at most ell weights per destination, at most 2ell per donor, all <=M<=m. Move these selected tokens from its baseline large target to the corresponding opposite-color small receivers. All column budgets become exact.

Choose pivot rows for the moved tokens greedily, with no repetition at a donor or a receiving target. For a token, at most (2ell-1)+(ell D-1) rows are forbidden by the previously chosen pivots at its donor and receiver. The donor's support contains m+1 rows, and the displayed bound ensures an unused row. Assign these pivots to the positions determined by their distinct weights, fill the remaining order freely. Each hole has at most m baseline equations, at most M extra equations from being a moved pivot, and at most ell D extra equations as a later endpoint (one per moved token arriving at that target). Since d_p<=ceil(r/a), e_s<=m+1, the last inequality excludes over-allocation. Thus the preceding actual global grid theorem gives zero corank. This argument is not based on independent choice of each token's directional equations: the weights and pivots specify a literal ordered perturbation of each actual rank-one pair.

## 5. New application to the complementary odd progression of the all-axis obstruction family

Use the prior perfect expressions
    A0=3t^2+6t+1, B0=3t^2+3t+2, C0=3t^2+3t+1,
    (a,b,c;r)=(B0(3t+2),C0(3t+3),A0(3t+1);A0*B0*C0)
now with t=20j+5, j>=1 (t>=25), rather than the prior t=20j+15. All dimensions and r are even; Ax+By+Cz=xyz+2 gives perfectness; the sorted critical inequalities and all-axis gcd bounds of the previous proof hold for every odd t divisible by 5, with no dependence on t mod 4. Explicitly gcd(r,a)=B0, gcd(r,b)<=4C0, gcd(r,c)<=4A0. Thus the independent batch ratio to the other matrix side grows without bound in all orientations.

The same division gives m=3t^3+6t^2+3t+1, P=4C0, Q=(3t-1)C0, S=(3t+3)(6t^2+6t+1), B=12t^2+12t+2, A/B=Q/P=(3t-1)/4. It is now a half-integer, so the old integer-donor theorem fails. Choose ell=25, M=t^2, L=floor(t^2/3), D=(3t+5)/4. All splitting inequalities hold for t>=25: ell<=L, 2L+26<=M; B>=2L+2; B/2<=25L-300 follows from (7/3)t^2-6t-326>=0; B<=25M-300. The bounds M<=m and 50+25D-1<=m+1 follow directly from the cubic expression. The prior margin estimate
    c-ceil(r/a)-2m-1 >= 2t^2-t/3-34/9
is at least M+25D because t^2-(1/3+75/4)t-34/9-125/4>=0 for t>=25. Consequently the new rational-transfer theorem proves the expected rank for every t=20j+5, j>=1. Combined with the earlier odd progression, this settles that particular odd-multiple-of-five family for all odd multiples t>=25. The original even t=10j family is NOT solved by these results.

## 6. Scope

The new parity lemma requires disjoint target supports and a mixed terminal pair with both endpoints outside their union. General overlapping target supports, arbitrary split-token weights and global existence of all required routes remain open. Rational transfer above assumes Q>=P, suitable parity and explicit capacity inequalities; it is not a theorem for every ratio or for arbitrary shapes. Finite audit results below support these proofs but do not establish unrestricted Friedland. No new Lean validation. References: prior grid proof linked above; Friedland https://arxiv.org/abs/0805.3777 ; target https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical . 
