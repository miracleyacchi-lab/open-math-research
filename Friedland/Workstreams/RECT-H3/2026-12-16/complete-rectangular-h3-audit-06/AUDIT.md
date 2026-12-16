# RECT-H3 audit 06: exact ordered-pivot losses and rational interval replay

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Integrated candidate 406860f29b06ae98dba887dbedf753496ea0803d. The strict range is 4<=a<=b<c<(a-1)(b-1), r=ceil(abc/(a+b+c-2)); the literal grid witness is the fixed factors in 0..2abc spanning via their tangent map. This audit is conditional on the genuine mixed-code incidence of TORUS/MIXED_GROWTH, not a complete independent proof of that incidence.

Frozen sources: FORTYEIGHT.md and fortyeight.py in 2026-12-16/fortyeight-and-hall-windows at 58927f725f961e631b70391e5c009c50cb93fe14; MIXED_GROWTH.md in seven-eight-closure at b505b83240697dd4a9fd9153709471ad18f56122; BALANCED_HESSIAN.md in balanced-hessian-and-third-gap at 141001c10a68f0a6627a01fb447b7a6a893048dd; a>=25 integration at fc29f194675232a073a87817aef5ecbf99bffc40. All directories relative to Friedland/Workstreams/RECT-H3/.

## 1. Exact ordered-pivot bound

Let B_n(A,q) count n tuples 0<=j_i<q with sum j_i<A; B_0(A,q)=1 for A>0, zero otherwise. Select q forms in each parent plane, jointly in linear general position in an ambient dimension >=A. Their indexed products with sum<A are independent: at a tuple choose a test vector annihilating the earlier forms in every slot (sum j_i<A forms), avoiding the chosen forms. Ordering by total index gives a triangular evaluation matrix with nonzero diagonal. For cuts of codimensions h_i in parent planes, intersect with the list span and use echelon bases with LAST nonzero index as pivot. Every product of surviving pivots with sum<A expands into its nonzero pivot product and strictly smaller-total products in the original independent list. Hence these products are independent for all cuts, including correlated ones.

For t=sum h_i>=q the uniform lower bound is zero. Otherwise choose q-h_i surviving pivots in each slot. Replacing the sorted pivot indices by the largest q-h_i indices can only decrease the number of tuples with sum<A. Shift by h_i; the resulting lengths l_i=q-h_i have total cutoff A-t. For l_1>=l_2, l_1<q, l_2>0, replace the pair by (l_1+1,l_2-1). At total u the added pair exists only on l_1<=u<=l_1+l_2-2, and the removed one on l_2-1<=u<=l_1+l_2-2. The added interval is contained in the removed interval. Thus every coefficient of the two-slot polynomial decreases or stays fixed; convolution preserves the inequality. Repeated transfers concentrate the deficit into one slot. The resulting lower bound is

    F(t) = sum_{j=t}^{q-1} B_{n-1}(A-j,q),  0<=t<=q,
    F(t) = 0,                              t>=q.

This is the exact worst number of surviving pivot tuples, NOT an equality for the full product rank. Slice counts decrease with j, so linear interpolation of F is convex and nonincreasing. It dominates max(0,B_n-t B_{n-1}(A,q)).

## 2. Mixed-code inequality

Use the same hypotheses and minimizing subcode W as FORTYEIGHT section 3 and MIXED_GROWTH sections 1--3: N>=2rho, dim W=v, support size S0>=Nv/rho of a general word, b balanced columns, q_j<=K, cut sizes h_j summing to H. Every supported label owns one column. Conditional on distinct uniform ordered n-tuples, the mean total cut is nH/b. Write mu=H/b, theta=F(n mu)/B_n. Jensen gives E F>=theta B_n. Since 0<=F<=B_n, min(B',S0)>=F/B_n * min(B_n,S0). This avoids the invalid direct use of Jensen on a minimum.

The expected number of lost supported owner labels is exactly n S0/b. By (8) of MIXED_GROWTH the evaluation rank is at least min(B',S0) minus owner losses and flag dimensions. The uniform dimension count for (8) fixes cuts and basis evaluations; each other point must satisfy one nonzero polynomial condition. Let sq(mu)=k^2+(2k+1)(mu-k), k=floor(mu). This is the convex interpolation of integer squares; mean flag cost <= n(K mu-sq(mu)). Set

    T = theta min(B_n,N)-nN/b,
    A_cost = n(K mu-sq(mu)).

If T>0, min(B_n,S0)>=(S0/N)min(B_n,N) and S0>=Nv/rho imply the conditional expected evaluation rank >= T v/rho-A_cost, also valid for v=0. Let pi be the distinct-tuple probability. Commutativity and the same minimizing subcode give E dim(products W)<=d^n v by (5)--(6) of MIXED_GROWTH. Repeated tuples contribute nonnegatively. Thus, for d>0 and d^n rho<pi T,

    v/rho <= pi A_cost/(pi T-d^n rho),
    d(1-pi A_cost/(pi T-d^n rho)) <= P_*/(b rho).

The final inequality follows from comparison of the minimizer with C. This strengthens the FORTYEIGHT ordered product inequality, without new genericity assumptions on unknown cuts or code.

## 3. Interval-safe bounds

Given the interval upper bound H0 for H/b, theta0=F(n H0)/B_n is a lower bound. The linear cost n(K-1)H0 is safe by integrality. For a sharper cost use n(K t-sq(t)), t=min(H0,floor(K/2)). Indeed the piecewise linear concave function K mu-sq(mu) increases until its maximum at floor(K/2) (a plateau for odd K). It is NOT generally safe to substitute H0 directly into K mu-mu^2 without a monotonicity check. Normalized T0=theta0 min(B_n/a_+^2,n_*)-n/a_-, and divide the cost by a_-^2. All other bounds unchanged.

For the mixed long selection, k=ceil((x-1)a/2) gives a-2+2(k-1)<xa<=b. From r>ab/2 and k<=(b-a)/2+1 follows N=r-a+2-k>b for a>=48. Integrality and h>=H/m imply H+rho<=(a-2)m+k. These are numerical gates, not a reproof of the selected-lift independence.

The empty-ratio test is safe under the upstream strict reductions: Q=E/L>s, Q>3/(1+(1-2/a_+)/x), Q<s+1-s(s+1)/(a_+ Z), and Q<a_+/(2(1+(1-2/a_-)/z)+D0), where Z=1+z-2/a_+, D0=1/3 on wide branch and zero elsewhere. For ratio subdivisions use open-left, closed-right intervals; Q=s is excluded by the canonical reduction. Therefore Q_lower>=Q_upper is genuinely empty. Axis and aspect splits preserve all boundaries. This checks partition mechanics, not every analytic bound of BALANCED_HESSIAN and SIXTYFIVE.

## 4. Exact replay

Local independent transcription of fortyeight.py with exact fractions gave:

- Original: 1439 leaves; Q_split 396, empty 88, folded 30, low_split 5, mixed 402, mixedL 104, submersion 252, wide 162.
- Improved pivot loss, linear integer cost: 1433; Q_split 394, empty 88, folded 30, low_split 5, mixed 400, mixedL 104, submersion 251, wide 161.
- Improved pivot loss, concave integer cost: 1430; Q_split 393, empty 88, folded 30, low_split 5, mixed 396, mixedL 106, submersion 251, wide 161.

The original 395 large-Y endpoint groups all passed, also 378 base groups, 5292 small-Y groups, 238 private-donor groups. A separate dynamic programming count tested 217994 pivot-loss combinations (8097 strict improvements), including q=4,n=3,A=7, B_n=54, slices [16,15,13,10], mean total cut 5/2, new F=33/2 vs old 14.

Reproduction patch for the frozen source: add the following functions near cap(s), importing floor and comb as already done by fortyeight.py.

```python
def ordered_dim(n,q,A):
    if A<=0: return 0
    return sum((-1)**i*comb(n,i)*comb(A-1-i*q+n,n)
               for i in range(min(n,(A-1)//q)+1))
def cut_fraction(n,q,A,mu):
    if mu>=q: return F(0)
    h=floor(mu)
    return (sum(ordered_dim(n-1,q,A-j) for j in range(h,q))
            -(mu-h)*ordered_dim(n-1,q,A-h))/ordered_dim(n,q,A)
```

Replace the two mixed-exit assignments T and cost by:

```python
T=cut_fraction(n,q0,int(a),n*H)*min(B/(A*A),nr)-n/a
cost=n*(K-1)*H/(a*a)
# or, for the concave integer cost:
t=min(H,F(K//2)); j=floor(t)
cost=n*(K*t-j*j-(2*j+1)*(t-j))/(a*a)
```

Run python3 fortyeight.py with assertions enabled. The separate local files check.py and interval_replay.py have SHA256 ed5e393f247da7c41b9cd696d4972761f6a7f8a559e46c24760080ff7b53b325 and 288741e2a388a59463cf0558177b90b773c7ebbf9b8794c76b0d51a1518c49c8. Complete scripts and logs retained in the local audit package. The reproduced leaf counts verify rational covering inequalities, not the full geometric prerequisites; the 9 fewer leaves are not newly closed tensor formats. Remaining 2757 independent auxiliary ranks not attempted in this audit. No Lean or official submission; no existing files changed.
