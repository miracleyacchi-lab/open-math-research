# RECT-H3: polynomial packing of the last marked round

Target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3, 4<=a<=b<c<(a-1)(b-1), r=ceil(abc/(a+b+c-2)), D=2abc+1, fixed common integer factors before universal T. Partial unconditional paper proof, not closure. Fixed compressed-rounds dependency c7e0a78b78cc980477fe3ae7b73f2608eb2f0fb5, blob c8b21406a91d658e3cec7e4b45bb997e7b42aae3; mixed-strip theorem 30fb4aae83978f1d9e04583fd6a597683845d960. Initial comparison: 8 commits, 10 changed paths, all Erdos1052. Sampled main 33d43aaa4abdae8551e7cff7c49a055a94de7c1a. Official reduction PR #186426 merged at 2bebd586f54a0a8c17f33664078a15ab4026038f; H3.R1.H1 proved, H3.R1.H2 open.

## Theorem
For A,d>=2, 1<=n<=min(B,Ad), q=Ad-n, p=max(0,q-A-d+2), B'=B-n. When p>0 write p=h(d-1)+j, 1<=j<=d-1; l=A-h-1. Take the largest applicable g (default 1):
- j=1: g=min(d,l).
- j>=2, d>=2j, l>j: g=2.
- j=2, G in {3,4}, d>=2G, l>=G+2: g=G.
Let C(s)=ceil(sn(d-1)/d) if n>=d, sn otherwise. Marked columns are killed with M=min(C(h+1),C(h)+ceil(n/g)) actual extra third arms (M=0 if p=0). For unmarked columns use U=B'*ceil(q/d), or U=ceil(B'q/d) when q=kd+v, k>=1, 0<v<d, A-k-d+1>=v by the previous uniform Grassmann interpolation theorem. Thus n actual full tangents and t actual third arms span if t>=U+M. The marked cost is optimal when h=0 and g=d/j, and at most one above its dimension lower bound when h>0 and g=d/j. Other cases are sufficient only. Necessary overall local bounds are ceil((B'q+np)/d) and B' if q>0.

## Proof
Normalize the n independent middle factors to coordinate columns. Every conormal column F_i, a bilinear form on X x Z, satisfies F_i(x_k,z_k)=0 for every mark. Marked column i also satisfies F_i(x_i,-)=F_i(-,z_i)=0. Generic dimensions q,p follow by successively imposing independent generic rank-one cuts on the ambient and (A-1)-by-(d-1) quotient respectively, since rank-one evaluations span the dual. Impose h common first evaluations on marked columns using C(h) actual third arms: their evaluated array has columns in z_i^perp. The prior mixed strip lemma (30fb4aae, reproduced in c7e0a78b) gives this cost: in an s<=d row piece retain floor(sn/d) products of full-spark first vectors with independent middle vectors on cyclic d-element supports (Hall follows from counting d edges per left and <=s per right). Dual middle and annihilator first evaluations leave only these products; the column constraints force every remaining third covector to vanish at d independent z_i. Cost sn-floor(sn/d); partition into d-row pieces and a remainder, or use individual evaluations when n<d. Quotient by the h common first vectors, leaving generic projected marks, first dimension l+1, residual dimension j and n=l(d-1)-j+1.

It suffices that the images of residual forms for any g marked columns at one generic common x0 are independent j-planes in Z*. One arm with first factor x0 and middle factor the sum of that group's coordinate vectors kills the whole group; partition into groups of size <=g. Each full-rank condition is open in the common irreducible parameter space.

### Polynomial representation
Choose marks x_i=(1,t_i,...,t_i^l), z_i=(1,t_i^l,...,t_i^{l(d-1)}) with distinct nonzero t_i and distinct t_i^l. A marked form has F_i(s,u)=(s-t_i)(u-t_i^l)G_i, deg_s G_i<l, deg_u G_i<d-1. The substitution (s,u)=(T,T^l) identifies its G monomials with powers 0,...,l(d-1)-1. Other marked cuts are G_i(t_k,t_k^l)=0. Put P(T)=prod(T-t_k), Q_i=P/(T-t_i); the residual basis corresponds to T^b Q_i, 0<=b<j. Let c_{k,b} be its coefficients, zero out of range; P_k the coefficients of P. At e0, evaluation divided by -t_i has coordinates (v_b)_m=c_{l(m-1),b}-t_i^l c_{lm,b}. In particular (v0)_0=P_0 t_i^{l-1} and (v0)_m=sum_{e=0}^{l-1}P_{l(m-1)+1+e}t_i^e for m>=1. From T^b Q_i-t_i T^{b-1}Q_i=T^{b-1}P,
(v_b-t_i v_{b-1})_m=P_{l(m-1)+1-b}-t_i^l P_{lm+1-b}.
The successive differences and v0 are obtained by invertible column operations.

### j=1, any g<=min(d,l)
For g>=2 choose P=T^n-1+eps*sum_{m=1}^{g-1}T^{l(m-1)+m}. In row 0 v0=-t_i^{l-1}; in rows m=1,...,g-1 it is eps*t_i^{m-1}, except if m=d-1 the leading term t_i^{l-1} is canceled by adding row 0. Divide eps rows by eps. As eps->0 choose g consecutive n-th roots of unity: distinct powers l-1,0,...,g-2 give a Vandermonde determinant in distinct bases omega^power, since n=l(d-1). Thus nonzero small eps gives rank g. For g=1 generic evaluation of a nonzero line is nonzero.

### j>=2, d>=2j, l>j: g=2
Set P_0=-1,P_n=1,P_{l(2b-2)+1-b}=eps for 2<=b<=j-1, plus P_{l(2j-3)+1}=eps, others zero. The difference for b=1 is supported on rows 0,1, proportional to (-t_i^l,1); for b>=2 it is supported on rows 2b-2,2b-1 with the same ratio and nonzero eps scale. Assigned positions have distinct residues 1-b mod l, different from P_n and the extra monomial. For two roots with distinct t_i^l the disjoint pairs span the first 2(j-1) coordinates. On rows 2j-2 and d-1, v0 has entries eps and t_i^{l-j}; no other assigned coefficient contributes there. Two consecutive n-th roots at eps=0 have distinct t_i^l and t_i^{l-j} because 0<l-j<l<n. Small nonzero eps preserves this. Rank is 2j.

### j=2, g=3 or 4
Assume d>=2g,l>=g+2,n=l(d-1)-1. Choose x0=e1+alpha*e0, and A_m=P_{l(m-1)}, B_m=P_{l(m-1)+1}; shift A at m=A_{m+1}. For actual evaluations E_b the coefficient recurrence gives E_1-t_i E_0=(1-alpha*t_i)(A-t_i^l shift A)-t_i(B-t_i^l shift B). For e1 alone E_0=B-t_i^l shift B; for e0 alone E_0=-t_i*v0.
Choose P_0=-1,P_n=1,P_{l(g-2)+1}=eps and P_{l(m-1)+1+(m-g+1)}=eps for m=g,...,2g-2, others zero. Then A=-e1,B=eps*e_{g-1}, and the remaining terms have residues neither 0 nor 1 mod l. The differences are supported on rows 0,...,g-1. At alpha=0 they are, for g=3, t_i^l,-1+eps*t_i^{l+1},-eps*t_i, and for g=4, t_i^l,-1,eps*t_i^{l+1},-eps*t_i. Divide eps rows by eps and take eps->0 on consecutive n-th roots: the distinct powers l,0,1 or l,0,l+1,1 give rank g. Choose small nonzero eps and then small nonzero alpha preserving rank. On rows m=g,...,2g-2,d-1 the E0 columns equal alpha*(-t_i) times the normalized e0 evaluation; after that nonzero scaling they have entries eps*t_i^{m-g+1} and t_i^{l-2}. Distinct powers 1,...,g-1,l-2 give rank g by the same Vandermonde argument. Together the difference columns and remaining columns have rank 2g.

For all these specializations the roots themselves are distinct near eps=0. Perturb individual roots slightly if necessary to make t_i^l distinct; the nonzero determinants persist, and the exact polynomial model applies. The rank conditions are open on the generic j-dimensional conormal chart; permuting marks and intersecting finitely many nonempty opens gives every group simultaneously, with the same x0 and marks. This proves the asserted cost.

## H3 gluing and verification
Permute axes to A,B,C, split C into blocks of dimensions d_i with n_i marks, sum n_i<=r. Outside points supply actual third arms r-n_i in each block. Local full-rank conditions for the bound are nonempty opens in the same block-supported factor parameter space; intersect them. Spare points can be added without losing span. A nonzero abc-minor of the original Jacobian has total degree <=2abc, so interpolation on {0,...,2abc} gives the official fixed integer witness with the correct quantifiers.
Examples: (5,6,10), r=16, axes (5,10,6), two (d,n)=(3,8): q=7,p=1,g=3, packed U=5,M=3. (5,7,15), r=21, axes (5,15,7), (3,9),(4,12): costs 12,9. (5,10,22), r=32, axes (5,22,10), two (5,16): q=9,p=1,l=4,g=4,U=12,M=4. All three actual block-supported Jacobians modulo 1009 reached full ranks 300,525,1100. Ten polynomial regression tuples and 89 disjoint group tests succeeded; six actual local Jacobians reached ranks 150,180,300,160,260,900. Arithmetic comparison of selected prior sufficient rules for 4<=a<=b<=15, all strict c: 4745 forms, old 2369, new 2773, added 404 all a>=5; residual-one-only variant +264. These are neither overall progress nor novelty counts. Arbitrary j grouping and remaining mixed rounding, under/overmark cases and full H3 remain open. No Lean/checker/official submission, no full-repo storage guard; new-file size/path policy only. Literature priority unknown.

## Reproduce bound (Python)
```python
def cd(x,y):return (x+y-1)//y
def bound(A,B,d,n):
    q=A*d-n;p=max(0,q-A-d+2);k,v=divmod(q,d)
    U=(B-n)*cd(q,d)
    if k and v and A-k-d+1>=v:U=cd((B-n)*q,d)
    if not p:return U
    h=(p-1)//(d-1);j=p-h*(d-1);l=A-h-1
    def C(s):return cd(s*n*(d-1),d) if n>=d else s*n
    g=1
    if j==1:g=min(d,l)
    elif d>=2*j and l>j:g=2
    if j==2:
        for G in (3,4):
            if d>=2*G and l>=G+2:g=max(g,G)
    return U+min(C(h+1),C(h)+cd(n,g))
assert bound(5,10,3,8)==8
assert bound(5,15,4,12)==9
assert bound(5,22,5,16)==16
assert bound(6,25,6,24)==10
```
References: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 ; https://github.com/lefttosolve2/open-math-agents/pull/186426 .
