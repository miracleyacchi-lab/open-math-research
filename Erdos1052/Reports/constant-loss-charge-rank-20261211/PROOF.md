# Constant-loss ranked source charges (2026-12-11 JST)

M/C/O. Paper-level partial result, not closure of any official node. Target original Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 unchanged. Live parent reduction re-read, all H2 exclusions preserved; the theorems below hold on a broader exact-balance domain. Both e parities and sibling 8|e included. Start main e812bb298a925ccee52ca54c3f2439b0c8f170be. Prior reports: ../ancestor-charge-gap-20261211/PROOF.md, ../cumulative-charge-frontier-20261204/PROOF.md, ../antichain-pruning-20261209/PROOF.md. Targeted comparison only, no world priority claim. The exact five-side dyadic recurrence is already known, not counted again. The single odd-source improvement is the cancellation of the cut-cardinality loss using even multipliers; the binary and multiple-source improvements are constant-loss backward batches.

## 1. Setup and odd sources

For any UPN, write x_p=p^e_p; prod(x_p+1)=2 prod x_p. Select hubs S containing 2 and all odd bases having at least two distinct suppliers (extra hubs permitted). Each nonhub has unique full supply, hence belongs to a forest starting at a hub: an odd child component y of odd x is at most (x+1)/2 < x. Rows are x_v+1=m_v prod(child x), m_v even supported on S. The source b^e+1=C prod(root x), C contains exactly the source factors on S. Cancellation yields C prod m=(b^e+1)F(D_b), F(A)=prod(1+1/x_v). For odd b, source plus its forest is a proper subset (2 excluded), so C prod m<2 b^e. In particular W=sum v_b(m_v)<e.

For any nonempty antichain A, let U be union of full cut subtrees and V its complement. Replace each cut by -1, recompute ancestors, root product R. If all cumulative b-valuation sums on root-to-cut paths are >=T, 1<=T<=e, then CR=1 mod b^T. All evaluations are nonzero odd, C even, so CR!=1. The prior signed norm |R|<=2^|A| prod_V m follows by partitioning negative vertices into paths ending at cuts: along each path absolute labels obey z_j=M_j z_(j-1)+1, M_j>=2, z_0=1, and z_last/prod M_j<2; positive local ratios <=1. Each hidden multiplier contains at least one 2, so prod_U m>=2^|A| b^W_U. Thus (b^T-1)b^W_U<=|CR|b^W_U<=C prod m<2 b^e. Since b>=3, b^T-1>=(2/3)b^T, T+W_U<=e, independent of other hubs, sizes, topology. Choose first-high cut covering every vertex of own charge >=w_k for sorted positive w_1>=...>=w_k, T=w_k. Then w_k+sum_(j<=k)w_j<=e. Residual r_k=e-sum_(j<=k)w_j obeys r_(k-1)<=2r_k and e<=2^k r_k, ALL k, no asymptotic threshold. This is the generalized cumulative cut, not a re-discovery of the older special b=5 result. In particular at fixed residual B and at most k suppliers, e<=B*2^k. Grouping equal heights u_j of multiplicity n_j in increasing order also gives e<=X prod(1+n_j), X=e-W, by u_j<=X+sum earlier n_l u_l.

## 2. Binary constant-loss bound

Assume at least one odd hub so the total binary own charge of D_2 is <=a by exact balance and the other hub's even source. For selected first i ranked binary charges w_j, let A be union of their ancestor paths, total charge S>=sum w_j, S<=a. P=2^a+1, PF(A) is an integer multiple of 2^S by cancellation and PF(A)>2^a; hence PF(A)>=2^a+2^S. Any upward path starting x grows at least 1+2^j(x-1); its abundance product is <(x+1)/(x-1) by telescoping. Paths from minimal selected marks cover A. Consequently
L_i=(1-2^-(a-r_i))/(2^r_i+1)<sum_(j<=i)2^(1-w_j).
This is the inherited ancestor-charge bound, with r_i=a-sum first i. 
We prove a+2<=2^k(r_k+2); if r_k>=2, a+1<=2^k(r_k+1). For any i>0 choose shift c=2 (or c=1 if r_i>=2), put R=r_i+c. Suppose every t=1..i violates r_(i-t)+c<=2^t(r_i+c). The reverse sorted first i charges u_j=w_(i-j+1) then have prefix sum >=(2^t-1)R+1. Compare ascending v=(R+1,2R,4R,...), with precisely those prefix sums. For f(x)=2^-x, convexity gives f(v_j)-f(u_j)>=-f'(u_j)(u_j-v_j), and coefficients -f'(u_j) decrease. Summation by parts and nonnegative prefix differences give sum f(u)<=sum f(v). With c=2, normalized upper 2^r_i sum 2^(1-w_j)<=1/4+1/8+1/64=25/64, whereas S_selected>=R+1>=3 yields 2^r_i L_i>=7/16. The tail bound uses sum_(j>=2)2^(1-2^(j+1))<=2 sum_(m>=8)2^-m=1/64. With c=1,r_i>=2, normalized upper <=1/2+8 sum_(m>=6)2^-m=3/4 and lower >=(1-1/16)/(1+1/4)=3/4. Both contradict the strict ancestor-charge inequality. Thus a successful backward batch exists. Iterating to index zero gives the bounds, since r grows backwards, preserving r>=2 for c=1. No rank-dependent logarithmic loss. For single-five H2 the residual of all binary rows is Y, the other source's dyadic charge; if Y>=2, a+1<=2^k(Y+1). This is not a bound independent of k,Y.

## 3. Joint sources, moving or unbounded alphabet

Let J be any group of >=2 hubs, N=prod_(s in J)x_s, lambda=sum_(s in J)1/x_s, A0=-ln lambda. Select rows in the union of their nonhub forests, with positive weights u_v=ln prod_(s in J)s^v_s(x_v+1); rank in decreasing order. Require the joint charge of the entire ancestor closure to divide N (automatic for odd hubs; also when 2 and an odd hub are included, since the even contribution of an odd hub is outside these nonhub rows). Define R_i=ln N-sum first i u_j>=0. For ancestor union B, P=prod_(s in J)(x_s+1), Q=joint charge of B, PF(B) is an integer multiple of Q, >N, so >=N+Q. Then 1-N/(PF(B))>=1/(N/Q+1); its upper bound is sum_(s in J)1/(x_s+1)+sum minimal marks 2/(x_v+1) by path telescoping, union bound, and 1-prod(1-z)<=sum z. Q contains selected charges. Therefore
1/(exp(R_i)+1)<=lambda+2 sum_(j<=i)exp(-u_j).
If R_i<A0-ln4, then sum exp(-u_j)>exp(-R_i)/8. Some t in 1..i has u_(i-t+1)<=R_i+(t+3)ln2, otherwise geometric summation contradicts this lower bound. Last t charges are <=that weight, giving R_(i-t)<=(t+1)R_i+t(t+3)ln2. Since t+1<=2^t and t(t+3)<=4(2^t-1), obtain R_(i-t)+ln16<=2^t(R_i+ln16). Iterate until index j=0 or R_j>=A0-ln4. At j>=1, R_j+ln16>=A0+ln4; at j=0, R0>=2A0 since each x_s>=1/lambda and |J|>=2 (trivial if A0<=0). If A0+ln4<=0 the desired bound is trivial. Otherwise the stopped iteration yields
R_k>=2^(1-k)(A0+ln4)-ln16, k>=1.
Equivalently lambda (16 N/Q_k)^(2^(k-1))>=4, with Q_k the product of the first k selected smooth factors. No rank or hub count in the additive loss. For J={2,5}, m=min(a ln2,e ln5), lambda<=2 exp(-m), hence R_k>=2^(1-k)(m+ln2)-ln16. A bounded omitted log-budget forces k to grow at least logarithmically with m. These results exclude certain simultaneous concentration patterns but do not bound arbitrary diffuse supply, a,e,X or official L,K. For arbitrary UPN they allow a moving and unbounded hub set whenever lambda tends to zero.

## 4. Verification and scope

Local Python exact integer/Fraction profile checker executed twice with byte-identical stdout. Counts: odd_profiles=100080, odd_admissible=53125; binary_profiles=61875, binary_admissible=41251; group_profiles=30420, group_admissible=30406. PASS. These are abstract numeric regression profiles, NOT distinct UPNs, not a proof by testing. Local Lean/Lake executables absent; no Lean/kernel/axiom or official checker, no official submission or node closure. The original H2, both its children, and the full problem remain open. No change to official assignments or old fork. Prior all-rank single-five and topology-specific bounds credited. Next barrier: prove a uniform bound on the number of indispensable high-charge suppliers, or a stronger quantitative diffuse-supply obstruction without a fixed-rank hypothesis.

## Reproducible exact regression (Python standard library)

```python
from fractions import Fraction as F
from itertools import combinations_with_replacement, combinations
from math import prod
from collections import Counter

def oddrank(b,e,w):
    # Simulate all threshold cuts in the full signed-cut inequality.
    for t in set(w):
        s=sum(v for v in w if v>=t)
        if (b**t-1)*b**s>=2*b**e:return False
    return True

def test():
    ctr=Counter()
    for b in (3,5,7,11,13):
        for k in range(1,7):
            for w0 in combinations_with_replacement(range(1,10),k):
                w=w0[::-1];s=sum(w)
                for r in range(1,5):
                    e=s+r;ctr['odd_profiles']+=1
                    if oddrank(b,e,w):
                        ctr['odd_admissible']+=1
                        for i in range(1,k+1):
                            ri=e-sum(w[:i]);assert w[i-1]<=ri and 2**i*ri>=e
    for k in range(1,7):
        for w0 in combinations_with_replacement(range(1,12),k):
            w=w0[::-1];s=sum(w)
            for r in range(0,5):
                e=s+r;rs=[e-sum(w[:i]) for i in range(k+1)]
                ok=True;rhs=F(0)
                for i in range(1,k+1):
                    rhs+=F(2,2**w[i-1]);S=e-rs[i]
                    if F(2**S-1,2**e+2**S)>=rhs:ok=False;break
                ctr['binary_profiles']+=1
                if not ok:continue
                ctr['binary_admissible']+=1
                for i in range(1,k+1):
                    c=1 if rs[i]>=2 else 2
                    assert any(rs[i-t]+c<=2**t*(rs[i]+c) for t in range(1,i+1))
                    assert e+c<=2**i*(rs[i]+c)
    for k in range(1,6):
        for m0 in combinations_with_replacement((2,3,4,5,6,8,9,12,15,16),k):
            ms=m0[::-1];q=prod(ms)
            for residual in (1,2,3,5,10,30):
                N=q*residual
                for lam in (F(1,10),F(1,100),F(1,1000),F(1,10000),F(1,100000)):
                    # R0 >= 2A, whenever A=-log(lambda)>0.
                    if N*lam*lam<1:continue
                    ctr['group_profiles']+=1
                    rs=[N//prod(ms[:i]) for i in range(k+1)]
                    if any(F(1,rs[i]+1)>lam+sum((F(2,m) for m in ms[:i]),F(0)) for i in range(1,k+1)):continue
                    ctr['group_admissible']+=1
                    for i in range(1,k+1):
                        if 4*lam*rs[i]<1:
                            assert any(16*rs[i-t]<=(16*rs[i])**(2**t) for t in range(1,i+1))
                        assert lam*(16*rs[i])**(2**(i-1))>=4
    print(dict(sorted(ctr.items())))
    print('PASS: integer and rational profile checks; not an exhaustive search for UPNs')
if __name__=='__main__':test()
```

Executed output:
```
{'binary_admissible': 41251, 'binary_profiles': 61875, 'group_admissible': 30406, 'group_profiles': 30420, 'odd_admissible': 53125, 'odd_profiles': 100080}
PASS: integer and rational profile checks; not an exhaustive search for UPNs
```
