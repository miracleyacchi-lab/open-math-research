# All-layer q-adic precision for odd five-source packets (2026-12-11)
Status M/C/O: paper proof and arithmetic regression, no Lean or official closure. Exact parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and R2 f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 were fetched from upstream main; PR169273 merged December 5 (reduction only). Main ledger blob f52abf45bf2d5b1e85daa7e668b612d24822f8b3 was initially read; recent entries through contaminated-packet-rank34 were inspected. Credit ../wieferich-matching-leaf-packets-20261211/PROOF.md and ../contaminated-packet-rank34-20261211/PROOF.md. No full archive-wide reproof or world-priority claim.

## Theorem
Assume exact single-five balance (E), e odd>1, q>=4096 a prime divisor of e, d=q^j|e, j>=1. Write Q_d=Phi_(2d)(5). If every ordinary true root of Q_d is a leaf, let A=sum(h-1) over its pure roots 2^h-1 and W=sum(w) over its mixed roots 2*5^w-1. Set u_b=v_q(b^(q-1)-1), u=min(u_2,u_5), m=max(u,j), f_b=(b^(q-1)-1)/q^u and B=5(q-1)q^(j-1)/6-2W. Then
    2 A f_2 == B f_5 (mod q^m),
    v_q(A)-v_q(B)=u_5-u_2,
    |u_5-u_2|<j.
This extends the earlier j=1 valuation match and the j<=u congruence to arbitrary j, without assuming equal valuations or bounding leaf count. For fixed q all layers j<=|u_5-u_2| must contain a nonleaf true root. Combine (not double count) with the prior window A0<=j<=2u_5-A0, A0=min{k>=1:q^k>ell^2 log2(5)}, ell=lcm(2,ord_q(5)). If J=v_q(e), at most max(0,min(J,2u_5-A0)-max(A0,|u_5-u_2|+1)+1) layers can be leaf-only; the difference from J lower-bounds the number of distinct nonleaf true roots. Previous all-layer census through 2e8 and other stronger exclusions retained.

## Proof
Squarefree unique supply implies q=1 mod6 and every prime p|Q_d has ord_p(5)=2d, so q^j|p-1. Since 3 is supplied by 5^e+1, p=1 mod3. A pure leaf is p=2^h-1 with h odd prime>=3; for a mixed leaf p=2^h5^w-1, w>0, quadratic reciprocity gives (5/p)=1. The even order forces p=1 mod4, so h=1 and w is even. For a mixed leaf 2^d=1 mod p. Writing d=kw+r, 0<=r<w, gives p|(2^k+5^r), hence 2^k>5^w and w^2<d/log2(5).

We use the size estimates from the prior Wieferich matching proof, rederived here. Write lambda=log2(5), H=sum h over k pure roots and r mixed roots. Distinct odd heights give k(k+2)<=H. Distinct positive even w<sqrt(d/lambda) give r<sqrt(d/lambda)/2 and W<d/(4lambda)+sqrt(d/lambda)/2. As F=prod_{p|Q_d}(1+1/p)<2 and (5/6)5^((1-1/q)d)<Q_d<5^((1-1/q)d), we have H+r+lambda W=log2(Q_d F) and H<lambda d. Using 23/10<lambda<5/2 and q>=4096 yields W<d/8 and 2d<A=H-k<2.5d: the lower estimate is A>(41/20-5/(2q))d-3sqrt(d)-3>2d. Thus 0<B<d and neither A nor B is divisible by q^j.

For any row p=2b^z-1 (b=2 or 5), let t=v_q(z). By LTE, v_q(b^z-1)=u_b+t>=j, hence >=max(j,u_b). Expand b^((q-1)z) in two ways:
    (1+(b^z-1))^(q-1) = (1+(b^(q-1)-1))^z.
The left nonlinear terms have valuation >=2max(j,u_b)>=u+m. For each k>=2, v_q(binomial(z,k))>=t-v_q(k); because q odd, v_q(k)<=k-2, so the right nonlinear term has valuation >=2u_b+t>=u_b+max(j,u_b)>=u+m. Consequently
    (q-1)(b^z-1) == z(b^(q-1)-1) (mod q^(u+m)).
All p-1 are multiples of q^m, so multiplying rows gives
    (q-1)(Q_d-1) == 2 A(2^(q-1)-1)+2 W(5^(q-1)-1) (mod q^(u+m)).
Set x=5^(q^(j-1)). Then Q_d-1=x(x^(q-1)-1)/(x+1); x/(x+1)==5/6 mod q^u5 because q-1 divides q^(j-1)-1 (also valid at j=1). By the same binomial error estimate,
    x^(q-1)-1 == q^(j-1)(5^(q-1)-1) (mod q^(2u_5+j-1)).
Since 2u_5+j-1>=u+m, this yields the claimed congruence after division by q^u. All rational denominators here are units modulo q powers.

If u_2<=u_5, f_2 is a unit; v_q(A)<j<=m. Congruence forces v_q(B f_5)=v_q(A), hence v_q(A)-v_q(B)=u_5-u_2<j. In the other direction f_5 is a unit and v_q(B)<j, giving the same equality and strict absolute bound. Distinct cyclotomic packets have disjoint true roots, so the count follows. No assumption on other packets, forest depth, transfer budget or a. This is a nonleaf obstruction, not a bound on the number of nonleaves or on a or e. Even e, sibling 8|e and general problem not newly closed.

## Executed modular regression
Local Python standard library exact modular arithmetic returned PASS 4680 row identities, 78 packet identities, 780 product identities. This includes q=1093,3511 (u2,u5)=(2,1), and synthetic q=20771,40487 (1,2); the latter are arithmetic controls and need not satisfy actual exponent residue restrictions. Regression verifies algebraic identities, not actual UPN witnesses. Reproduce with:
```python
from math import prod
def order(b,q):
    x=1
    for k in range(1,q):
        x=x*b%q
        if x==1:return k
    raise AssertionError
def u(b,q):
    k=1
    while pow(b,q-1,q**(k+1))==1:k+=1
    return k
qs=[7,13,19,31,37,61,73,97,1093,3511,20771,40487,65537]
rows=packets=products=0
for q in qs:
    us={b:u(b,q) for b in [2,5]}; k=min(us.values())
    for j in range(1,7):
        m=max(k,j); M=q**(k+m)
        x=pow(5,q**(j-1),M)
        D=x*(pow(x,q-1,M)-1)*pow(x+1,-1,M)%M
        assert (D-5*pow(6,-1,M)*q**(j-1)*(pow(5,q-1,M)-1))%M==0
        packets+=1
        res=[]
        for b in [2,5]:
            step=order(b,q)*q**max(0,j-us[b])
            for t in range(1,31):
                z=step*t; y=pow(b,z,M)
                assert (y-1)%q**max(j,us[b])==0
                assert ((q-1)*(y-1)-z*(pow(b,q-1,M)-1))%M==0
                rows+=1; res.append((b,z,(2*y-1)%M))
        for start in range(0,50,5):
            group=res[start:start+5]+res[-start-5:len(res)-start if start else len(res)]
            Q=prod(p for _,_,p in group)%M
            A=sum(z for b,z,_ in group if b==2)
            W=sum(z for b,z,_ in group if b==5)
            assert ((q-1)*(Q-1)-2*A*(pow(2,q-1,M)-1)-2*W*(pow(5,q-1,M)-1))%M==0
            products+=1
print('PASS',rows,'row identities,',packets,'packet identities,',products,'products')
```
No Lean/kernel/axiom/official checker or submission; no universal upper bound or progress percentage. Published as additive single small handwritten report; no active import changes or generated data. Full lease/notes/tree/priority audit incomplete. The actual checkout storage-guard script was not executed; a single small text-file addition is checked against file and aggregate size limits before write. Large shared historical ledger left unchanged to avoid concurrent rewriting.
