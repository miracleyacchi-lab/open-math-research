# Simple doubling arms: residue rigidity and effective high-dyadic packet obstruction (2026-12-11 JST)

Status M/C/O: paper proofs and executed exact arithmetic controls; no registered node solved. Exact parent/R2 readback blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6. Shared ledger cf8c2045cb2be85975f9c9df36b09ffc7059eaad inspected through repeated-successor-rank. Credit valuation-coset-compressed-forest-20261211 (323f43c), sparse-trinomial-mass-20261211 (pure arm Fermat and primitive-root congruences), earlier odd leaf order and even-packet nonleaf obstruction. The new application is to entire multiplier-two arms, aggregate mixed-arm mass, and the explicit high-dyadic packet obstruction. Not an archive-wide reproof or world-priority claim.

## 1. Definitions and packet order

Exact single-five balance E: (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p. Distinct ordinary primes P exclude 2,5 and each has unique supply. Write e=b*u, b=2^s, u odd. For d|u put N=b*d and Q_d=Phi_(2d)(5^b), with ordinary root product Q_d/2^c, c=[d=1]. Every root p has ord_p(5)=2N: a smaller odd order index d' proper dividing d would put p in a different packet of 5^e+1 and duplicate its supply. A simple tree is an entire complete descendant tree consisting of one leaf x=2^h 5^w-1, h>=1,w>=0, and a chain p_i=2*p_(i-1)-1, i=1..t. Thus p_t=2^t(2^h5^w-2)+1. No bound on t. All labels are distinct ordinary primes.

## 2. Complete necessary residue classification

If w>0 then p_i=1-2^(i+1) mod5. The label i=3 would be divisible by5, which is forbidden, hence t<=2. For t=1,2 the root residue is 2,3 mod5 respectively, so by quadratic reciprocity (5/p_t)=-1 and v2(ord_p(5))=v2(p-1). When h>=2, v2(p-1)=t+1, so t=s. If t=0 and h>=2, root p=-1 mod5 and p=3 mod4; (5/p)=1 and its order is odd, contradiction. For h=1,t=0, the root is a quadratic residue case and LTE gives v2(p-1)=3+v2(w); hence v2(w)>=s-1. For h=1,t=1 or2, nonresidue and LTE give s=t+2+v2(w). In particular odd e permits only t=0,h=1 among mixed-seed simple trees, while s>=3 permits only h=1 and t<=2. For s>=4 every such mixed leaf has w>=b/16. No sufficient claim.

The primitive order gives d|(2^(h-1)5^w-1), since d|p-1 and d odd. Thus 5|d excludes every mixed-seed simple tree. For pure seeds w=0 the congruence is ord_d(2)|h-1; for h=1,w>0 it is ord_d(5)|w (when gcd(d,5)=1).

## 3. Unbounded-count aggregate and high-order exclusions

First the previous valuation-preserving torus lemma (Levin--Wang Theorem 1.13(a), DOI 10.1515/crelle-2019-0033) gives log p=o(N) uniformly for all simple roots of 5^N+1. Direct template F(M,V)=MV-2V+1, M=2^h5^w, V=2^t. Heights O(N) follow from x<=p, V<=p. For all valuation-preserving 2-adic perturbations v2(M)>0 and v2(V)>=0, F is a unit. Thus all exceptional translates are removed by the preceding torus descent; no assumption of bounded t, h,w, or root count. This pointwise estimate is inherited; it is not legitimate to sum uncontrolled individual o(N).

NEW aggregate: fix H. For all mixed simple roots h<=H, t<=2, put A=2^(h+t), C=2^(t+1)-1. Each p divides BOTH 5^(2N)-1 and A^(2N)-C^(2N), by raising A5^w=C modp to 2N. For each of the finitely many h,t pairs use the previous valuation-protected gcd lemma with rational S-unit X=(A/C)^(2N), Z=5^(2N), F=X-1 and source polynomial Z-1; S includes 2,3,5,7. The 2-adic valuation of X is positive, and the source constant is odd. Thus each COMMON gcd log outside S is o(N). Roots in S add O(1) because ordinary roots are distinct. Consequently the TOTAL log product over ALL mixed simple roots with h<=H is o(N), no root-count assumption and any e parity. In particular for s=0 or s>=3 this controls all mixed simple roots. The odd-e t0,h1 case is inherited; the even and positive-depth cases are the extension.

For d>1 and fixed delta>0, ord_d(2)>=delta*N excludes every pure simple root at sufficiently large N by h-1>=ord_d(2) and log p>=log x. Likewise ord_d(5)>=delta*N excludes h=1 mixed simple roots. Hence in s=0 or s>=3, high order of BOTH bases excludes every simple root, whereas just high order of 2 implies total simple-root log mass o(N) by the aggregate result. For prime-power d=q^j, log Q_d >= (1-1/q)N log5-log2 >= (2/3)N log5-log2; thus the log product of NON-simple roots is log Q_d-o(N) under the latter premise. If 5|d, high order of 2 alone excludes all simple roots in ALL parities.

For s=1,2 and d=q^j with q!=2,5, q=3 mod4, and (2/q)!=(5/q), suppose both orders>=delta*N. Above thresholds an all-simple packet would consist entirely of mixed h>=2,t=s roots. h=2 is impossible: w must be odd for the seed to be prime (even h,w gives difference of two squares); the congruence d|2^(h-1)5^w-1 would imply (2/q)(5/q)=1. Thus h>=3. All roots equal 2 mod5 (s1) or 3 mod5 (s2), and Q_d=1 mod5, so their number R is divisible by4. All roots equal 1-2^(s+1) mod 2^(s+3), and this residue to the fourth power is 1 mod 2^(s+3). But with X=5^(b*q^(j-1)), Q_d-1=X*(X^(q-1)-1)/(X+1), and LTE gives v2(Q_d-1)=s+1+v2(q-1)=s+2, contradiction. At least one non-simple root. This also holds along every fixed such q and fixed s=1,2 for all sufficiently high j, since order lifting gives ord_(q^j)(r)=ord_q(r)*q^max(0,j-v_q(r^(q-1)-1)) for r=2,5. Threshold qualitative. For fixed q and fixed s=0 or >=3 (q!=5), all sufficiently high layers have NO simple roots, by the same lifting. Fixed q=5 similarly via no mixed seed and high order of 2; note original H2 excludes 5|u for b=1,2,4, so that case is relevant only in the sibling.

## 4. NEW effective high-dyadic obstruction independent of all order assumptions

Theorem. For ANY exact E with s=v2(e)>=512, EVERY divisor d|u satisfying d<=b^1000000 has at least one non-simple true-root tree. Includes the base packet d=1 without any restriction on u. If u<=b^1000000, applies to every packet. No assumption of bounded leaf count, branching, depth, transfer, other trees or a.

Proof. For pure simple arms x=2^h-1, h>=2, set H0=h-1. The root has v2(p-1)=t+1, so t>=s. Let k=v2(H0), and F_k=2^(2^k)+1. Since 2^H0=-1 mod F_k, the two labels i=2^(k+1)-2 and i=2^(k+2)-2 are divisible by F_k. They cannot both occur in a distinct prime path; hence t<4*2^k-2. This is the inherited Fermat obstruction. For a prime r with ord_r(2)=r-1, if 2^H0 !=1 modr then the affine labels hit zero twice in 2(r-1) consecutive positions. Hence t+1>=2(r-1) implies r-1|H0, again by distinct prime labels.

Take P0=(3,5,11,13,19,29,37,53,59,61,67,83,101,107,131,139,149,163,173,179), all exact primitive-root checks passed. Put M=lcm(odd parts of r-1)=416011035763548225. Since t>=s>=512, all congruences apply, yielding H0>=M*2^k>M(t+2)/4>=Ms/4. This extends the earlier 16-prime pure arm congruence set for a different application.

For any such arm, log abundance <= sum_i 1/p_i <= 2/(x-1). Distinct pure seeds give distinct h, so total pure-arm log abundance <=8*2^(-Ms/4). By section 2, every mixed seed is h=1,w>=b/16, and distinct mixed seeds give distinct w. Thus total mixed-arm log abundance <=3*5^(-b/16). These estimates allow arbitrary numbers of arms and depths; no extrapolation from bounded search.

Suppose all roots of the packet are simple. Write F for the abundance of all their ordinary vertices, H for sum of dyadic charges, W for sum of five-charges, D=b*phi(d), c=[d=1]. Exact cancellation gives 2^(H+c)5^W=Q_d F. Mobius product gives |log(Q_d/5^D)|<=sum_(l|d)5^(-bl)<2*5^-b, including d=1. Therefore with G=2^(H+c)5^(W-D)-1,
 |log(1+G)| <= 8*2^(-Ms/4)+3*5^(-b/16)+2*5^-b
 <= 13*2^(-Ms/4),
since b/16>=Ms for s>=512 (checked at 512, persists by doubling). This is <1/2. Hence |G|<=26*2^(-Ms/4). Also G!=0 by H+c>0 and multiplicative independence of 2,5. F<2 by exact E, so the exponents H+c and |W-D| are bounded by B=4N+4. If W-D=0 then |G|>=1 already contradicts the upper bound. Otherwise Matveev's rational two-log bound (rational form: 1.4*30^5*2^4.5*ln2*ln5<10^10) gives
 log |G| > -10^10*(1+ln B)
           > -10^10*(1000000+2)*s,
because N=b*d<=b^1000001 and B<=8N, ln2<1, s>=512. But ln26<4, ln2>1/2 imply log|G|<=4-Ms/8, strictly smaller than that lower bound by the exact integer margin (M-8*10^10*(1000000+2))*512>32. Contradiction. This is effective and unconditional, using a classical published theorem; no moving-target or ineffective gcd estimate needed in section 4.

Source for Matveev: 2000, DOI 10.1070/IM2000v064n06ABEH000314; rational specialization also Languasco et al., Theorem 2.1, https://pure.mpg.de/rest/items/item_3607286_6/component/file_3699621/content . Constant verified using 2^4.5<32, ln2<1, ln5<2. No claim to be optimal; 512 and 10^6 are conservative explicit choices, not empirical cutoffs.

## 5. Actual implications and limits

Let R be total number of five-source true ordinary roots and C count their non-simple complete trees. Every root tree contributes at least one leaf, and a non-simple tree contributes either >=2 leaves or >=1 internal exception as in official R2.H2 (internal smooth multiplier !=2, distinct from branching). Therefore L+K>=R+C using the actual full forest counts. In particular section 4 forces C at least the number of divisors d|u with d<=b^1000000, all in distinct packets. This is a necessary lower bound obtained without any uniform-complexity assumption; not an absolute upper bound, and no claim that the original H2, sibling, R2.H1 or R2.H2 has been proved. Arbitrarily complex trees still possible, and s<512 or bigger d not handled by section 4. Sections 2-3 handle the stated other parities.

## 6. Verification

Exact local Python standard-library replay run twice, each with Eratosthenes and independent trial-prime screening; both outputs identical. 43 genuine prime path endpoints <=2^21, 32 mixed, 21 even-order endpoints, 11 residual, 7 pure among those, 0 odd-source mixed in that finite box; 21 order relations, 14 common-gcd congruences. 1575 prime-power quotient valuation tests by alternating-sum and independently modular division, 120 residue cases, 13200 Legendre controls, 1320 count products, 20 explicit primitive root checks, 1024 Fermat divisibilities, 9640 double returns. No actual H2 solution witnesses. These tests check arithmetic identities, not prove the analytic theorem. No Lean/kernel/axiom checker, official submission, full archive priority or individual child-page access. Local exact checker SHA256 3558a04ce6a4b91c6252adb4ba4fb4200418adc754456890d35cedac1f5db282. The reproduction code is included below; the large shared ledger is not overwritten. New report within storage budgets; actual checkout guard not run.

Sources: https://www.erdosproblems.com/1052 ; https://lefttosolve.com/p/Erdos1052.erdos_1052 ; https://doi.org/10.1515/crelle-2019-0033 ; https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean .


```python
from math import isqrt, lcm

def valuation(n, q):
    assert n > 0
    k = 0
    while n % q == 0:
        n //= q
        k += 1
    return k

def sieve(B):
    p = bytearray(b'\x01') * (B+1)
    p[:2] = b'\x00\x00'
    for r in range(2, isqrt(B)+1):
        if p[r]:
            p[r*r::r] = b'\x00' * ((B-r*r)//r+1)
    return p

def trial(n):
    return n > 1 and all(n % r for r in range(2,isqrt(n)+1))

def v2order5(p):
    k=valuation(p-1,2)
    v=pow(5,(p-1)>>k,p)
    j=0
    while v!=1:
        v=v*v%p
        j+=1
        assert j<=k
    return j

def order5(p):
    n=p-1;d=2
    r=n
    while d*d<=n:
        if n%d==0:
            while n%d==0:n//=d
            while r%d==0 and pow(5,r//d,p)==1:r//=d
        d+=1
    if n>1:
        while r%n==0 and pow(5,r//n,p)==1:r//=n
    return r

def check(B, prime):
    roots=0; mixed=0; candidates=0; residual=0; pure=0; oddmixed=0; common_gcd=0; packet_relation=0
    h=1
    while (1<<h)-1<=B:
        w=0; m=1<<h
        while m-1<=B:
            x=m-1
            if x not in (2,5) and prime(x):
                t=0;p=x
                while p<=B and p!=5 and prime(p):
                    roots+=1
                    assert p==(1<<t)*(m-2)+1
                    if w>0:
                        mixed+=1
                        assert t<=2
                        assert p%5==(1-(1<<(t+1)))%5
                    k=v2order5(p)
                    if k>0:
                        candidates+=1;s=k-1
                        o=order5(p)
                        assert valuation(o,2)==k
                        N=o//2; d=N//(1<<s)
                        assert pow(5,N,p)==p-1
                        assert (m//2-1)%d==0
                        packet_relation+=1
                        if w>0:
                            A=1<<(h+t);D=(1<<(t+1))-1
                            assert pow(A,2*N,p)==pow(D,2*N,p)
                            common_gcd+=1
                        if w==0:
                            pure+=1
                        else:
                            if s==0:
                                oddmixed+=1
                                assert t==0 and h==1
                            if t==0:
                                assert h==1
                                assert valuation(w,2)>=max(0,s-1)
                            elif h==1:
                                assert s==t+2+valuation(w,2)
                            if h>=2:
                                residual+=1
                                assert s in (1,2) and t==s
                                assert valuation(p-1,2)==s+1
                                assert p%5==(2 if s==1 else 3)
                    t+=1;p=2*p-1
            w+=1;m*=5
        h+=1
    return roots,mixed,candidates,residual,pure,oddmixed,packet_relation,common_gcd

def packet_checks(B,prime):
    count=0; residue_count=0; legendre_count=0; product_count=0
    for q in range(3,B+1,2):
        if not prime(q):continue
        for s in range(0,7):
            b=1<<s; k=valuation(q-1,2)
            for j in range(1,6):
                M=1<<(s+k+2)
                x=pow(5,b*q**(j-1),M)
                # independent alternating-sum computation of Q
                acc=0
                for i in range(q):acc=(acc*x+(-1 if i%2 else 1))%M
                assert valuation((acc-1)%M,2)==s+k+1
                count+=1
                # Independent quotient modulo 2M (denominator has valuation one)
                x2=pow(5,b*q**(j-1),2*M)
                num=(pow(x2,q,2*M)+1)%(2*M)
                assert num%2==0
                assert acc==((num//2)*pow((x2+1)//2,-1,M))%M
                if s in (1,2) and q%4==3 and pow(2,(q-1)//2,q)!=pow(5,(q-1)//2,q):
                    for h in range(2,12):
                        for w in range(1,12):
                            if pow(2,h-1,q)*pow(5,w,q)%q==1:
                                # If h,w are both even, the seed is composite.
                                if not (h%2==0 and w%2==0):
                                    assert h!=2
                            legendre_count+=1
                    for r in range(4,45,4):
                        assert pow(1-(1<<(s+1)),r,1<<(s+3))==1
                        product_count+=1
                    residue_count+=1
    return count,residue_count,legendre_count,product_count

B=1<<21
p=sieve(B)
primary=check(B,p.__getitem__)
# Trial division independent on all sparse candidates (not all integers).
secondary=check(B,trial)
assert primary==secondary
print('arm controls (all, mixed, even-order, residual, pure, odd-source mixed, order relation, gcd congruence):',primary)
C=199
c1=packet_checks(C,p.__getitem__);c2=packet_checks(C,trial)
assert c1==c2
print('packet controls (valuation, q-residue cases, exponent pairs, count products):',c1)
print('PASS')

# Long pure-chain congruences and fully integer constant bounds.
P=(3,5,11,13,19,29,37,53,59,61,67,83,101,107,131,139,149,163,173,179)
for r in P:
    assert trial(r)
    assert len({pow(2,k,r) for k in range(r-1)})==r-1
M=lcm(*[(r-1)//(1<<valuation(r-1,2)) for r in P])
assert M==416011035763548225
assert 512+1>=2*(max(P)-1)
assert (1<<508)>M*512
assert M>8*10**16
# 1.4*30^5*2^4.5*log(2)*log(5)< 10^10, using 32,1,2.
assert 14*30**5*32*2<10*10**10
# M/8*s - ln(26) exceeds 10^10*(10^6+2)*s for s>=512.
assert (M-8*10**10*(10**6+2))*512>8*4
fermat=0; orbit=0
for H in range(1,513):
    k=valuation(H,2); F=(1<<(1<<k))+1
    for i in ((1<<(k+1))-2,(1<<(k+2))-2):
        assert (1+pow(2,i+1,F)*(pow(2,H,F)-1))%F==0
        fermat+=1
    for r in P:
        if pow(2,H,r)==1:continue
        hits=[i for i in range(2*(r-1)) if (1+pow(2,i+1,r)*(pow(2,H,r)-1))%r==0]
        assert len(hits)==2 and hits[1]-hits[0]==r-1
        orbit+=1
print('long-arm controls:',len(P),'primitive roots;',fermat,'Fermat divisibilities;',orbit,'double returns; M=',M)
print('ALL PASS')
```
