# Verification observations and exact arithmetic replay
Paper proof: efa55cabf7a40dc2a798805660394e6ea73bfc4a.
Executed compact replay: 73a1b2112df586d9dca77781d78629379cfcd1bf, blob 27a68877baa586736bb1392975a01062ed229c56.
All ranks are exact over F_1000003. The initial dense whole-quotient test stopped at time limit; the final tests use exact block elimination of actual quotient arms. None of the finite tests is a hypothesis of the general proofs.

```text
conormal 4 14 2 9 18
conormal 5 18 2 11 22
conormal 5 18 2 12 23
conormal 7 23 2 15 30
conormal 8 32 2 20 40
conormal 4 25 3 10 30
conormal 5 30 3 12 36
conormal 6 45 4 13 52
conormal 6 45 4 14 53
conormal 4 43 5 10 50
conormal 7 58 5 13 65
conormal 7 58 5 14 68
conormal 4 55 6 10 60
conormal 4 55 6 11 63
conormal 5 72 7 11 77
conormal 5 72 7 12 82
paired 4 17 2/2
paired 4 25 2/2
paired 5 18 2/2
paired 6 27 2/2
paired 7 24 2/2
paired 8 33 2/2
actual quotient block rank 4 25 66 1914
actual quotient block rank 5 18 61 1403
```

Exact arithmetic comparison to the selected earlier direct donor rule, NOT the entire previous research or literature:

```python
from collections import Counter
def admissible(a,b,p,K):
    M=b-p; u=(K+p)//(p+1); v=K-u
    return p>=2 and 2<=K<=M and u<=v<=p*u and v>=a-1 and M>=(p+1)*u
def interval(a,b,p):
    L=a+b-2; n=a*b-L-p; E=L+p
    return max(b+1,(n-1)*L//(E+1)+1), min((a-1)*(b-1)-1,n*L//E)
def donor_hi(n,g):return n*(g+1)//(g+2) if g>=1 else -1
def count(lo,hi):return max(0,hi-lo+1)
for B in (50,100):
    total=old=new=paired=0; improved=Counter(); allK=0; perfect=0
    for a in range(4,B+1):
        for b in range(a,B+1):
            L=a+b-2
            rmin=(a*b*(b+1)+L+b)//(L+b+1)
            for p in range(2,a*b-L-rmin+1):
                lo,hi=interval(a,b,p)
                if lo>hi:continue
                total+=hi-lo+1
                E=L+p;n=a*b-E;K0=E//p;K1=(E+p-1)//p
                Kmax=min(K0,(p+1)*((b-p)//(p+1)),b-p)
                g0=min(a-2,K0-2);g1=max(g0,Kmax-2) if admissible(a,b,p,Kmax) else g0
                lo=max(lo,n//2+1);hi=min(hi,n-1)
                if lo>hi:continue
                oldhi=min(hi,donor_hi(n,g0));newhi=min(hi,donor_hi(n,g1))
                o=count(lo,oldhi);z=count(lo,newhi)
                old+=o;new+=z
                if p==2 and b>=2*a+8:paired+=hi-lo+1-z
                if admissible(a,b,p,K0) and admissible(a,b,p,K1):allK+=hi-lo+1
                if z>o:
                    improved[p]+=z-o
                    if n*L%E==0 and lo<=n*L//E<=newhi and n*L//E>oldhi:perfect+=1
    print(B,total,old,new,paired,new-old+paired,allK,perfect)
    print(dict(sorted(improved.items())))
```

Observed:
- axes <=50: 701907 strict p>=2 formats; old direct 85225; new grid 93048; paired +36; combined +7859; both conormal thresholds applicable to 9495 formats in double/single regime; new grid perfect budgets 60.
- axes <=100: 11870853 strict p>=2 formats; old direct 1070967; new grid 1142555; paired +234; combined +71822; both conormal thresholds applicable to 83617 formats in double/single regime; new grid perfect budgets 211.
- axes <=100 grid improvement by p: {2:32368,3:15211,4:8515,5:5283,6:3388,7:2275,8:1485,9:983,10:646,11:433,12:281,13:200,14:157,15:87,16:82,17:55,18:32,19:35,20:28,21:9,22:9,23:10,24:9,25:7}.
- Examples requiring splitting: (4,25,66), p=2, n=71, D0=5, S=61, g=12, private 60, shared 1; (5,18,61), p=2, n=67, D0=6, S=55, g=9, private 54, shared 1.

Next: extend the independent hyperplane-restriction proof from p=2 to arbitrary remainder E mod p, rather than inferring it from uniform sum ranks (which the direct-sum counterexample rules out). Handle balanced formats outside the explicit missing-grid criterion by a different configuration. No H2 formalization, Lean, official PR, or independent third-party review.
