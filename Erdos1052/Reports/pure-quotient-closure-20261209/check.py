"""Complete integer bitset certificate for the scale-eight pure quotient gap."""
from math import lcm
L=(3,5,7,11,13)
M=lcm(*L,*(q-1 for q in L));T=8;D=1<<T;MASK=(1<<D)-1

def prefixes(m,t):
    if any((m+t)%q==0 for q in L):return set()
    r=tuple((pow(2,m+t,q)-1)%q for q in L)
    if 0 in r:return set()
    ans=set()
    def rec(z,s,r):
        ans.add(s)
        for h in range(1,T-z+1,2):
            rr=tuple((pow(2,h,q)*u-1)%q for q,u in zip(L,r))
            if 0 not in rr:rec(z+h,s+(1<<(T-z-h)),rr)
    rec(t,1<<(T-t),r)
    return ans

def main():
    total=eligible=best=0
    for m in range(0,M,4):
        if m%3!=1 or m%5 not in (0,2,3):continue
        total+=1;first=prefixes(m,1)
        if not first:continue
        eligible+=1;s=sum(1<<v for v in first)
        for t in (3,5,7):
            old=s
            for v in prefixes(m,t):s|=old<<v
            s&=MASK
        assert s!=0 and s.bit_length()-1<=250
        best=max(best,s.bit_length()-1)
    assert (M,total,eligible,best)==(60060,3003,2160,250)
    print('M',M,'residues',total,'eligible',eligible,'max',best,'gap',D-best,'PASS')
if __name__=='__main__':main()
