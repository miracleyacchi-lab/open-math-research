from math import gcd
from collections import Counter

def cd(x,y):return -(-x//y)

def criterion(a,b,d):
    S=a+b-2;D=S+d;r=a*b-D;L,e=divmod(D,d);u=min(a-3,b-d-1)
    if not(4<=a<=b and 2<=d<=b-2 and r>0 and 1<=e<=u and L>=max(3,2*e-1)):return None
    g=gcd(d,e); n=L+e//g;N=d//g-1;t=e*N; q=cd(t,L-e+1)
    if n+q*L>b or q>N:return None
    return S,D,r,L,e,u,g,n,N,t,q

def check_remainders(d,D,L,e,g,n,N,t,q,b):
    P=D//g;R=d//g
    for m in range(1,P+1):
        k=cd(m*d,D);j=m-k*L
        if j<=0:continue
        T=j*d-e; Q=cd(T,L-e+1)
        assert 1<=j<=e//g and T>0 and T<=(k-1)*e and Q<=k-1 and L+j+L*Q<=b

if __name__=='__main__':
    cnt=Counter();samples=[];exact=[];oldmiss=[];perfect=[]
    for a in range(4,51):
        for b in range(a,151):
            for d in range(2,b-1):
                z=criterion(a,b,d)
                if z is None:continue
                S,D,r,L,e,u,g,n,N,t,q=z
                lo=max(b,((r-1)*S)//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
                if lo>hi:continue
                assert cd(a*b*lo,S+lo)==r and cd(a*b*hi,S+hi)==r
                check_remainders(d,D,L,e,g,n,N,t,q,b)
                cnt['triples']+=1;cnt['formats']+=hi-lo+1
                if e==1:continue
                cnt['e>=2 triples']+=1;cnt['e>=2 formats']+=hi-lo+1
                if D//g>b:
                    cnt['e>=2 period>b triples']+=1;cnt['e>=2 period>b formats']+=hi-lo+1
                    if len(oldmiss)<30:oldmiss.append((a,b,d,L,e,g,D//g,q,r,lo,hi))
                if r*S%D==0 and lo<=r*S//D<=hi:
                    cnt['e>=2 perfect']+=1
                    if D//g>b:
                        cnt['e>=2 perfect period>b']+=1;perfect.append((a,b,r*S//D,r,d,L,e,g,D//g,q))
                if r>=D//g and D//g*d<=1200:samples.append((a,b,d,L,e,g,D//g,q,r))
    print(dict(cnt));print('period>b examples',oldmiss);print('perfect period>b',perfect[:35]);print('samples',sorted(samples,key=lambda x:(x[4],x[6]*x[2]))[:35])
