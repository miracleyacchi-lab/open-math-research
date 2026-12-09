"""Finite arithmetic comparison only, not evidence of worldwide novelty."""
from collections import Counter

C=Counter();samples=[]
for a in range(9,301,2):
    for m in range(a+1,min(2*a*a+1,100000),2):
        L=a+m-2;D=L+m;r=(a*m*m+D-1)//D;p=m//2;t,k=divmod(r,p);d=2*a*m-t*L-2*r
        if not (1<=k<p and d>=2 and 3<=t<a):continue
        if t%2==0 and d%2==0 and d<=t+2 and a>=t+1 and m>=t+2:
            old=1+(a-t-1)//d+(m-t-2)//d
            new=1+(a+m-2*t-3)//d
        elif t%2==1 and d%2==1 and 3<=d<=min(t+2,3*(t-2)) and a>=t+2 and m>=t+3:
            old=1+2*((a-t-2)//(2*d))+2*((m-t-3)//(2*d))
            T=a+m-2*t-3;q=T//d
            new=1+q-int(q>0 and q%2==0 and T==q*d)
        else:continue
        assert new>=old
        C['eligible']+=1;C['old']+=int(k*old>=p);C['new']+=int(k*new>=p)
        if k*old<p<=k*new and len(samples)<8:samples.append((a,m,t,d,k,r,p,old,new))
print(dict(C));print('gain',C['new']-C['old']);print('first examples',samples)
