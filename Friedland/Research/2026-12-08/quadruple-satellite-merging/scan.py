"""Exact integer comparisons of specified group-allocation bounds; not a coverage count."""
from math import gcd,lcm

def plans(a,types):
    return [(p,q,s) for s in range(a//4+1 if 4 in types else 1) for q in range((a-4*s)//3+1) if (a-4*s-3*q)%2==0 for p in [(a-4*s-3*q)//2]]

def cap_for(plan,H,L,r):
    ds=(2,3,4);deltas=[(d*H)%L for d in ds];ts=[(d*H)//L for d in ds]
    k=r-sum(n*t for n,t in zip(plan,ts));assert k>=0
    corank=sum(n*e for n,e in zip(plan,deltas))
    for i in sorted(range(3),key=lambda i:deltas[i],reverse=True):
        z=min(k,plan[i]);corank-=z*deltas[i];k-=z
    return corank

def run():
    N=better=oldzero=newzero=oldGzero=newGzero=improvedG=0
    oldsum=newsum=0; examples=[];kdown=0;maxdown=0
    for a in range(9,102,2):
        oldp=plans(a,(2,3));newp=plans(a,(2,3,4));q=(a-3)//4;rem=a-3-4*q
        grouped=(rem//2,1,q)
        assert sum(i*n for i,n in zip((2,3,4),grouped))==a
        for m in range(a,10*a+1):
            r=(a*m*m+a+2*m-3)//(a+2*m-2);L=2*m-2;H=m*m-r
            T,U,V=[d*r//a for d in (2,3,4)]
            assert 2<=T and T+1<=m and 3<=U and 2*(U+1)<=3*m-2 and m<=V and V+1<=2*m-4
            t2,t3,t4=[d*H//L for d in (2,3,4)]
            assert 2<=t2 and t2+1<=m and 3<=t3 and 2*(t3+1)<=3*m-2 and m<=t4 and t4+1<=2*m-4
            k0=r-(a-3)//2*T-U;k1=r-sum(n*t for n,t in zip(grouped,(T,U,V)))
            assert 0<=k1<=a//4 and k1<=k0
            kdown+=k1<k0;maxdown=max(maxdown,k0-k1)
            old=min(cap_for(p,H,L,r) for p in oldp);new=min(cap_for(p,H,L,r) for p in newp)
            G=lcm(gcd(r,a),gcd(r,m));assert new<=old
            N+=1;better+=new<old;oldzero+=old==0;newzero+=new==0;oldGzero+=old<G;newGzero+=new<G;improvedG+=new//G<old//G;oldsum+=old;newsum+=new
            if old>=G and new<G and len(examples)<12:examples.append((a,m,r,G,old,new))
    print('a=9..101 odd, a<=m<=10a:',N)
    print('four groups lower k:',kdown,'max decrease',maxdown)
    print('raw improved',better,'raw zero',oldzero,newzero,'sum caps',oldsum,newsum)
    print('divisibility rounded improved',improvedG,'zero',oldGzero,newGzero,'examples',examples)
    for a in (9,11,13,17,19,101,1001,10001):
        for m in (a,2*a,a*a,10**9):
            r=(a*m*m+a+2*m-3)//(a+2*m-2);L=2*m-2;H=m*m-r;T,U,V=[d*r//a for d in (2,3,4)];q=(a-3)//4;rem=a-3-4*q
            k0=r-(a-3)//2*T-U;k1=r-(rem//2)*T-U-q*V
            assert 0<=k1<=a//4 and k1<=k0
            assert 2<=T and T+1<=m and 3<=U and 2*(U+1)<=3*m-2 and m<=V and V+1<=2*m-4
    print('32 large-width controls pass')
if __name__=='__main__':run()
