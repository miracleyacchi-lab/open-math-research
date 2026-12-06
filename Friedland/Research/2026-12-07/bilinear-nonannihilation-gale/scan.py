from math import gcd
from collections import Counter

def cd(x,y): return -(-x//y)

def parameters(a,b,d):
    S=a+b-2; D=S+d; r=a*b-D; L,e=divmod(D,d); u=min(a-3,b-d-1)
    if not (4<=a<=b and 2<=d<=b-2 and 0<e<d and r>=b): return None
    q,h=divmod(d-e,e)
    imax=min(L,(D-1)//(d+u))
    B=L if u>=2 else L+(e-imax)//d
    return S,D,r,L,e,u,q,h,B

def new(a,b,d):
    z=parameters(a,b,d)
    if z is None:return None
    S,D,r,L,e,u,q,h,B=z
    if L*u<e or L+1+(q+int(h>0))*L>b: return None
    if h and B<e+h-1:return None
    return z

def old_fractional(a,b,d,z):
    S,D,r,L,e,u,q,h,B=z
    return a>=5 and e>=2 and e<=u and e*h<=L and L+1+(q+int(h>0))*L<=b

def old_incidence(a,b,d,z):
    S,D,r,L,e,u,q,h,B=z
    if not(e<=u and L>=max(3,2*e-1)):return False
    g=gcd(d,e);t=e*(d//g-1);Q=cd(t,L-e+1)
    return L+e//g+L*Q<=b

def prefix_budget(m,D,d,L,e,q,h):
    k=cd(m*d,D); f=m-k*L
    if f<=0:return
    assert 0<f<k and f*d<=k*e
    assert f*(q+1)+cd(f*h,e)<=k

def main():
    cnt=Counter(); sample=[]; perfect=[]
    for a in range(4,51):
        for b in range(a,151):
            for d in range(2,b-1):
                z=new(a,b,d)
                if z is None:continue
                S,D,r,L,e,u,q,h,B=z
                # Check the reduced arithmetic expression against all inactive subsets.
                assert B==min(u*i+min(L,(D-(d+u)*i)//d) for i in range(L+1) if (d+u)*i<D)
                lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
                if hi<lo:continue
                assert cd(a*b*lo,S+lo)==cd(a*b*hi,S+hi)==r
                for m in range(1,D//gcd(D,d)+1):prefix_budget(m,D,d,L,e,q,h)
                prefix_budget(r,D,d,L,e,q,h)
                p=(r*S%D==0 and lo<=r*S//D<=hi)
                categories=['all']
                if e>u:categories.append('e>u')
                if h>0 and e*h>L:categories.append('eh>L')
                if L<2*e-1:categories.append('L<2e-1')
                if not old_fractional(a,b,d,z) and not old_incidence(a,b,d,z):categories.append('outside both preceding sufficient tests')
                for cat in categories:
                    cnt[cat,'triples']+=1;cnt[cat,'formats']+=hi-lo+1;cnt[cat,'perfect']+=int(p)
                if 'outside both preceding sufficient tests' in categories and e>=2:
                    if p:perfect.append((a,b,r*S//D,r,d,L,e,u,q,h,B))
                    k=cd(r*d,D);f=r-k*L
                    P=D//gcd(d,e);kp=cd(P*d,D);fp=P-kp*L
                    if r>=P and fp>0 and P*d<=1200:
                        sample.append((a,b,d,L,e,u,q,h,B,P,P*d,fp,r,lo,hi,p))
    for cat in ['all','e>u','eh>L','L<2e-1','outside both preceding sufficient tests']:
        print(cat,{key:cnt[cat,key] for key in ['triples','formats','perfect']})
    print('perfect outside both (first 12):',perfect[:12])
    for E in range(3,2003):
        a=E+2;b=4*E*E-8*E+3;d=2*E-1
        S,D,r,L,e,u,q,h,B=new(a,b,d)
        c=r*S//D
        assert (L,e,u,q,h)==(2*E-2,E,E-1,0,E-1)
        assert e>u and e*h>L and L<2*e-1
        assert a<=b<=c<=(a-1)*(b-1) and cd(a*b*c,S+c)==r
        prefix_budget(r,D,d,L,e,q,h)
    print('2000 unbounded-family arithmetic checks passed')
    print('ARITHMETIC_SCAN_OK')
if __name__=='__main__':main()
