"""Exact arithmetic regression; counts are candidate strata, not H3 witnesses."""
def Q(a,b,k):
    A,B=a-k,b-k
    if A+B<k:return A*B
    lo,hi=max(0,k-B),min(A,k)
    w=max(lo,min(hi,(k+a-b)//2))
    return min(k*A+j*(b-a-k)+j*j for j in (w,min(hi,w+1)))
def D(A,B,t):
    return (t+B-1)//B if t<=(A-1)*B else A-1+t-(A-1)*B
def pref(n,k):
    if n<=0:return 0
    j=min(n,k)
    return j*(j+1)//2+(n-j)*k
def sequential(p,t,k,g,q):
    lo,hi=t+1,p-1
    if lo>hi:return 0
    if q>=k*g:return (hi-lo+1)*q
    w=max(lo-1,min(hi,q//g))
    return (w-lo+1)*q+g*(pref(hi,k)-pref(w,k))
def previous(p,t,k,g,q):
    jmax=min(k,p//(t+1))
    j=max(1,min(jmax,p//(2*(t+1))))
    return max((p-t-1)*q,*(j0*(p-j0*(t+1))*g for j0 in (j,min(jmax,j+1))))
def compare(a,b,c):
    L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r;h=r-c
    old=seq=new=oldboth=newboth=extra=0
    for k in range(1,a):
        dk=k*(L-k)-r+1
        if dk<1:continue
        A,B=a-k,b-k;m=k*(a+b-k);Q0=Q(a,b,k)
        for p in range(2,min(c,E)+1):
            V=p*(m+c-p)-2*r*k
            for t in range(min(p-1,A*B-1)+1):
                z=max(1,t);g=max(1,A+B-1-t);q=max(0,Q0-t)
                loss=r*D(A,B,t)+(r-p)*z
                if V<=loss+previous(p,t,k,g,q):continue
                old+=1
                f=p*dk+(r-p)*min(dk,p-z)>h*p
                oldboth+=f
                S=sequential(p,t,k,g,q)
                if V<=loss+S:continue
                seq+=1
                M=m-max(q,min(k,p)*g)
                znew=max(z,p-M)
                if V<=r*D(A,B,t)+(r-p)*znew+S:continue
                new+=1
                if p>=k:
                    M0=m-k*g
                    assert h*p<r*M0-2*r*k+g*(k*(k+1)//2+pref(t,k))-r*D(A,B,t)
                f2=p*dk+(r-p)*min(dk,p-z,M)>h*p
                newboth+=f2
                extra+=int(f and not f2)
    return old,seq,new,oldboth,newboth,extra
if __name__=='__main__':
    n=0
    for a in range(2,24):
        for b in range(a,32):
            for k in range(1,a):
                A,B=a-k,b-k;m=k*(a+b-k)
                assert Q(a,b,k)==m-max(k*k+u*(b-u)+w*(a-w)-u*w for u in range(min(k,B)+1) for w in range(min(k,A,k-u)+1))
                n+=1
    print('zero-fiber closed formula vs direct block strata:',n,flush=True)
    n=0
    for p in range(2,65):
        for t in range(p):
            for k in (1,2,5,10,20,50):
                for g,q in ((1,0),(1,1),(3,10),(5,100),(50,10),(100,250)):
                    S=sequential(p,t,k,g,q)
                    assert S==sum(max(q,min(k,s)*g) for s in range(t+1,p))
                    assert S>=previous(p,t,k,g,q)
                    n+=1
    print('closed sum vs literal and previous dominance:',n,flush=True)
    n=0
    for a in (100,101,150,256,1000,10000,10001,12345,1000000):
        for b in (a*a,a*a+1,10*a*a,10000*a*a):
            L=a+b-2
            for k in sorted({(a-1)//2,a//2,a//2+1,2*a//3,3*a//4,a-3,a-2,a-1}):
                K=k*(L-k);m=K+2*k;den=a*b-K;num=K*L
                if num<b*den:continue
                assert a*(m+b)*(L+b)<=(2*a+12)*k*b*b
                assert a*a*(m*den+num)<=(2*a+12)*k*K*den
                n+=2
                for p in sorted({a-6,a-5,a,a+1,(3*a)//2-24}):
                    if p>(3*a)//2-24:continue
                    assert (a-3)*(2*p-k-1)>2*((2*a+12)*p-2*a*a)
                    for t in sorted({0,1,min(p-1,k),p//2,p-1}):
                        g=max(1,a+b-2*k-1-t)
                        S=sequential(p,t,k,g,0)
                        assert a*a*((a*b-3*p)*max(1,t)+S)>k*((2*a+12)*p-2*a*a)*a*b
                        n+=1
    print('high-aspect exact endpoint and lower-bound checks:',n,flush=True)
    n=0
    for a in (100,101,128,256,1000,10000):
        for b in (a*a, (21*a*a+9)//10, 3*a*a, 10*a*a):
            L=a+b-2
            for c in (b+1,b+a//2,L):
                r=(a*b*c+L+c-1)//(L+c);h=r-c
                for k in (1,a//2,a-1):
                    for t in (0,1,a//2,a):
                        g=max(1,a+b-2*k-1-t);M=k*(a+b-k)-k*g
                        rhs=r*M-2*r*k+g*(k*(k+1)//2+pref(t,k))
                        assert 10*rhs<21*a*a*h
                        n+=1
    print('upper-bound all-span corollary regressions:',n,flush=True)
    print('a,b,c : old joint | sequential | with nonbasis | old+fixed | new+fixed | extra fixed-only elimination',flush=True)
    for abc in ((5,6,7),(8,8,9),(10,10,11),(20,30,31),(10,50,75),(20,20,300),(50,100,150),(100,100,101),(20,200,300),(60,100,4000),(30,300,5000),(4,1000,1500),(5,1000,1500)):
        print(abc,compare(*abc),flush=True)
