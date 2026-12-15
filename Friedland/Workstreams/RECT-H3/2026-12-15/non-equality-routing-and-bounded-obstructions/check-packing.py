"""Exact packing replay: even positive residual non-equality theorem; no tangent sampling."""
from collections import Counter

def T(d):
    return d*(d-1)//2

def cd(x,y):
    return (x+y-1)//y

def formats(bound):
    for b in range(12,bound+1):
        for a in range(12,b+1):
            L = a+b-2
            for t in range(4,a//3+1):
                for delta in range(2,min(t*(t-1),L-2*t),2):
                    E = t*(L-t+1)+delta
                    R = a*b-E
                    lo = max(b+1, (R-1)*L//(E+1)+1, R//t+1)
                    hi = min((a-1)*(b-1)-1, R*L//E)
                    for c in range(lo,hi+1):
                        assert cd(a*b*c,L+c)==R
                        yield a,b,c,t,delta

def audit(a,b,c,t,delta,full):
    L = a+b-2
    R = cd(a*b*c,L+c)
    E = a*b-R
    H = T(t)-delta//2
    w = t*c-R
    z = 2 if t%2==0 and L%2 else 1
    N = cd(w,t-z)
    s = t-w+(N-1)*(t-z)
    v = c-N
    D = lambda d: E-d*(L-d+1)
    assert z<=s<t and v>=2*N+2 and D(z)%2==0
    assert N==1 or min(cd(D(z),2)-T(s),cd(D(s),2)-T(z))>=2
    assert N!=1 or H<=t-s+1<=T(t)-T(s)
    if H==2 and t==4:
        assert v//2>=2*N
    if H==5 and t>=5:
        assert v>=3*N
    waste = v*H+(N-1)*(T(z)-cd(D(z),2))+T(s)-cd(D(s),2)
    assert waste>=0
    if not full:
        return
    sizes = [z]*(N-1)+[s]+[t]*v
    cap = [cd(D(d),2) for d in sizes]+[waste]
    used = set()
    def send(g,i,k):
        assert g!=k and 1<=i<sizes[g] and (g,i) not in used
        cap[k]-=i
        assert cap[k]>=0
        used.add((g,i))
    if N==1:
        for i in range(1,s):
            send(0,i,1)
        for g in range(N,c):
            k = N+(g-N+1)%v
            for i in range(t-1,0,-1):
                if cap[k]>=i:
                    send(g,i,k)
        cap[0]+=cap[c]
        cap[c]=0
        for g in range(N,c):
            for i in range(1,t):
                if (g,i) not in used:
                    send(g,i,0)
        mode = 'one'
    else:
        for g in range(N):
            for i in range(1,sizes[g]):
                send(g,i,(g+1)%N)
        if H==2:
            mode = 'mixed'
            for g in range(N,c-1,2):
                k,m = N+(g-N+2)%v,N+(g-N+3)%v
                if t==4:
                    send(g,2,k); send(g+1,2,k)
                    send(g+1,1,m); send(g+1,3,m)
                else:
                    for i in range(3,t):
                        send(g,i,m if i==3 else k)
                    for i in range(2,t):
                        send(g+1,i,k if i==4 else m)
            if v%2:
                for i in range(1,t):
                    if i!=2:
                        send(c-1,i,N+1)
        else:
            if H==T(t)-1:
                mode = 'no_unit'
                P = set(range(2,t))
            else:
                mode = 'prefix'
                p = next(j for j in range(1,t) if T(j+1)>=H)
                g = T(p+1)-H
                P = set(range(1,p+1))
                if g==1:
                    P.remove(2); P.remove(p); P.add(p+1)
                elif g:
                    P.remove(g)
                assert sum(P)==H
            for g in range(N,c):
                for i in range(1,t):
                    if i not in P:
                        send(g,i,N+(g-N+1)%v)
        bins = [*range(N),c]
        offset = 2 if mode=='no_unit' else 0
        if offset and cap[c]==1:
            cap[c]=0; cap[0]+=1
        for i in range(t-1,3 if offset else 0,-1):
            j = 0
            for g in range(N,c):
                if (g,i) not in used:
                    while cap[bins[j]]<i+offset:
                        j+=1
                    send(g,i,bins[j])
        if offset:
            three = [cap[k]%2 for k in bins]
            need = v-sum(three)
            for j,k in enumerate(bins):
                extra = min(need,2*((cap[k]-3*three[j])//6))
                assert extra>=0
                three[j]+=extra
                need-=extra
            assert need==0
            g3 = g2 = N
            for k,num in zip(bins,three):
                for _ in range(num):
                    send(g3,3,k); g3+=1
                for _ in range(cap[k]//2):
                    send(g2,2,k); g2+=1
    assert not any(cap) and len(used)==R-c
    for sz in set(sizes):
        A,C = a-sz,b-sz
        assert A>=2*t and R-sz>=A+C-1
        for r in range(2,2*t):
            assert D(sz)*(max(0,2*t-r)**2//4)<=t*(t-1)*(A-r)*(C-r)
    return mode

if __name__=="__main__":
    assert __debug__
    counts=Counter()
    for a,b,c,t,delta in formats(90):
        mode=audit(a,b,c,t,delta,b<=42)
        counts['arithmetic']+=1
        if b<=42:
            counts['assignment']+=1
            counts[mode]+=1
    print('Even positive non-equality, a>=3t, R<tc: arithmetic b<=90, explicit allocation and scalar gates b<=42.')
    print(dict(sorted(counts.items())))
