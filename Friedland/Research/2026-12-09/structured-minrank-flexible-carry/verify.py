from functools import lru_cache

def R(a,m):return (a*m*m+a+2*m-3)//(a+2*m-2)
def slack(a,m):return R(a,m)*(a+2*m-2)-a*m*m
@lru_cache(None)
def table(cap,N):
    d=[(0,1)]+[(10**9,0)]*N
    for n in range(1,N+1):
        d[n]=min((d[n-g*(g-1)//2][0]+g,max(g,d[n-g*(g-1)//2][1])) for g in range(2,cap+1) if g*(g-1)//2<=n)
    return d

def bounds(a,m,structured=True):
    r=R(a,m); L=2*m-2; v=m*m-r; eps=v%2; sig=r*L-a*v
    ends=list(range(3,a+1,2)); N=[b*v//L for b in ends[:-1]]+[r]
    k=[N[0]]+[N[i]-N[i-1] for i in range(1,len(N))]
    S=[b*v-N[i]*L+eps for i,b in enumerate(ends[:-1])]+[0]
    assert 3*v-k[0]*L==S[0]-eps and all(2*v-k[i]*L+S[i-1]==S[i] for i in range(1,len(S)-1)) and 2*v-k[-1]*L+S[-2]==eps-sig
    if not(m<=k[0] and 2*k[0]<=3*m-2):return False
    prev={1}
    for i,D in enumerate(S):
        if i and not 2<=k[i]<m:return False
        new=set(); u=m-k[i]; incoming=S[i-1] if i else 0
        for cap in (range(2,min(12,m)+1) if D else [1]):
            B,G=table(cap,1<<(m-1).bit_length())[D//2] if D else (0,1)
            if D and (B>k[i+1] or 2*G+(i==0)>m):continue
            r0=r-B
            if r0<k[i]:continue
            if i and not any(r0-k[i]>=(u+g)**2-g for g in prev):continue
            if D:
                ell=2*G+(i==0)-1
                glob=r0>=ell*(2*m-ell)
                loc=structured and i and ell<=min(u,k[i]) and r0-k[i]>=incoming+ell*(k[i]+2*u)-(3*ell*ell+3)//4
                if not (glob or loc):continue
                if i==0 and r0<3*m+2:continue
            new.add(G)
        if not new:return False
        prev=new
    return True

def tail(a):return 416 if a==15 else (3*a*a+1)//2

def scan(structured):
    out={}
    for a in range(15,50,2):
        ok=set(); failed=[]; seeds=[]; count=0
        for m in range(a,tail(a)):
            if bounds(a,m,structured):ok.add(m);count+=1
            elif m-2 in ok and slack(a,m)>=slack(a,m-2):ok.add(m)
            else:failed.append(m)
            if m not in ok and (m<a+2 or slack(a,m)<slack(a,m-2)):seeds.append(m)
        out[a]=(count,failed,seeds)
        print(a,tail(a),count,len(failed),len(seeds),seeds[:25],flush=True)
    return out
if __name__=='__main__':
    print('OLD global minrank + optimized budgets');old=scan(False)
    print('NEW structured minrank');new=scan(True)
    print('Totals',sum(len(x[1]) for x in old.values()),sum(len(x[1]) for x in new.values()),sum(len(x[2]) for x in old.values()),sum(len(x[2]) for x in new.values()))

@lru_cache(None)
def options(m,D):
    if not D:return ((0,1),)
    return tuple(sorted(set(table(cap,1<<max(m-1,D//2).bit_length())[D//2] for cap in range(2,min(12,m)+1))))

def flexible(a,m,structured=True):
    r=R(a,m);L=2*m-2;v=m*m-r;sig=r*L-a*v
    # states store used labels, outgoing even carry, maximum group size, outgoing labels
    states={(0,0,1,0)}
    for b in range(3,a+1,2):
        d=3 if b==3 else 2
        new=set()
        base=b*v//L
        Ns=[r] if b==a else range(max(0,base-1),min(r,base+1)+1)
        for N0,prev,Gprev,Bprev in states:
            for N in Ns:
                k=N-N0; u=m-k
                if k<Bprev:continue
                if d==3:
                    if not(m<=k and 2*k<=3*m-2):continue
                elif not 2<=k<m:continue
                defect=d*v-k*L+prev
                S=max(0,defect+(defect%2))
                if b==a and S:continue
                waste=N*L-b*v+S
                assert waste>=0
                if waste>sig:continue
                for B,G in options(m,S):
                    r0=r-B
                    if r0<k or (S and B>r-N):continue
                    if d==2 and r0-k<(u+Gprev)**2-Gprev:continue
                    if S:
                        ell=2*G+d-3
                        if ell+1>m:continue
                        glob=r0>=ell*(2*m-ell)
                        loc=structured and d==2 and ell<=min(u,k) and r0-k>=prev+ell*(k+2*u)-(3*ell*ell+3)//4
                        if not(glob or loc):continue
                        if d==3 and r0<3*m+2:continue
                    new.add((N,S,G,B))
        if not new:return False
        states=new
    return True

def scan_flexible(method):
    out={}
    for a in range(15,50,2):
        ok=set();failed=[];seeds=[];count=0
        for m in range(a,tail(a)):
            # cube theorem: Lickteig (1985), Corollary 4.5
            if m==a or method(a,m):ok.add(m);count+=1
            elif m-2 in ok and slack(a,m)>=slack(a,m-2):ok.add(m)
            else:failed.append(m)
            if m not in ok and (m<a+2 or slack(a,m)<slack(a,m-2)):seeds.append(m)
        out[a]=(count,failed,seeds)
        print(a,tail(a),count,len(failed),len(seeds),seeds,flush=True)
    print('TOTAL unresolved widths',sum(len(x[1]) for x in out.values()),'remaining roots',sum(len(x[2]) for x in out.values()),flush=True)
    return out
