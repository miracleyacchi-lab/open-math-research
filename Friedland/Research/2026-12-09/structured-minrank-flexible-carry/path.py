from verify import *

def plan(a,m):
    r=R(a,m);L=2*m-2;v=m*m-r;sig=r*L-a*v
    states={(0,0,1,0):(0,[])}
    for b in range(3,a+1,2):
        d=3 if b==3 else 2;new={};base=b*v//L
        Ns=[r] if b==a else range(max(0,base-1),min(r,base+1)+1)
        for (N0,prev,Gprev,Bprev),(cost,path) in states.items():
            for N in Ns:
                k=N-N0;u=m-k
                if k<Bprev:continue
                if d==3 and not(m<=k and 2*k<=3*m-2):continue
                if d==2 and not 2<=k<m:continue
                defect=d*v-k*L+prev;S=max(0,defect+(defect%2))
                if b==a and S:continue
                if N*L-b*v+S>sig:continue
                for B,G in options(m,S):
                    r0=r-B
                    if r0<k or (S and B>r-N):continue
                    why=[]
                    if d==2 and r0-k<(u+Gprev)**2-Gprev:why.append('paircorank')
                    if S:
                        ell=2*G+d-3
                        if ell+1>m:continue
                        glob=r0>=ell*(2*m-ell)
                        loc=d==2 and ell<=min(u,k) and r0-k>=prev+ell*(k+2*u)-(3*ell*ell+3)//4
                        if not(glob or loc):why.append('minrank')
                        if d==3 and r0<3*m+2:why.append('tripleconcise')
                    key=(N,S,G,B)
                    co=cost+(10 if d==3 else 1)*bool(why)
                    if key not in new or co<new[key][0]:new[key]=(co,path+[(d,k,prev,S,B,G,why)])
        if not new:return None
        states=new
    return min(states.values(),key=lambda x:x[0])
if __name__=='__main__':
 for a,m in [(33,44),(33,83),(35,56),(37,92),(39,72),(41,47),(31,36),(31,42),(31,44),(31,72)]:
    q=plan(a,m);print(a,m,q[0] if q else None,[(i,x) for i,x in enumerate(q[1]) if x[-1]] if q else [])
