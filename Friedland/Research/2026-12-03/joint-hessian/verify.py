"""Arithmetic and exact rank witnesses. Geometric claims proved separately."""
from itertools import product
from pathlib import Path
import numpy as np
from rank_helpers import reduced,literal,rank,expected
ROOT=Path(__file__).parent

def orth_bound(h,ds):
    ks=[min(x,h//2) for x in ds]
    if sum(ks)<h:return -1
    return sum(x*k+k*(h-k)-k*(k+1)//2 for x,k in zip(ds,ks))-h*(h-1)//2

def bounds(a,b,c,r):
    ds=(a-1,b-1,c-1); D=sum(ds); m=r-1
    rho=[]
    for i in range(3):
        x,y=[ds[j] for j in range(3) if j!=i]
        v=next((k for k in range(1,min(x,y)+1) if k*(x+y-k)>m),None)
        if v is None:return None
        rho.append(v)
    joint=[]
    for i in range(3):
        x=ds[i];y,z=[ds[j] for j in range(3) if j!=i]
        lo=2 if r>=x+min(y,z) else 1
        if lo==1:joint.append(max(rho[j] for j in range(3) if j!=i));continue
        v=next((k for k in range(2,min(x,y+z)+1) if k*(D-k)>2*m),None)
        if v is None:return None
        joint.append(max(v,max(rho[j] for j in range(3) if j!=i)))
    triple=(any(rho[i]>=3 and joint[i]>=2 for i in range(3)) or (min(rho)>=2 and r>=D))
    h=0
    if triple:
        h=next((h for h in range(1,D+1) if orth_bound(h,ds)>3*m),None)
        if h is None:return None
    old=max(4,1+2*max(rho))
    new=max(old,1+2*max(joint),1+h)
    if min(rho)==max(rho) and rho[0]%2==1:new=max(new,2*rho[0]+2)
    return old,new,rho,joint,h,triple

def scan():
    ct=im=tri=uncond=oldc=newc=0; candidates=[]
    for a in range(4,21):
      for b in range(a,41):
        for c in range(b,(a-1)*(b-1)):
          r=expected(a,b,c);N=a*b*c;d=a+b+c-2;assert r>=c and r>=a+b-2
          ct+=1;v=bounds(a,b,c,r)
          if v is None:uncond+=1;continue
          old,new,rho,joint,h,t=v;tri+=t;im+=new>old
          slack=N-(r-1)*d
          oldc+=slack<=old;newc+=slack<=new
          if old<slack<=new:candidates.append((N,a,b,c,r,slack,old,new,h))
    candidates.sort(); print('SCAN',dict(formats=ct,improved=im,triple_eligible=tri,unconditional_via_no_possible_rank=uncond,old_conditional=oldc,new_conditional=newc,new_conditional_only=len(candidates)),flush=True)
    for item in candidates[:25]:print('CANDIDATE',item,flush=True)
    for a,b,c in [(4,4,4),(6,6,6),(7,7,7),(10,10,10),(20,20,20),(30,30,30),(10,20,30),(20,20,200)]:print('EXAMPLE', (a,b,c),expected(a,b,c),bounds(a,b,c,expected(a,b,c)),flush=True)
    return candidates

def witnesses(candidates):
    chosen=candidates[:8]; saved={}
    for N,a,b,c,r,k,old,new,h in chosen:
      for p in (1009,1013):
        rng=np.random.default_rng(123012+a*100000+b*100+c+p)
        X,Y,Z=[rng.integers(0,p,(r-1,v),dtype=np.int64) for v in (a,b,c)]
        f,sh=reduced(X,Y,Z,p); assert f==(r-1)*(a+b+c-2),(a,b,c,p,f)
        tag=f'{a}_{b}_{c}_{p}';saved.update({tag+'_X':X,tag+'_Y':Y,tag+'_Z':Z})
        print('WITNESS', (a,b,c),p,'r',r,'corank',N-f,'old',old,'new',new,'triple_h',h,flush=True)
        if (N,a,b,c,r,k,old,new,h) in chosen[:2]:
          w=[rng.integers(0,p,(1,v),dtype=np.int64) for v in (a,b,c)]
          L=[np.vstack([V,W]) for V,W in zip((X,Y,Z),w)]
          f2=rank(literal(*L),p);assert f2==N
          print('DIRECT_TARGET', (a,b,c),p,f2,flush=True)
    np.savez_compressed(ROOT/'witnesses.npz',**saved)
    print('WITNESS_SUMMARY',len(saved)//3,flush=True)

def replay():
    data=np.load(ROOT/'witnesses.npz');n=0
    for name in data.files:
      if not name.endswith('_X'):continue
      tag=name[:-2];a,b,c,p=map(int,tag.split('_'));X,Y,Z=[data[tag+'_'+v] for v in 'XYZ'];r=X.shape[0]+1
      f,sh=reduced(X,Y,Z,p);assert f==(r-1)*(a+b+c-2)
      assert a*b*c-f<=bounds(a,b,c,r)[1];n+=1
    print('REPLAY',n,flush=True)

def check_bound():
    ct=0
    for ds in product(range(1,7),repeat=3):
      for h in range(1,sum(ds)+1):
        vals=[sum(x*k+k*(h-k)-k*(k+1)//2 for x,k in zip(ds,ks))-h*(h-1)//2 for ks in product(*(range(min(x,h//2)+1) for x in ds)) if sum(ks)>=h]
        assert orth_bound(h,ds)==max(vals,default=-1);ct+=1
    print('ORTHOGONAL_DIMENSION_MAX_CHECKS',ct,flush=True)

if __name__=='__main__':
    import sys
    if 'replay' in sys.argv:replay()
    elif 'scan' in sys.argv:scan();check_bound()
    else:witnesses(scan());check_bound()
