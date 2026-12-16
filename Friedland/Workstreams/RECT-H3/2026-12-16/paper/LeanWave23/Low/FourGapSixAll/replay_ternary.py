"""Recompute the ternary Lean data using pure Python integer bitplanes."""
from pathlib import Path
import json,re

def chunks(a,b,c,pts):
    n=a*b*c
    r=len(pts)
    m=a+b+c
    width=r*m+n
    mask=(1<<width)-1
    rows=[]
    for i in range(a):
      for j in range(b):
        for k in range(c):
          ell=(i*b+j)*c+k
          one=1<<(r*m+ell)
          two=0
          for t,(x,y,z) in enumerate(pts):
            for u,q in ((i,y[j]*z[k]),(a+j,x[i]*z[k]),(a+b+k,x[i]*y[j])):
              q%=3
              if q==1: one|=1<<(t*m+u)
              if q==2: two|=1<<(t*m+u)
          rows.append((one,two))
    rank=0
    used=[]
    for j in range(r*m):
      bit=1<<j
      p=next((s for s in range(rank,n) if (rows[s][0]|rows[s][1])&bit),None)
      if p is None: continue
      rows[p],rows[rank]=rows[rank],rows[p]
      u,v=rows[rank]
      if v&bit:u,v=v,u
      rows[rank]=(u,v)
      for s,(x,y) in enumerate(rows):
        if s==rank or not ((x|y)&bit): continue
        h,k=(v,u) if x&bit else (u,v)
        w,z=x|y,h|k
        rows[s]=((x&~z)|(h&~w)|(y&k),(y&~z)|(k&~w)|(x&h))
      rank+=1;used.append(j)
      if rank==n:break
    assert rank==n
    ans=[[(0,0) for _ in range(s*r)] for s in (a,b,c)]
    for j,(u,v) in zip(used,rows):
      t,k=divmod(j,m)
      s,i,w=(0,k,a) if k<a else (1,k-a,b) if k<a+b else (2,k-a-b,c)
      ans[s][t*w+i]=(u>>(r*m),v>>(r*m))
    def planes(xs):
      return [sum((k==e)<<i for i,k in enumerate(xs)) for e in (1,2)]
    out=[]
    for h in range(3):out.extend(planes([x for p in pts for x in p[h]]))
    for arm in ans:out.extend(sum(x[h]<<(n*i) for i,x in enumerate(arm)) for h in range(2))
    return out

if __name__=='__main__':
  for inp in sorted(Path(__file__).resolve().parent.glob('tern-[0-9]*.json')):
    a,b,c=map(int,inp.stem.split('-')[1:])
    pts=json.loads(inp.read_text())
    computed=chunks(a,b,c,pts)
    f=inp.with_name(f'GF3Data{a}_{b}_{c}.lean')
    old=[int(v,16) for v in re.findall(r'0x[0-9a-f]+',f.read_text())]
    assert old==computed
    print('PASS',a,b,c,'all twelve packed integers')
