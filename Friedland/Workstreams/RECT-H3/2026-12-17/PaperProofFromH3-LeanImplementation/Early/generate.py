import random,json,sys
from pathlib import Path

def make(a,b,c,pts):
    N=a*b*c
    r=len(pts)
    m=a+b+c
    cols=[0]*(r*m)
    for t,(x,y,z) in enumerate(pts):
      for i in range(a):
        for j in range(b):
          for k in range(c):
            bit=1<<((i*b+j)*c+k)
            if ((y>>j)&1) and ((z>>k)&1): cols[t*m+i] |= bit
            if ((x>>i)&1) and ((z>>k)&1): cols[t*m+a+j] |= bit
            if ((x>>i)&1) and ((y>>j)&1): cols[t*m+a+b+k] |= bit
    basis={}
    for l,v in enumerate(cols):
      provenance=1<<l
      while v:
        hi=v.bit_length()-1
        if hi not in basis:
          basis[hi]=v,provenance
          break
        x,y=basis[hi]
        v^=x; provenance^=y
    if len(basis)!=N:return len(basis),None
    inv=[0]*(r*m)
    for k in range(N):
      bv=1<<k; pv=0
      while bv:
        x,y=basis[bv.bit_length()-1]
        bv^=x;pv^=y
      # Independent exact multiplication against the original columns.
      val=0
      while pv:
        l=(pv&-pv).bit_length()-1
        pv^=1<<l
        val^=cols[l]
        inv[l] |= 1<<k
      assert val==1<<k
    X,Y,Z=[sum(p[k]<<(t*h) for t,p in enumerate(pts))
           for k,h in enumerate((a,b,c))]
    U,V,W=[[inv[t*m+h+i] for t in range(r) for i in range(w)]
           for h,w in ((0,a),(a,b),(a+b,c))]
    return N,(X,Y,Z,U,V,W)

def tree(xs):
    if all(x==xs[0] for x in xs): return f'.leaf {xs[0]:#x}'
    return f'.fork ({tree(xs[::2])}) ({tree(xs[1::2])})'

def declare(data,name):
    defs=[]
    def f(xs,n):
      if len(xs)<=16: return tree(xs)
      lhs=f(xs[::2],2*n); rhs=f(xs[1::2],2*n+1)
      tn=f'{name}_{n}'
      defs.append(f'def {tn} : Tree := .fork ({lhs}) ({rhs})')
      return tn
    xs=data+[0]*((1<<(len(data)-1).bit_length())-len(data))
    s=f(xs,1)
    return defs,s

if __name__=='__main__':
    fixed=Path('MARKS.json')
    cached=json.loads(fixed.read_text()) if fixed.exists() else {}
    for a,b,c in [(5,5,8),(7,7,12)]:
      N=a*b*c
      r=(N+a+b+c-3)//(a+b+c-2)
      name=f'OddData{a}_{b}_{c}'
      best=0
      if name in cached:
        pts=cached[name]['pts']
        n,data=make(a,b,c,pts)
        assert n==N
      else:
        for seed in range(1500):
          rng=random.Random(100*a+seed)
          pts=[tuple(rng.randrange(1,1<<h) for h in (a,b,c)) for _ in range(r)]
          n,data=make(a,b,c,pts)
          best=max(best,n)
          if data is not None:
            cached[name]={'seed':100*a+seed,'pts':pts}
            fixed.write_text(json.dumps(cached,indent=2)+'\n')
            break
        else: raise RuntimeError((a,b,c,best))
      X,Y,Z,U,V,W=data
      txt=['import PackedGF2Fast','','namespace RectangularH3.FastBinary','']
      roots=[]
      for kind,dat in zip('uvw',(U,V,W)):
        ds,tr=declare(dat,f'{name}_{kind}')
        txt+=ds
        roots.append(tr)
      txt+=['',f'def {name} : Data := ⟨{X:#x}, {Y:#x}, {Z:#x}, '+', '.join(roots)+'⟩','',
            'set_option maxRecDepth 16384 in','set_option exponentiation.threshold 4096 in',
            'set_option maxHeartbeats 64000000 in',
            f'theorem {name}_verified : check {name} {a} {b} {c} {r} = true := by rfl',
            '',f'#print axioms {name}_verified','end RectangularH3.FastBinary','']
      Path(name+'.lean').write_text('\n'.join(txt))
      print(f'PASS ({a},{b},{c}) rank {r}, check {N} outputs, seed {cached[name]["seed"]}')
