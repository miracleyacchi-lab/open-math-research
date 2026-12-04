# Independent exact classification of the actual local binary resultant controls.
import sympy as s
Z=s.symbols('Z')
zero=[]; total=0; okn=[]
for n in range(1,29):
    seen=set(); ok=[True]
    def make(p):
        if p in seen:
            ok[0]=False
            return (1,0,[])
        seen.add(p); fs=s.factorint(p+1); cs=[]
        for r,k in fs.items():
            if r not in (2,5):
                if k!=1: ok[0]=False
                cs.append(make(int(r)))
        return int(fs.get(2,0)),int(fs.get(5,0)),cs
    roots=[]
    for p,k in s.factorint(2**n+1).items():
        if p==5: continue
        if k!=1: ok[0]=False
        roots.append((int(p),make(int(p))))
    if not ok[0]: continue
    okn.append(n)
    for p,tree in roots:
        for q in range(1,9):
            def expr(v):
                h,w,cs=v; j=(2*q*h+n)//(2*n)
                a=2**h*5**w*Z**(-j); J=j
                for c in cs:
                    z,jc=expr(c); a*=z; J+=jc
                return s.expand(a-1),J
            f,J=expr(tree)
            D=s.resultant(Z**q+2**n,s.expand(Z**J*f),Z)
            total+=1
            if not D: zero.append((n,p,q))
assert total==64
assert zero==[(1,3,q) for q in range(1,9)]+[(6,13,4)]
print('local n',okn,'total',total,'actual zero determinant cases',zero)
