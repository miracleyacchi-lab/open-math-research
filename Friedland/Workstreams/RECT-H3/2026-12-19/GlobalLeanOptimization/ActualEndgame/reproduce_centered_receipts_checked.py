#!/usr/bin/env python3
"""Untrusted data generator; Lean separately checks literal raw-label weights."""
import hashlib, pathlib, runpy, sys

ROOT=pathlib.Path(sys.argv[1]).resolve()
OUT=pathlib.Path(sys.argv[2]).resolve()
OUT.mkdir(parents=True,exist_ok=True)
orig=ROOT/'Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows/centered.py'
assert hashlib.sha256(orig.read_bytes()).hexdigest() == '854d4d46dcd421e5ff2ecd5a37ed56b760e5ec8360c71b9ea55fbfffb822eac5'
F=runpy.run_path(str(orig))
a,b,c=25,77,159
L=a+b-2
r=(a*b*c+L+c-1)//(L+c)
assert r==1182
t=c-L
M,K,d,e,X=F['graph'](a,b,t)
T=[m*dd for m,dd in zip(M,d)]
sigma=sum(T)-sum(X)
U=[];u=0
for i in range(a):
    g=(i+2)%a
    u+=T[i]-X[g]-(g+1)*sigma//a+g*sigma//a
    U.append(u)
assert u==0
shift=(min(T[i]-U[i] for i in range(a))-min(U))//2
recs=[F['packet'](M[i],d[i],K[(i+2)%a],K[(i+3)%a],U[i]+shift) for i in range(a)]
def sec(i):
    q,bits=recs[i][2:]
    k=M[i]-q
    counts=[]
    for l,h in [(0,k),(k,M[i])]:
        prefix=0
        for j in range(l,h):
            v=bits>>j&1
            counts.append(prefix+(d[i]-j+l)*v)
            prefix+=v
    assert sum(counts)==U[i]+shift
    return counts
def inverse(p): return [p.index(i) for i in range(len(p))]
pa=[];qa=[];pi=[];qi=[]
for g in range(a):
    i,j=(g-2)%a,(g-3)%a
    w=[d[i]+1-x for x in sec(i)]
    z=[1+x for x in sec(j)]
    p=sorted(range(len(w)),key=w.__getitem__)
    q=sorted(range(len(z)),key=lambda k:-z[k])
    pa.append(p);pi.append(inverse(p));qa.append(q);qi.append(inverse(q))
def arr(xs):
    return '#['+', '.join(map(arr,xs))+']' if isinstance(xs,list) else str(xs)
with (OUT/'CenteredLiteralArrays.txt').open('w') as f:
    for n,j in [('literalTail',2),('literalMask',3)]:
        print(f'def {n} (i : Fin {a}) : Nat := ({arr([rec[j] for rec in recs])} : Array Nat)[i.val]!',file=f)
    for n,xs in [('pa',pa),('pi',pi),('qa',qa),('qi',qi)]:
        print(f'def {n} : Array (Array Nat) := {arr(xs)}',file=f)
for i in range(a):
    dst=OUT/f'CenteredRawNum{i:02}.lean'
    dst.write_text(f'''import CenteredRawArithmeticBase
namespace RectangularH3.Centered.ArithmeticAudit
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem ok{i:02} : rowPass ⟨{i},by decide⟩ = true := by decide +kernel
theorem demand{i:02} : demand ⟨{i},by decide⟩ := by decide +kernel
#print axioms ok{i:02}
#print axioms demand{i:02}
end RectangularH3.Centered.ArithmeticAudit
''')
with (OUT/'CenteredRawArithmeticFinal.lean').open('w') as f:
    for i in range(a): print(f'import CenteredRawNum{i:02}',file=f)
    print('namespace RectangularH3.Centered.ArithmeticAudit',file=f)
    for n,ty,prefix in [('fullRowPass','rowPass g = true','ok'),('allDemand','demand g','demand')]:
        print(f'theorem {n} (g:Fin {a}) : {ty} := by',file=f)
        for i in range(a-1):
            print(f'  by_cases h{i:02} : g.val = {i}',file=f)
            print(f'  · have hh : g = (⟨{i},by decide⟩ : Fin {a}) := Fin.ext h{i:02}',file=f)
            print(f'    rw [hh]\n    exact {prefix}{i:02}',file=f)
        print(f'  have hh : g = (⟨{a-1},by decide⟩ : Fin {a}) := Fin.ext (by change g.val = {a-1}; have := g.isLt; omega)',file=f)
        print(f'  rw [hh]\n  exact {prefix}{a-1:02}',file=f)
    print('#print axioms fullRowPass\n#print axioms allDemand\nend RectangularH3.Centered.ArithmeticAudit',file=f)
