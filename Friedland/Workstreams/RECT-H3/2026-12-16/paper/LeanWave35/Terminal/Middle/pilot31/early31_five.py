"""Generate (but never trust) GF(5) character tangent inverses.

Usage: python3 early31_five.py layout.in seeds.log [first [end]]
The arrays use little-endian 12-bit, 3-bit and 16-bit slots.  The layout
may include any number of literal coordinate anchors.  The input log
establishes no Lean proposition.  Instead all character rows, including
the full fixed crosses, are rederived in Lean from the labels themselves.
"""
from pathlib import Path
import sys
import numpy as np
def pack(digits,bits):
    out=0
    for v in reversed(list(digits)):
        assert 0<=v<1<<bits
        out=(out<<bits)+int(v)
    return out
def serialize(w):
    out=[]
    while w:
        low=(w&4095); high=(w>>12)&4095
        assert low < 5 and high < 5
        out.append(chr(97+5*high+low))
        w >>= 24
    return ''.join(reversed(out)) or 'a'
def inverse(M):
    """Right inverse of M mod 5, by exact row reduction."""
    rows,cols=M.shape
    T=np.hstack((M,np.eye(rows,dtype=np.int16)))
    inds=[]
    for j in range(cols):
        i=len(inds)
        pivs=np.flatnonzero(T[i:,j])
        if not len(pivs): continue
        piv=i+int(pivs[0])
        T[[piv,i]]=T[[i,piv]]
        T[i]=(T[i]*pow(int(T[i,j]),-1,5))%5
        mask=np.flatnonzero(T[:,j])
        mask=mask[mask!=i]
        T[mask,j:]=(T[mask,j:]-T[mask,j,None]*T[i,j:])%5
        inds.append(j)
        if len(inds)==rows:break
    assert len(inds)==rows
    U=np.zeros((cols,rows),dtype=np.int16)
    U[inds]=T[:,cols:]
    for i in range(rows):
        v=np.flatnonzero(M[i])
        yy=(M[i,v]@U[v])%5
        assert yy[i]==1 and np.count_nonzero(yy)==1
    return U
def make(a,b,c,n,s,f,B,C,anchors,h,seed,nonzero):
    slots={}
    rows=[]
    for k in range(c):
        for j in range(b):
            i=(h-B[j]-C[k])%n
            if i<a:
                slots[j+b*k]=len(rows)
                rows.append((i,j,k))
    d=a+b+c
    mask=(1<<64)-1
    def draw():
        nonlocal seed
        seed^=(seed<<13)&mask;seed^=seed>>7;seed^=(seed<<17)&mask
        return 1+seed%4 if nonzero else seed%5
    mat=np.zeros((len(rows),d*(s+f)),dtype=np.int16)
    pts=[[[draw() for _ in range(m)] for m in (a,b,c)] for t in range(s)]
    xyz=[pack([v for P in pts for v in P[q]],3) for q in range(3)]
    for anchor in anchors:
        pts.append([[int(j==e) for j in range(m)] for m,e in zip((a,b,c),anchor)])
    assert len(pts)==s+f
    for row,(i,j,k) in enumerate(rows):
        for t,(x,y,z) in enumerate(pts):
            mat[row,t*d+i]=y[j]*z[k]%5
            mat[row,t*d+a+j]=x[i]*z[k]%5
            mat[row,t*d+a+b+k]=x[i]*y[j]%5
    U=inverse(mat)
    trees=[[pack(U[t*d+start+q],12) for t in range(s+f) for q in range(m)]
               for start,m in ((0,a),(a,b),(a+b,c))]
    fields=[len(rows),pack([slots.get(v,0) for v in range(b*c)],16),pack(slots.keys(),16),
            pack([7]*len(rows),12),pack([511]*len(rows),12)]
    return xyz,trees,fields
def render(layout,seeds_path,first=0,end=None):
    rows=[list(map(int,l.split())) for l in Path(layout).read_text().splitlines() if l]
    (a,b,c,n,s,f),A,B,C,*anchors=rows
    assert A==list(range(a)) and a<=n and s+f<=48 and len(anchors)==f
    R=s*n+f
    assert R==(a*b*c+a+b+c-3)//(a+b+c-2)
    assert max(n,b*c,a, b, c)<65536
    seeds=Path(seeds_path).read_text().splitlines()
    assert len(seeds)==n+1 and seeds[-1]==f'Full {n}/{n} GF(5)'
    tag=f'{a}-{b}-{c}'; q=f'{a}_{b}_{c}'; L=f'L{q}'
    layout=[pack(B,16),pack(C,16)]+[pack([u[i] for u in anchors],16) for i in range(3)]
    desc='⟨'+', '.join(map(hex,layout))+'⟩'
    ns='RectangularH3.OrbitFixed28.Five'
    mn=f'EarlyFive{q}W31'
    mods=[]
    for h,line in enumerate(seeds[:-1]):
        mod=f'{mn}B{h}';mods.append(mod)
        if h<first or h>=(n if end is None else int(end)):continue
        ih,rank,seed,trials=line.split();assert int(ih)==h
        xyz,trees,fields=make(a,b,c,n,s,f,B,C,anchors,h,int(seed),True)
        reg=f'D{q}h{h}'
        definitions=[]
        def split(words,arm,loc=1):
            if len(words)<=36:
                name=f'{reg}{arm}{loc}'
                definitions.append(f'private def {name} : FastBinary.Tree := quinary_tree% "'+':'.join(serialize(w) for w in words)+'"')
                return name
            return f'.fork ({split(words[::2],arm,2*loc)}) ({split(words[1::2],arm,2*loc+1)})'
        expr=[split(words,arm) for words,arm in zip(trees,'uvw')]
        pre='Early31Reduced' if h==0 else mn+'B0'
        extra=f'def {L} : Layout := {desc}\n' if h==0 else ''
        code=f'''import {pre}
import OrbitQuinaryTree28
import KernelBool
namespace {ns}
set_option exponentiation.threshold 65536
set_option maxRecDepth 32768
set_option maxHeartbeats 96000000
'''+extra+'\n'.join(definitions)+f'''
def {reg} : Data :=
  ⟨{', '.join(map(hex,xyz))},
    {', '.join(expr)},
    {fields[0]}, {', '.join(map(hex,fields[1:]))}⟩
private theorem v : valid {reg} {a} {b} {c} {s+f} = true := by kernel_bool_refl
private def eachK (k : Nat) := Binary.checkRange (fun j => redRow {L} {reg} {a} {b} {c} {s} {f} {n} {h} j k) {b}
'''
        step=8
        for start in range(0,c,step):
            cnt=min(c-start,step)
            code+=f'private theorem q{start} : Binary.checkRange (fun j => eachK ({start}+j)) {cnt} = true := by kernel_bool_refl\n'
        code+=f'''theorem {reg}_ok : redAccepted {L} {reg} {a} {b} {c} {s} {f} {n} {h} = true := by
  rw [redAccepted,Bool.and_eq_true]
  refine ⟨v,?_⟩
  have left0 : Binary.checkRange eachK 0 = true := rfl
'''
        for start in range(0,c,step):
            cnt=min(c-start,step)
            code+=f'  have left{start+cnt} := extendRows eachK {start} {cnt} left{start} q{start}\n'
        code+=f'  exact left{c}\n#print axioms {reg}_ok\nend {ns}\n'
        Path(mod+'.lean').write_text(code)
        print(mod,fields[0],len(code),flush=True)
    Path('five-'+tag+'.order').write_text('\n'.join(mods)+'\n')
    code=''.join(f'import {m}\n' for m in mods)+f'''import Early31ReducedSound
import MatchingCovers
import Mathlib.Tactic.FinCases
namespace {ns}
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem anchored_grid_{q} : GridSpan {a} {b} {c} {R} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply Anchor.grid (s:={s}) (p:=5) (weightA {a} {n}) (picked {L}.B {b} {n}) (picked {L}.C {c} {n})
    (picked {L}.ax {f} {a}) (picked {L}.ay {f} {b}) (picked {L}.az {f} {c})
  intro h
  fin_cases h
'''
    for h in range(n):
        code+=f'  · exact redGood (l:={L}) (a:={a}) (b:={b}) (c:={c}) (s:={s}) (f:={f}) (n:={n}) (h:={h}) (by decide) (by decide) D{q}h{h}_ok\n'
    dims=[a,b,c]
    proof=f'anchored_grid_{q}'
    while dims!=sorted(dims):
        if dims[0]>dims[1]:
            proof=f'(Boundary.Matching.swap_first {proof})'
            dims[0],dims[1]=dims[1],dims[0]
        else:
            proof=f'(Boundary.Matching.swap_last {proof})'
            dims[1],dims[2]=dims[2],dims[1]
    name='verified_early_'+'_'.join(map(str,dims))
    code+=f'theorem {name} : GridSpan {dims[0]} {dims[1]} {dims[2]} {R} := {proof}\n'
    code+=f'#print axioms anchored_grid_{q}\n#print axioms {name}\nend {ns}\n' 
    Path(mn+'Grid.lean').write_text(code)
if __name__=='__main__':
    render(*sys.argv[1:3],*map(int,sys.argv[3:]))
