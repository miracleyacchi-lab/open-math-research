"""Exact normalized Schur-complement certificates for the retained (9,12) anchor.
No matrix is persisted unless --emit is explicitly given for transient Lean CI.
"""
import argparse, hashlib, json, re, sys
from pathlib import Path
P=1009
SOURCE='bab0846eb695b566f2735faa21fc333cad337241'
def nums(s): return list(map(int,re.findall(r'\d+',s)))
def read_source(path):
    raw=Path(path).read_bytes(); s=raw.decode()
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==SOURCE
    def arr(n):return nums(re.search(n+r'(?: : Array ℕ)?\s*:=\s*#\[([\d,\s]+)\]',s)[1])
    orders=[nums(x) for x in re.findall(r'#\[([\d,\s]+)\]',re.search(r'def localOrders[\s\S]*?(?=private def crossOrders)',s)[0])]
    return arr('marks'),arr('pure'),orders,arr('stackOrder')
def read_local(path):
    root=Path(path); marks,pure=map(nums,(root/'retained_factors.txt').read_text().split('---'))
    data=json.loads((root/'row_selections.json').read_text())
    return marks,pure,[x['row_order'] for x in data['locals']],data['stack']['selected_rows']
def pack(row,base):
    v=0
    for x in reversed(row): v=v*base+int(x)
    return v
def packed_product(L,U,T):
    """Validate every entry using exact integer products and carry-free digits."""
    k=len(U); n=len(U[0]); base=k*(P-1)**2+2
    assert all(0<=x<P for row in L+U+T for x in row)
    assert all(len(row)==k for row in L) and len(L)==len(T)
    codes=[pack(row,base) for row in U]; mx=0
    for row,target in zip(L,T):
        assert len(target)==n
        v=sum(x*y for x,y in zip(row,codes))
        for expected in target:
            v,d=divmod(v,base); mx=max(mx,d); assert d%P==expected
        assert v==0
    return codes,mx
def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def inverse(A):
    n=len(A); E=[r[:]+s for r,s in zip(A,eye(n))]
    for j in range(n):
        i=next(i for i in range(j,n) if E[i][j]);E[j],E[i]=E[i],E[j]
        u=pow(E[j][j],-1,P);E[j]=[x*u%P for x in E[j]]
        for i in range(n):
            if i!=j and E[i][j]:
                z=E[i][j];E[i]=[(x-z*y)%P for x,y in zip(E[i],E[j])]
    assert [r[:n] for r in E]==eye(n)
    return [r[n:] for r in E]
def mul(L,U):
    cols=list(zip(*U));return [[sum(a*b for a,b in zip(row,col))%P for col in cols] for row in L]
def certs(marks,pure,orders,choose):
    assert len(marks)==102 and len(pure)==756 and len(orders)==4 and len(set(choose))==144
    assert all(0<=x<P for x in marks+pure)
    F=[];core=list(range(8,12));head=lambda b:[2*b,2*b+1]
    for b in range(4):
        for t in range(9):
            f=pure[(9*b+t)*21:(9*b+t+1)*21];y=[0]*12;z=[0]*12
            for i,j in enumerate(head(b)+core):y[j]=f[9+i];z[j]=f[15+i]
            F.append((f[:9],y,z))
    for t in range(6):
        f=marks[t*17:(t+1)*17];F.append((f[:9],[0]*8+f[9:13],[0]*8+f[13:]))
    def coords(ys,zs):return [(i,j,k) for i in range(9) for j in ys for k in zs]
    def eqs(ts,ys,zs):return [(t,arm,d) for t in ts for arm,ds in enumerate((range(9),ys,zs)) for d in ds]
    def entry(e,v):
        t,arm,d=e;i,j,k=v;x,y,z=F[t]
        return ((y[j]*z[k] if i==d else 0) if arm==0 else (x[i]*z[k] if j==d else 0) if arm==1 else (x[i]*y[j] if k==d else 0))%P
    def mat(es,vs):return [[entry(e,v) for v in vs] for e in es]
    C=mat(eqs(range(36,42),core,core),coords(core,core));S=C[:];out=[]
    for b in range(4):
        hd=head(b);idx=hd+core
        vs=[(i,j,k) for i in range(9) for j,k in ([(j,k) for j in hd for k in idx]+[(j,k) for j in core for k in hd])]+coords(core,core)
        es=eqs(range(9*b,9*b+9),idx,idx)+[(t,arm,d) for t in range(36,42) for arm in (1,2) for d in hd]
        A=mat(es,vs);o=orders[b];assert len(o)==213 and len(set(o))==213
        B=[A[i][:180] for i in o[:180]];V=inverse(B)
        bcode,bmax=packed_product(V,B,eye(180))
        keep=sorted(i-102-33*b for i in choose if 102+33*b<=i<102+33*(b+1))
        K=mul([A[o[180+j]][:180] for j in keep],V)
        Q=[[0]*213 for _ in range(33)]
        for j,row in zip(keep,K):
            Q[j][o[180+j]]=1
            for i,x in zip(o[:180],row):Q[j][i]=-x%P
        H=mul(Q,A);assert all(not any(row[:180]) for row in H)
        acode,amax=packed_product(Q,A,H);R=[row[180:] for row in H]
        S.extend(R);out.append(dict(V=V,Q=Q,R=R,bcode=bcode,acode=acode,keep=keep,bmax=bmax,amax=amax))
    M=[S[i] for i in choose];W=inverse(M);scode,smax=packed_product(W,M,eye(144))
    assert len(M)==144
    return out,W,scode,smax

def lean_array(values):return '#['+',\n  '.join(str(x) for x in values)+']'
def emit_local0(out,path):
    """Only the diagnosed Local0 pilot; all data is derived, not committed."""
    a=out[0];ns='ResearchVerification.Friedland.SquareH2.OddHeadCore912PackedLocal0'
    lines=['import ResearchVerification.Friedland.SquareH2.OddHeadCore912FixedData',
           'import ResearchVerification.Friedland.SquareH2.PackedRectangular1009','',
           'namespace '+ns,'open Matrix HeadCoreFactorPort PackedRectangular1009',
           'open OddHeadCore912Fixed','',
           'private def A : Matrix (Fin 213) (Fin 324) (ZMod 1009) :=',
           '  HeadCoreFiniteKernel.modM (localMatrix (a:=9) (h:=4) (k:=6) D (0 : Fin 4))',
           'private def B : Matrix (Fin 180) (Fin 180) (ZMod 1009) :=',
           '  fun i j => A (o 0 ⟨i.val,by have hi := i.isLt; change i.val < 213; omega⟩) ((finSumFinEquiv : Fin 180 ⊕ Fin 144 ≃ Fin 324) (.inl j))',
           'private def zeroBorder (R : Matrix (Fin 33) (Fin 144) (ZMod 1009)) :',
           '    Matrix (Fin 33) (Fin 324) (ZMod 1009) :=',
           '  fun i j => Sum.elim (fun _ : Fin 180 => 0) (R i) ((finSumFinEquiv : Fin 180 ⊕ Fin 144 ≃ Fin 324).symm j)', '']
    for name in ('V','Q','R'):
        rows=a[name];n=len(rows);k=len(rows[0]);lines += [f'private def {name}rows : Array ℕ := '+lean_array([pack(r,P) for r in rows]),
        f'private def {name} : Matrix (Fin {n}) (Fin {k}) (ZMod 1009) := packedMatrix {name}rows','']
    for name,right,code,left,target,n,k,w in [('border','B','bcode','V','(1 : Matrix (Fin 180) (Fin 180) (ZMod 1009))',180,180,180),('residual','A','acode','Q','(zeroBorder R)',33,213,324)]:
        lines += [f'private def {name}Codes : Array ℕ := '+lean_array(a[code]),
                  f'private def {name}Code (k : Fin {k}) : ℕ := {name}Codes[k.val]?.getD 0',
                  'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
                  f'private theorem {name}CodeOK (k : Fin {k}) :',
                  f'    {name}Code k = PackedProduct.packNat (base {k}) (fun j => ({right} k j).val) := by',
                  '  fin_cases k <;> decide +kernel','',
                  'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
                  f'private theorem {name}RowsOK (i : Fin {n}) : rowCheck {target} {left} {name}Code i := by',
                  '  unfold rowCheck','  fin_cases i <;> decide +kernel','',
                  f'theorem {name}Product : {left} * {right} = {target} := by',
                  f'  ext i j; exact (row_sound {target} {left} {right} {name}Code {name}CodeOK i ({name}RowsOK i) j).symm',
                  f'#print axioms {name}Product','']
    lines+=['end '+ns,''];Path(path).write_text('\n'.join(lines))

def main():
    ap=argparse.ArgumentParser();g=ap.add_mutually_exclusive_group(required=True);g.add_argument('--source');g.add_argument('--local');ap.add_argument('--emit');a=ap.parse_args()
    out,W,scode,smax=certs(*(read_source(a.source) if a.source else read_local(a.local)))
    if a.emit:emit_local0(out,a.emit)
    print(json.dumps(dict(retained=[len(x['keep']) for x in out],border=[180]*4,residual_zero=True,stack_rank=144,
          max_border_digit=[x['bmax'] for x in out],max_residual_digit=[x['amax'] for x in out],max_stack_digit=smax,
          packed_terms=4*180**2+4*33*213+144**2,nonzero_residual_row_terms=54*213,verified_entries=4*180**2+4*33*324+144**2),sort_keys=True))
if __name__=='__main__':main()
