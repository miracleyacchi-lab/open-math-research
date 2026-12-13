"""Re-use the original 7 ordinary matrices with short sparse pivot traces."""
from pathlib import Path
import re,ast
P=1009
def make(rows,n):
    pivots=[]
    for _ in range(n):
        cnt=[sum(j in row for row in rows) for j in range(n)]
        _,_,i,j=min(((len(row)-1)*(cnt[j]-1),len(row),i,j)
                    for i,row in enumerate(rows) for j in row)
        row=rows[i].copy()
        inv=pow(row[j],-1,P)
        pivots.append(f'⟨{i},{j},{inv}⟩')
        for r in rows:
            a=r.get(j,0)*inv%P
            if a:
                for k,x in row.items():
                    y=(r.get(k,0)-a*x)%P
                    if y: r[k]=y
                    else: r.pop(k,None)
    assert all(not r for r in rows)
    return '['+','.join(pivots)+']'
def rows(block):
    b,c,r,s,e=map(int,block.split(' : Data ')[1].split(':=')[0].split())
    X,Y,U,V,F,H=map(ast.literal_eval,re.findall(r'#(\[[^\]]*\])',block))
    n=3*b*c
    assert n==r*c+s*b+3*e
    out=[]
    for i in range(3):
        for j in range(b):
            for k in range(c):
                z={q*c+k:X[q*3+i]*Y[q*b+j]%P for q in range(r)}
                z.update({r*c+q*b+j:U[q*3+i]*V[q*c+k]%P for q in range(s)})
                z.update({r*c+s*b+3*q+i:F[q*b+j]*H[q*c+k]%P for q in range(e)})
                out.append({j:v for j,v in z.items() if v})
    return n,make(out,n)
def split(root):
    src=(root/'Cards.lean').read_text()
    sp=(root/'Sparse.lean').read_text()
    namespace='ResearchVerification.Friedland.SquareH2'
    ns=namespace+'.RestrictedCrossCertificates'
    a=sp.index('namespace '+namespace+'.SparseJetUnits')
    replay=sp[:a].replace('import Close','import Sat')
    (root/'SReplay.lean').write_text(replay.rstrip()+'\n')
    (root/'Sparse.lean').write_text('import Close\n\n'+sp[a:])
    pre=src[:src.index('def data0')].replace('import Sat','import SReplay')
    pre=pre.replace('CompactElimination1009','SparseReplay1009')
    pre=pre.replace('List (Fin (3*(b*c)) × Fin (3*(b*c)))','List (SparseReplay1009.Pivot (3*(b*c)))')
    (root/'TBase.lean').write_text(pre+'end '+ns+'\nend\n')
    for i in range(7):
        lo=src.index(f'def data{i} ')
        hi=src.index(f'def data{i+1} ') if i<6 else src.index('open SatelliteCrossLibrary (profile)')
        chunk=src[lo:hi]
        data=chunk[:chunk.index('def trace')]
        n,tr=rows(data)
        body=data+f'def trace{i} : List (SparseReplay1009.Pivot {n}) :=\n  {tr}\n\n'+chunk[chunk.index('set_option'):]
        (root/f'Tile{i}.lean').write_text(f'import TBase\n\nnamespace {ns}\nopen Matrix SatelliteCrossCertificates\n\n'+body+f'end {ns}\n')
    base=''.join(f'import Tile{i}\n' for i in range(7))+f'\nsection\nnamespace {ns}\nopen Matrix SatelliteCrossCertificates\n'
    merged=base+src[src.index('open SatelliteCrossLibrary (profile)'):]
    (root/'Cards.lean').write_text(merged)
if __name__=='__main__':
    split(Path('.'))
