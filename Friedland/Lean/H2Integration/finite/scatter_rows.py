"""Kernel-coordinate certificates. Only pivot rows times the nontrivial
part of each basis are multiplied. The free part is an identity matrix.
The entire scattered basis is also checked against the archived digest.
"""
from emit_rows import HERE,decode,digest,inv,mul,templates,rows,vector,sha,np
from pathlib import Path
import json,argparse

def compute(k,rec,core):
    c=rec['case']
    a,h,k0,N=[c[n] for n in ('a','h','k','N')]
    C=rows(templates(c)[0],a,h)
    K=np.zeros((a*h*h,N))
    assert len(core['sizes'])==a and sum(core['sizes'])+N==a*h*h
    r=offset=0
    out=[]
    for i,t in enumerate(core['sizes']):
        top=core['top'][r:r+t]
        piv=core['cols'][r:r+t]
        assert all(j//(h*h)==i for j in piv)
        assert len(set(piv))==len(piv)==t
        free=sorted(set(range(i*h*h,(i+1)*h*h))-set(piv))
        assert all((j%(a+2*h) if j%(a+2*h)<a else j//(a+2*h))==i for j in top)
        A=C[top][:,piv]
        Y=C[top][:,free]
        Z=(-mul(inv(A),Y))%1009
        assert ((mul(A,Z)+Y)%1009==0).all()
        K[free,offset:offset+len(free)]=np.eye(len(free))
        K[piv,offset:offset+len(free)]=Z
        out.append((i,c,t,A,Z,Y,[divmod(j%(h*h),h) for j in free]))
        r+=t
        offset+=len(free)
    assert digest(K)==core['basis']
    return out

def lines(k,block,parent):
    i,c,t,A,Z,Y,free=block
    a,h,seed=[c[n] for n in ('a','h','seed')]
    name=f'c{k}_d{i}'
    assert f'def {name}A : Array Nat := {vector(A,10)}\n' in parent
    xs=','.join(f'({p},{q})' for p,q in free)
    f=len(free)
    return (
        f'def {name}U (j:Fin {f}) : Fin {h} × Fin {h} := (#[{xs}] : Array (Fin {h} × Fin {h}))[j.val]?.getD (0,0)\n'
        f'def {name}Z : Array Nat := {vector(Z,39)}\n'
        f'def {name}Y : Array Nat := {vector(Y,10)}\n'
        f'theorem {name}row : ∀ t,rowLabel0 ({name}R t)={i} := by decide +kernel\n'
        f'theorem {name}col : ∀ t,({name}C t).1=({i}:Fin {a}) := by decide +kernel\n'
        f'theorem {name}free : ∀ s j,cell {seed} ({name}R s) ({i},{name}U j)=entry ({name}Y[s.val]?.getD 0) j.val := by decide +kernel\n'
        f'theorem {name}zero : productCheck {t} {t} {f} {name}A {name}Z {name}Y=true := by decide +kernel\n'
        +''.join(f'#print axioms {name}{p}\n' for p in ('row','col','free','zero')))

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path)
    args=p.parse_args()
    work=args.work
    t,c=(json.loads((HERE/f).read_bytes()) for f in ('templates61.json','core61.json'))
    blocks={k:compute(k,decode(t[k]),decode(c[k])) for k in t}
    report={}
    for prefix in ('Units8','OtherBlocks'):
        for base,info in json.loads((work/(prefix+'.json')).read_text()).items():
            parent=(work/(base+'.lean')).read_text()
            assert sha(parent.encode())==info['source_sha256']
            head='Scatter'+base
            module=f'import RectRows\nimport Align{base}\nnamespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark\nopen Friedland.Word.Numeric\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8000\n'
            # The row label is expressed by the original sum eliminator.
            raw=[]
            counts=[]
            for k,part,*_ in info['units']:
                if not part.startswith('d'): continue
                block=blocks[k][int(part[1:])]
                text=lines(k,block,parent)
                text=text.replace('rowLabel0','(fun r:Eqn %d %d %d => match r.2 with | .inl j => j.val | .inr _ => r.1.val)'%tuple(block[1][f] for f in ('a','h','k')))
                raw.append(text)
                counts.append(block[2]*len(block[-1]))
            if not raw:continue
            groups=[[]]
            for text,count in zip(raw,counts,strict=True):
                if sum(len(x.encode()) for x,_ in groups[-1])+len(text.encode())>435000:
                    groups.append([])
                groups[-1].append((text,count))
            for i,page in enumerate(groups):
                tag=head+('_'+str(i) if len(groups)>1 else '')
                source=module+''.join(x for x,_ in page)+'end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark\n'
                assert len(source.encode())<=440000
                dest=work/(tag+'.lean')
                if not dest.exists() or dest.read_text()!=source:dest.write_text(source)
                report[tag]=dict(blocks=len(page),cells=sum(n for _,n in page),source=sha(source.encode()),
                    base=base,alignment=sha((work/('Align'+base+'.lean')).read_bytes()),parent=info['source_sha256'])
    assert sum(v['blocks'] for v in report.values())==851
    assert sum(v['cells'] for v in report.values())==337561
    (work/'Scatter.json').write_text(json.dumps(report,indent=2)+'\n')
    print('851 products, 337561 entries, 61 complete archived basis digests matched')
if __name__=='__main__':main()
