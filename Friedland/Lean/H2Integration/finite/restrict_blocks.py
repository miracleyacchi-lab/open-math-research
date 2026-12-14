"""Assemble the archived final square matrices directly in block coordinates.

Each local kernel column has a single unit entry and the pivot combination
for its label. Only the selected output rows are rescaled. A digest match
is a consistency check, not a proof of the corresponding Lean statement.
"""
from pathlib import Path
import argparse,json
from emit_rows import HERE,decode,digest,inv,mul,templates,rows,matrices,sha,np
from schur_rows import render

def local_chart(rec,core):
    c=rec['case']
    a,h=c['a'],c['h']
    marks,pure,w=templates(c)
    C=rows(marks,a,h)
    offs=0
    groups=[]
    for group,size in enumerate(core['sizes']):
        top=core['top'][offs:offs+size]
        cols=core['cols'][offs:offs+size]
        assert len(set(cols))==size and all(x//(h*h)==group for x in cols)
        unit=sorted(set(range(group*h*h,(group+1)*h*h))-set(cols))
        Z=-mul(inv(C[top][:,cols]),C[top][:,unit])%1009
        groups.append((cols,unit,Z))
        offs+=size
    assert len(groups)==a and offs+c['N']==a*h*h
    return groups,marks,pure,w

def assemble(key,rec,core,prior,emit=None):
    c=rec['case']
    a,h,k,q,n,b,N=[c[t] for t in ('a','h','k','q','templates','border','N')]
    groups,marks,pure,w=local_chart(rec,core)
    assert key==f"{a}_{c['m']}" and n==len(rec['p'])
    labels=np.repeat(np.arange(a),[len(u) for _,u,_ in groups])
    assert labels.shape==(N,)
    result=[]
    records=[]
    for i,(M,p,j,old) in enumerate(zip(matrices(a,h,k,marks,pure),rec['p'],rec['j'],prior['borders'],strict=True)):
        S=(M[j,b:]-mul(mul(M[j,:b],inv(M[p,:b])),M[p,b:]))%1009
        assert digest(S)==old[3]
        blocks=[]
        for g,(cols,unit,Z) in enumerate(groups):
            assert len(cols)*1009**2<2**52
            H=S[:,cols]
            T=mul(H,Z)
            R=(T+S[:,unit])%1009
            if emit:
                name=f"Restrict{key}t{i}g{g}"
                raw=render(name,H,Z,(-T)%1009).encode()
                (emit/(name+'.lean')).write_bytes(raw)
                records.append([name,sha(raw)])
            blocks.append(R)
        result.append(np.hstack(blocks))
    assert len(result)==n
    r=result[0].shape[0]
    assert all(A.shape==(r,N) for A in result)
    assert len(core['bot'])==N and all(0<=i<q*r for i in core['bot'])
    A=np.stack([result[t%n][l]*w[t,labels]%1009 for t,l in (divmod(i,r) for i in core['bot'])])
    assert A.shape==(N,N) and [N,digest(A)]==core['last'][:2]
    return dict(order=N,rank_rows=r,templates=n,pieces=n*a,final=digest(A),restrictions=[digest(F) for F in result],sources=records)

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--case',nargs='+')
    p.add_argument('--emit',type=Path)
    p.add_argument('--report',type=Path,required=True)
    opts=p.parse_args()
    if opts.emit:opts.emit.mkdir(exist_ok=True,parents=True)
    files=[HERE/'templates61.json',HERE/'core61.json',HERE.parent/'records/integration/inverses61.json']
    data,cores,prior=[json.loads(f.read_bytes()) for f in files]
    assert prior['certificate_file']==sha(files[0].read_bytes())
    result={}
    for key in opts.case or data:
        result[key]=assemble(key,decode(data[key]),decode(cores[key]),prior['results'][key],opts.emit)
    doc={'mode':'external block arithmetic','hashes':{f.name:sha(f.read_bytes()) for f in files+[Path(__file__)]},'cases':result}
    opts.report.write_text(json.dumps(doc,indent=2)+'\n')
    print(len(result),'final digests,',sum(x['templates'] for x in result.values()),'templates,',sum(x['pieces'] for x in result.values()),'block products')
if __name__=='__main__':main()
