"""Emit separate kernel checks for the archived right inverses.
These records validate the numerical products only. A project proof must
also identify each left matrix with the corresponding selected minor.
"""
import argparse,base64,json,zlib
from pathlib import Path
import numpy as np
from template_pivots import HERE,templates,rows,matrices,sha
from verify_templates import digest
from gram import inv,mul
from sparse61 import pack

def decode(rec):
    raw=zlib.decompress(base64.b64decode(rec['zlib_base64'],validate=True))
    if sha(raw)!=rec['sha256']:raise ValueError('certificate digest')
    return json.loads(raw)

def word(x,bits):
    if bits==39:return pack(x)
    return sum(i<<(bits*j) for j,i in enumerate(x))

def vector(M,bits):
    return '#[\n'+',\n'.join(hex(word(xs,bits)) for xs in M.astype(int).tolist())+']'

def declaration(key,part,A,X):
    assert X.shape==A.shape==(len(A),len(A))
    name=f'c{key}_{part}'
    return (f'def {name}A : Array Nat := {vector(A,10)}\n'
            f'def {name}X : Array Nat := {vector(X,39)}\n'
            f'theorem {name} : check {len(A)} {name}A {name}X = true := by decide +kernel\n'
            f'#print axioms {name}\n')

def units(rec,core,prior,kinds):
    c=rec['case']
    a,h,k,q,n,b,N=[c[t] for t in ('a','h','k','q','templates','border','N')]
    marks,pure,w=templates(c)
    C=rows(marks,a,h)
    if 'block' in kinds:
        rs=[];checks=[];r=0
        for i,t in enumerate(core['sizes']):
            A=C[core['top'][r:r+t]][:,core['cols'][r:r+t]]
            X=inv(A)
            checks.append([t,digest(A),digest(X)])
            rs.append(('d'+str(i),A,X))
            r+=t
        assert sha(json.dumps(checks).encode())==core['blocks']
        yield from rs
    if not {'border','core'} & kinds:return
    S=[]
    for i,(M,p,j,old) in enumerate(zip(matrices(a,h,k,marks,pure),rec['p'],rec['j'],prior['borders'],strict=True)):
        A=M[p,:b];X=inv(A)
        assert [len(A),digest(A),digest(X)]==old[:3]
        if 'border' in kinds:yield 'b'+str(i),A,X
        if 'core' in kinds:
            Z=(M[j,b:]-mul(mul(M[j,:b],X),M[p,b:]))%1009
            assert digest(Z)==old[3]
            S.append(Z)
    if 'core' not in kinds:return
    K=np.zeros((a*h*h,N))
    r=offset=0
    for i,t in enumerate(core['sizes']):
        top=core['top'][r:r+t];piv=core['cols'][r:r+t]
        free=sorted(set(range(i*h*h,(i+1)*h*h))-set(piv))
        K[free,offset:offset+len(free)]=np.eye(len(free))
        K[piv,offset:offset+len(free)]=(-mul(inv(C[top][:,piv]),C[top][:,free]))%1009
        r+=t;offset+=len(free)
    assert digest(K)==core['basis']
    A=np.vstack([mul(S[i%n]*np.repeat(w[i],h*h)%1009,K) for i in range(q)])[core['bot']]
    X=inv(A)
    assert [len(A),digest(A),digest(X)]==core['last'][:3]
    yield 'last',A,X

def main():
    if not __debug__:raise ValueError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('--case',nargs='+')
    p.add_argument('--kind',nargs='+',choices=['border','block','core'],default=['block'])
    p.add_argument('--prefix',default='LocalRows')
    p.add_argument('--limit',type=int,default=240000)
    a=p.parse_args()
    a.out.mkdir(exist_ok=True,parents=True)
    files=[HERE/'templates61.json',HERE/'core61.json',HERE.parent/'records/integration/inverses61.json']
    data,cores,prior=[json.loads(f.read_bytes()) for f in files]
    assert prior['certificate_file']==sha(files[0].read_bytes())
    start=('import NumericRows\nnamespace Friedland.Word.Numeric\n'
           'set_option maxRecDepth 12000\nset_option maxHeartbeats 8000000\n')
    end='end Friedland.Word.Numeric\n'
    page=start;items=[];results={}
    def save(text,items):
        module=a.prefix+str(len(results))
        raw=(text+end).encode()
        (a.out/(module+'.lean')).write_bytes(raw)
        results[module]=dict(source_sha256=sha(raw),bytes=len(raw),units=items)
    for key in a.case or list(data):
        for part,A,X in units(decode(data[key]),decode(cores[key]),prior['results'][key],set(a.kind)):
            piece=declaration(key,part,A,X)
            if len(page)+len(piece)+len(end)>a.limit and items:
                save(page,items);items=[];page=start
            page+=piece
            items.append([key,part,len(A),digest(A),digest(X)])
    if items:save(page,items)
    (a.out/(a.prefix+'.json')).write_text(json.dumps(results,indent=1)+'\n')
    print(len(results),sum(len(v['units']) for v in results.values()),sum(v['bytes'] for v in results.values()))
if __name__=='__main__':main()
