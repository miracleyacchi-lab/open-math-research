#!/usr/bin/env python3
"""Generate exact packed modular-product data from one *already supplied*
immutable M.2/O.2 transcript. No elimination, rank search, seed search, or
row expansion outside the two parent-pinned keys. SOURCE ONLY until
explicit approval. Every output is proof data, not a formal theorem.
"""
from pathlib import Path
from hashlib import sha256
import argparse,json,os
from FAR5OriginalTwoRowIndependentReplayV22039 import PIN, matrix, mulmod
import numpy as np

def hbytes(x):return sha256(x).hexdigest()
def packed(v,B):
    z=0
    for t in reversed(v):
        assert 0<=int(t)<B
        z=z*B+int(t)
    return z

def prod_cert(A,C,R,p):
    m,k=A.shape;kk,n=C.shape;assert kk==k and R.shape==(m,n)
    assert all(np.all(v>=0) and np.all(v<p) for v in (A,C,R))
    assert k*(p-1)**2<2**63
    V=A@C
    assert np.array_equal(V%p,R)
    Q=V//p;Q0=k*(p-1)+1
    assert np.all(Q<Q0)
    B=max(k*(p-1)**2,p*(Q0-1)+(p-1))+1
    a=[packed(row,p) for row in A]
    c=[packed(row,p) for row in C]
    rr=[packed(row,p) for row in R]
    q=[packed(row,Q0) for row in Q]
    wc=[packed(row,B) for row in C]
    wr=[packed(row,B) for row in R]
    wq=[packed(row,B) for row in Q]
    assert all(sum(int(A[i,j])*wc[j] for j in range(k))==p*wq[i]+wr[i] for i in range(m))
    # Decimal strings are not JSON numeric approximations.
    return {'m':m,'n':n,'k':k,'p':p,'base':B,'quotientBase':Q0,
        'left':list(map(str,a)),'right':list(map(str,c)),'rem':list(map(str,rr)),
        'quotient':list(map(str,q)),'wideRight':list(map(str,wc)),
        'wideRem':list(map(str,wr)),'wideQuotient':list(map(str,wq))}

def emit_lean_product(path,mod,name,D):
    fields=['left','right','rem','quotient','wideRight','wideRem','wideQuotient']
    s=['import FAR5PackedRectLiteralV52039','namespace FACombo.R5',f'namespace {mod}']
    s += [f'def {name} : PackedRectLiteral2039 where']
    s += [f'  {f}:=#[{",".join(D[f])}]' for f in fields]
    s += [f'  base:={D["base"]}',f'  quotientBase:={D["quotientBase"]}']
    # A per-product strict/kernel check, not one enormous all-data .decide.
    args=' '.join(str(D[f]) for f in ['m','n','k','p'])
    s += [f'theorem {name}_valid : {name}.valid {args} := by decide +kernel',
          f'theorem {name}_sound := {name}.sound {args} {name}_valid',
          f'#print axioms {name}_sound',f'end {mod}','end FACombo.R5','']
    Path(path).write_text('\n'.join(s))

def emit_one(key,source,out):
    raw=source.read_bytes();cert=json.loads(raw);xyz,p,seed,pa=PIN[key]
    assert cert['key']==xyz and cert['prime']==p
    assert cert['pass']==pa and cert['seed']==seed
    a,b,c,r,e=xyz;l=a+b-2;d=e-l;n0=e;w0=n0+e
    I=list(zip(cert['I_b'],cert['I_a']))
    assert len(I)==w0 and len(set(I))==w0
    assert all(0<=j<b and 0<=i<a for j,i in I)
    # All actual exterior marks, one per excluded cell. The explicit
    # full inverse of the actual cell equivalence is finite arithmetic.
    ext=[(j,i) for j in range(b) for i in range(a) if (j,i) not in set(I)]
    assert len(ext)+n0==r
    coords=I+ext;coord_inverse=[coords.index((j,i)) for j in range(b) for i in range(a)]
    X=matrix(cert['Xactive'],(n0,a),p);Y=matrix(cert['Yactive'],(n0,b),p)
    R0=cert['radial'];Fp=matrix(R0['kernel'],(w0,e),p)
    manifest={'key':xyz,'sourceSHA':hbytes(raw),'prime':p,'cellCoordinates':coords,
      'cellInverse':coord_inverse,'cellForward':[j*a+i for j,i in coords],
      'activeX':X.tolist(),'activeY':Y.tolist(),
      'radialKernelPack':[str(packed(row,p)) for row in Fp],
      'radialSelection':R0['rows'],'radialPivot':R0['piv'],
      'radialFree':R0['free'],'ownerCharts':[], 'products':[], 'tests':[]}
    def save(n,A,C,R):
        D=prod_cert(A,C,R,p)
        fn=out/f'{n}.json';fn.write_text(json.dumps(D,separators=(',',':'))+'\n')
        # The generated source may be individually checked after the
        # generic sound theorem is verified, never by trusting JSON.
        mod=f'R5Packed{key}_{n}2039';ln=out/f'{mod}.lean'
        emit_lean_product(ln,mod,'data',D)
        manifest['products'].append({'name':n,'json':fn.name,'jsonSHA':hbytes(fn.read_bytes()),
          'source':ln.name,'sourceSHA':hbytes(ln.read_bytes()),'shape':[D['m'],D['k'],D['n']]})
        return n
    P0=np.array([(X[:,i]*Y[:,j])%p for j,i in I]).T
    V=matrix(R0['inv'],(n0,n0),p);R=matrix(R0['rref'],(n0,w0),p)
    save('radialRREF',V,P0[R0['rows'],:],R)
    allR=[];allB=[];allA=[]
    for i,z in enumerate(cert['arms']):
        A=np.zeros((l,w0),dtype=np.int64)
        for v,row in enumerate(z['rows']):
            assert 0<=row<a+b
            for h,(j,t) in enumerate(I):
                A[v,h]=int(Y[i,j]) if row<a and t==row else (int(X[i,t]) if row>=a and j==row-a else 0)
        Q=mulmod(A,Fp,p);RR=matrix(z['rref'],(l,e),p);B=matrix(z['kernel'],(e,d),p)
        M=matrix(z['inv'],(l,l),p)
        name1=save(f'owner{i:03d}Projected',A,Fp,Q)
        name2=save(f'owner{i:03d}RREF',M,Q,RR)
        allR.append(RR);allB.append(B)
        dedicated=None
        if i<len(cert['dedicated']):
            da=cert['dedicated'][i];daA=matrix(da['A'],(l,e),p);daM=matrix(da['mix'],(l,l),p)
            if p==1009:
                assert np.array_equal(daA,RR) and np.array_equal(daM,M)
                dedicated=name2
            else:
                dedicated=save(f'owner{i:03d}DedicatedPaperA',daM,Q,daA)
            allA.append(daA)
        manifest['ownerCharts'].append({'owner':i,'rows':z['rows'],'pivot':z['piv'],'free':z['free'],
          'kernelPack':[str(packed(row,p)) for row in B],'projected':name1,'rref':name2,'dedicated':dedicated})
    for ti,T in enumerate(cert['tests']):
        k,q=T['k'],T['q'];size=q*d;prev={};stages=[];gammaRows=[[0]*q for _ in range(k)]
        for si,S in enumerate(T['stages']):
            z,x,y=S['z'],S['x'],S['y'];lo=x*d;hi=y*d;width=hi-lo
            assert x<y and y<=q and z<k
            weights=np.array(S['gamma'],dtype=np.int64)
            W=np.concatenate([allB[k+j]*int(weights[j])%p for j in range(x,y)],axis=1)
            C0=matrix(S['input'],(l,width),p)
            name1=save(f'test{ti}stage{si:03d}Physical',allA[z],W,C0)
            old=[]
            for v in S['prior']:
                st,high,row=prev[v];assert st<si and lo<=v<hi and high<=hi
                u=np.zeros(width,dtype=np.int64);u[v-lo:high-lo]=row;old.append(u)
            factor=np.concatenate([C0,np.asarray(old,dtype=np.int64).reshape(len(old),width)],axis=0)
            M=matrix(S['coef'],(len(S['new']),factor.shape[0]),p);U=matrix(S['out'],(len(S['new']),width),p)
            name2=save(f'test{ti}stage{si:03d}Pivot',M,factor,U)
            for j,v in enumerate(S['new']):
                assert v not in prev and lo<=v<hi and U[j,v-lo]==1 and np.all(U[j,:v-lo]==0)
                prev[v]=(si,hi,U[j,v-lo:].copy())
            gammaRows[z]=[int(weights[j]) if x<=j<y else 0 for j in range(q)]
            stages.append({'owner':z,'left':x,'right':y,'lo':lo,'len':width,'origCount':l,
                'original':[z*l+i for i in range(l)],'new':S['new'],'prior':S['prior'],
                'gamma':gammaRows[z],
                'physical':name1,'pivot':name2})
        assert sorted(prev)==list(range(size))
        pinv=[None]*size
        for s,t in enumerate(stages):
            for j,v in enumerate(t['new']):pinv[v]=[s,j]
        assert all(x is not None for x in pinv)
        manifest['tests'].append({'n':T['n'],'k':k,'q':q,'gammaRows':gammaRows,'stages':stages,'pivotInverse':pinv})
    manifest['status']='Unverified generated proof data; no rank or Lean claim. Actual products require exact kernel checks.'
    out.joinpath('manifest.json').write_text(json.dumps(manifest,separators=(',',':'))+'\n')

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('key',choices=PIN);ap.add_argument('certificate',type=Path);ap.add_argument('freshOutput',type=Path)
    ns=ap.parse_args()
    if os.environ.get('H3_R5_EXTRACT_APPROVED')!='1':raise SystemExit('NO RUN WITHOUT EXPLICIT PARENT SINGLE KEY APPROVAL')
    # Fresh destination only; never overwrite an earlier proof/check.
    ns.freshOutput.mkdir(parents=False,exist_ok=False)
    emit_one(ns.key,ns.certificate,ns.freshOutput)
if __name__=='__main__':main()
