#!/usr/bin/env python3
"""Generate exact packed modular-product data from one *already supplied*
immutable M.2/O.2 transcript. No elimination, rank search, seed search, or
row expansion outside the one parent-pinned R112 key. SOURCE ONLY until
explicit approval. Every output is proof data, not a formal theorem.
"""
from pathlib import Path
from hashlib import sha256
import argparse,json,os
from R112IndependentPinnedReplay2039 import PIN, matrix, mulmod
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
    # Optional small-whole route: compose the GIVEN historical band transcript
    # into a rectangular left inverse. No new pivot selection/elimination or
    # search. All resulting integer product claims remain unproved in Lean
    # until the actual emitted certificates AND physical row identities pass.
    assert len(cert['tests']) == 2 and len(cert['arms']) == 19
    for ti,T in enumerate(cert['tests']):
        n,k,q=T['n'],T['k'],T['q'];m=k*l;size=q*d
        assert (n,k,q)==[(19,11,8),(17,10,7)][ti]
        AA=np.concatenate(allA[:k],axis=0)
        BB=np.concatenate(allB[k:k+q],axis=1)
        unweighted=mulmod(AA,BB,p)
        gamma=np.zeros((k,q),dtype=np.int64)
        C=np.zeros((size,m),dtype=np.int64)
        U=np.zeros((size,size),dtype=np.int64)
        seen=set()
        K=np.zeros((m,size),dtype=np.int64)
        assert len(T['stages'])==k
        for si,S in enumerate(T['stages']):
            z,x,y=S['z'],S['x'],S['y']
            assert z==si and x==max(0,z*l//d-1) and y==min(q,((z+1)*l+d-1)//d+1) and x<y
            gamma[z,x:y]=np.asarray(S['gamma'][x:y],dtype=np.int64)
            lo=x*d;hi=y*d;width=hi-lo
            weighted=(unweighted[z*l:(z+1)*l,:]*np.repeat(gamma[z],d)[None,:])%p
            K[z*l:(z+1)*l,:]=weighted
            assert np.all(weighted[:,:lo]==0) and np.all(weighted[:,hi:]==0)
            assert np.array_equal(weighted[:,lo:hi],matrix(S['input'],(l,width),p))
            old=S['prior'];fresh=S['new']
            assert len(old)==len(set(old)) and len(fresh)==len(set(fresh))
            assert all(j in seen and lo<=j<hi and np.all(U[j,:lo]==0) and np.all(U[j,hi:]==0) for j in old)
            coeff=matrix(S['coef'],(len(fresh),l+len(old)),p)
            outrows=matrix(S['out'],(len(fresh),width),p)
            for j,v in enumerate(fresh):
                assert v not in seen and lo<=v<hi and outrows[j,v-lo]==1 and np.all(outrows[j,:v-lo]==0)
                combo=np.zeros(m,dtype=np.int64)
                combo[z*l:(z+1)*l]=coeff[j,:l]
                # Each prior row is itself the exact earlier expansion in
                # ORIGINAL full rows, not an extra independent row.
                if old:combo=(combo+coeff[j,l:]@C[old,:])%p
                C[v]=combo
                U[v,lo:hi]=outrows[j]
                seen.add(v)
        assert seen==set(range(size))
        assert np.array_equal(np.diag(U),np.ones(size,dtype=np.int64)) and np.all(np.tril(U,-1)==0)
        assert np.array_equal(mulmod(C,K,p),U)  # independent product, no rank query
        # Deterministic descending back-substitution in the GIVEN unit-upper
        # U. This finds no new pivots; its diagonal is already certified.
        Li=C.copy()
        for i in reversed(range(size)):
            if i+1<size:
                Li[i]=(Li[i]-U[i,i+1:]@Li[i+1:,:])%p
        I=np.eye(size,dtype=np.int64)
        assert np.array_equal(mulmod(Li,K,p),I)
        # Only 2 packed whole products per period, instead of 2 each stage.
        nameAB=save(f'period{ti}WholeAB',AA,BB,unweighted)
        nameInv=save(f'period{ti}WholeLeftInverse',Li,K,I)
        manifest['tests'].append({'n':n,'k':k,'q':q,'gammaRows':gamma.tolist(),
            'wholeAB':nameAB,'wholeLeftInverse':nameInv,'rowCount':m,'colCount':size})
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
