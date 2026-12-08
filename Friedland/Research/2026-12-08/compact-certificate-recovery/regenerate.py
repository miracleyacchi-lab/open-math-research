#!/usr/bin/env python3
"""Deterministic reconstruction of compact seven-slice certificates.
Exact external arithmetic only; not Lean acceptance or recovery of 96 Lean sources.
No network or Git writes. Requires Python and NumPy.
"""
import argparse, hashlib, json, random, time
from pathlib import Path
import numpy as np
MATRIX_SHA='3c3c6d1652601a0a5789e7c5648bdee5d262495b31b52b1a79c047a9fcbc6261'
INVERSE_SHA='549fef0b813133979b54fcd0c44a940bbd61928bce8e2fd318c7c4518b3c67ff'
SEEDS={10:20261135,28:20261129}; P=11

def check(c,msg):
    if not c: raise RuntimeError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def critical(m): return (7*m*m+2*m+4)//(2*m+5)
def base_factors(m):
    rng=random.Random(SEEDS[m]+100*m)
    return [(x,rng.randrange(1,1<<m),rng.randrange(1,1<<m)) for x in rng.sample(range(1,128),critical(m))]
def square_rows(m,f):
    for i in range(7):
        for j in range(m):
            for k in range(m):
                w=0
                for t,(x,y,z) in enumerate(f):
                    s=t*(7+2*m);xi=(x>>i)&1;yj=(y>>j)&1;zk=(z>>k)&1
                    if yj and zk:w |= 1<<(s+i)
                    if xi and zk:w |= 1<<(s+7+j)
                    if xi and yj:w |= 1<<(s+7+m+k)
                yield w
def packed_words(xs,width): return b''.join(x.to_bytes(width,'little') for x in xs)
def gf2_inverse(rows,ncols):
    n=len(rows);cols=[0]*ncols
    for i,row in enumerate(rows):
        while row:
            b=row&-row;cols[b.bit_length()-1] |= 1<<i;row^=b
    piv={};used=0
    for c,col in enumerate(cols):
        v,mask=col,1<<c
        while v:
            k=v.bit_length()-1
            if k not in piv:piv[k]=(v,mask);break
            pv,pm=piv[k];v^=pv;mask^=pm
        used=c+1
        if len(piv)==n:break
    check(len(piv)==n,'GF2 rank deficient')
    inv=[]
    for i in range(n):
        v,mask=1<<i,0
        while v:
            pv,pm=piv[v.bit_length()-1];v^=pv;mask^=pm
        w=mask;image=0
        while w:
            b=w&-w;image^=cols[b.bit_length()-1];w^=b
        check(image==1<<i,f'GF2 inverse failed: {i}');inv.append(mask)
    return inv,used
def save_json(path,obj): path.write_text(json.dumps(obj,ensure_ascii=False,indent=2,sort_keys=True)+'\n',encoding='utf-8')
def square(m,out):
    f=base_factors(m);r=len(f);n=7*m*m;p=r*(7+2*m);w=(p+7)//8
    rows=list(square_rows(m,f));mat=packed_words(rows,w)
    inv,used=gf2_inverse(rows,p);data=packed_words(inv,w)
    rec=dict(case='s'+str(m),field=2,terms=r,rows=n,columns=p,rank=n,all_basis_images_checked=n,elimination_used_columns=used,actual_matrix_sha256=sha(mat),inverse_sha256=sha(data),inverse_bytes=len(data),word_bytes=w,serialization='little-endian basis preimages in row order; high padding bits zero')
    if m==28:
        rec['historical_matrix_sha256_match']=rec['actual_matrix_sha256']==MATRIX_SHA
        rec['historical_inverse_sha256_match']=rec['inverse_sha256']==INVERSE_SHA
        check(rec['historical_matrix_sha256_match'],'Historical s28 matrix hash differs')
    save_json(out/f's{m}_factors.json',f);(out/f's{m}_inverse.bin').write_bytes(data)
    print(json.dumps(rec,sort_keys=True),flush=True);return rec
def border_factors(m):
    b=critical(m);rng=np.random.default_rng(20261129)
    ox=rng.integers(P,size=(b,7));oy=rng.integers(P,size=(b,m));oz=rng.integers(P,size=(b,m));ny=rng.integers(P,size=(7,m));nz=rng.integers(P,size=(7,m));sy=np.arange(7);sz=rng.permutation(7)
    return ox,oy,oz,ny,nz,sy,sz
def border_matrix(m,f):
    ox,oy,oz,ny,nz,sy,sz=f;b=len(ox);n=m+2;d=7+2*n
    Y=np.column_stack([np.ones(7,dtype=int),sy,ny]);Z=np.column_stack([np.ones(7,dtype=int),sz,nz]);X=np.eye(7,dtype=int)
    rows=[(i,j,k) for i in range(7) for j in range(n) for k in range(n) if j<2 or k<2]
    A=np.zeros((len(rows),7*d+4*b),dtype=np.int16)
    for ri,(i,j,k) in enumerate(rows):
        for t in range(7):
            s=t*d;A[ri,s+i]=Y[t,j]*Z[t,k]%P;A[ri,s+7+j]=X[t,i]*Z[t,k]%P;A[ri,s+7+n+k]=X[t,i]*Y[t,j]%P
        s=7*d
        if j<2<=k:A[ri,s+j::4]=ox[:,i]*oz[:,k-2]%P
        if k<2<=j:A[ri,s+2+k::4]=ox[:,i]*oy[:,j-2]%P
    return A
def eliminate(A,need_inverse):
    n,m=A.shape;V=np.concatenate([A,np.eye(n,dtype=np.int16)],axis=1) if need_inverse else A.copy()
    r=0;piv=[]
    for c in range(m):
        ids=np.flatnonzero(V[r:,c])
        if not len(ids):continue
        k=r+int(ids[0]);V[[r,k]]=V[[k,r]]
        V[r,c:]=(V[r,c:]*pow(int(V[r,c]),-1,P))%P
        ids=np.flatnonzero(V[r+1:,c])+r+1
        if len(ids):V[ids,c:]=(V[ids,c:]-V[ids,c,None]*V[r,c:])%P
        piv.append(c);r+=1
        if r==n:break
    check(r==n,'Border rank deficient')
    if not need_inverse:return piv,None
    for i in range(n-1,-1,-1):
        c=piv[i];ids=np.flatnonzero(V[:i,c]);
        if len(ids):V[ids,c:]=(V[ids,c:]-V[ids,c,None]*V[i,c:])%P
    B=np.zeros((m,n),dtype=np.uint8);B[piv,:]=V[:,m:]
    check(np.array_equal(A.astype(np.int64)@B.astype(np.int64)%P,np.eye(n,dtype=np.int64)),'AB != I')
    return piv,B
def border(m,out,large_inverse=False):
    f=border_factors(m);A=border_matrix(m,f);n,c=A.shape
    check((n,c)==(28*(m+1),7*(7+2*(m+2))+4*critical(m)),'wrong border shape')
    piv,B=eliminate(A,m!=85 or large_inverse)
    save_json(out/f'b{m}_factors.json',{k:v.tolist() for k,v in zip(('ox','oy','oz','ny','nz','sy','sz'),f)})
    save_json(out/f'b{m}_pivots.json',piv)
    rec=dict(case='b'+str(m),field=P,base_terms=critical(m),extra_terms=7,rows=n,columns=c,rank=len(piv),matrix_sha256_u8_row_major=sha(A.astype(np.uint8).tobytes()),certificate='right inverse AB=I checked' if B is not None else 'full row rank by exact modular Gaussian elimination; factors and pivot indices saved')
    if B is not None:
        data=B.tobytes();(out/f'b{m}_inverse_u8.bin').write_bytes(data);rec.update(inverse_sha256=sha(data),inverse_shape=list(B.shape),inverse_bytes=len(data),all_product_entries_verified=n*n)
    print(json.dumps(rec,sort_keys=True),flush=True);return rec
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--out',type=Path,default=Path('certificates'));ap.add_argument('--cases',nargs='+',choices=['s10','s28','b10','b28','b85'],default=['s10','s28','b10','b28','b85']);ap.add_argument('--large-inverse',action='store_true');a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    records=[]
    for case in a.cases:
        t=time.monotonic();m=int(case[1:]);rec=square(m,a.out) if case[0]=='s' else border(m,a.out,a.large_inverse);rec['elapsed_seconds']=round(time.monotonic()-t,3);records.append(rec)
        save_json(a.out/'records.json',dict(scope='external exact arithmetic; not Lean acceptance; no historical source reconstruction claimed',numpy_version=np.__version__,records=records))
    print('EXACT_CERTIFICATES_REGENERATED; LEAN_NOT_RUN',flush=True)
if __name__=='__main__':main()
