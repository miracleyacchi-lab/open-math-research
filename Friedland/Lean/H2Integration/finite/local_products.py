"""Construct and independently test the (13,23) local and stacked witnesses.
Every product here is over F_1009. This is the external data preparation step.
"""
from pathlib import Path
import hashlib, json, re, sys
import numpy as np
from gram import P, mul, checked, Singular

def factors(path):
    text=path.read_text()
    def array(key):
        m=re.search(key+r' := #\[(.*?)\]',text,re.S)
        return np.array([int(v) for v in m[1].split(',')],dtype=np.float64)
    return array('marks').reshape(17,27),array('pure').reshape(8,13,31)

def rows(points,a,h):
    # leCode / ceCode. The coordinate of the first varying factor
    # precedes those of the other two.
    k=len(points)
    out=np.zeros((k,a+2*h,a,h,h))
    for t,v in enumerate(points):
        x,y,z=v[:a],v[a:a+h],v[a+h:]
        for i in range(a):out[t,i,i,:,:]=np.outer(y,z)
        for j in range(h):
            out[t,a+j,:,j,:]=np.outer(x,z)
            out[t,a+h+j,:,:,j]=np.outer(x,y)
    return out.reshape(k*(a+2*h),a*h*h)%P

def blocks(marks,pure):
    a,h=13,7
    center=rows(marks,a,h)
    # The last 4k local equations involve marks and a private direction.
    last=np.zeros((17,4,13,9,9))
    for t,v in enumerate(marks):
        for j in range(2):
            last[t,j,:,j,2:]=np.outer(v[:a],v[a+h:])
            last[t,j+2,:,2:,j]=np.outer(v[:a],v[a:a+h])
    order=np.arange(a*9*9).reshape(a,9,9)
    border=np.concatenate((order[:,:2,:].reshape(a,18),order[:,2:,:2].reshape(a,14)),1)
    indices=np.r_[border.ravel(),order[:,2:,2:].ravel()]
    assert np.array_equal(np.sort(indices),np.arange(a*9*9))
    return center,[np.vstack((rows(v,a,h+2),last.reshape(68,-1)))[:,indices]%P for v in pure]

def left_inverse(A,rng):
    for i in range(40):
        x=A.T if i==0 else mul(A.T,np.diag(rng.integers(1,P,size=len(A)).astype(float)))
        try: U=mul(checked(mul(x,A)),x)
        except Singular:continue
        assert np.array_equal(mul(U,A),np.eye(A.shape[1]))
        return U
    raise ArithmeticError('Cannot find left inverse')

def generate(path):
    C,local=blocks(*factors(path))
    rng=np.random.default_rng(1323)
    assert C.shape==(459,637)
    us,vs,rs=[],[],[]
    for A in local:
        assert A.shape==(471,1053)
        B,W=A[:,:416],A[:,416:]
        U=left_inverse(B,rng)
        raw=rng.integers(0,P,size=(55,471)).astype(float)
        V=(raw-mul(mul(raw,B),U))%P
        R=mul(V,W)
        assert not np.any(mul(V,B))
        assert np.array_equal(mul(V,A),np.hstack((np.zeros((55,416)),R)))
        us.append(U);vs.append(V);rs.append(R)
    combined=np.vstack([C,*rs])
    assert combined.shape==(899,637)
    Z=left_inverse(combined,rng)
    return dict(U=np.stack(us),V=np.stack(vs),R=np.stack(rs),Z=Z)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    original=Path(sys.argv[1])/'ReuseHeadCoreAnchor13_23Input.lean'
    rec={'status':'External product checks only','input_sha256':hashlib.sha256(original.read_bytes()).hexdigest()}
    for key,a in generate(original).items():
        rec[key]=dict(shape=a.shape,sha256_le16=hashlib.sha256(a.astype('<u2').tobytes()).hexdigest())
    print(json.dumps(rec,indent=2))
