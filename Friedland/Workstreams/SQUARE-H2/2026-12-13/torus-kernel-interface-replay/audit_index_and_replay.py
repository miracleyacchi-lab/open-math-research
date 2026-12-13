#!/usr/bin/env python3
"""Audit the exact Torus input reindexing and one-base Lean replay modulo 1009.
Usage: python audit_index_and_replay.py OLD_INPUT.lean [--candidate NEW_INPUT.lean]
Optional --certificate writes only row selections, hashes and dimensions.
No Lean execution, and no dense generated matrices are written.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path
import numpy as np

P, MOD = 1009, 1022117
A, Q, H, K = 13, 126, 6, 4
L, B, C, N = 8, 364, 468, 393
OLD = 'fdbf144a90590078d8a7dd6720d65b79a7ce1db3'
NEW = '7bba839320505d5e0ec83cbb7e80d56a072fdd83'


def git_blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def parse(path, expected):
    raw = Path(path).read_bytes()
    if git_blob(raw) != expected:
        raise ValueError('unexpected input blob; re-audit source')
    s = raw.decode()
    def arr(name):
        m = re.search(name+r'\s*:=\s*#\[([\d,\s]+)\]',s)
        if m is None:
            raise ValueError(name)
        return np.array([int(x) for x in re.findall(r'\d+',m[1])], dtype=np.int64)
    return s, arr('pure').reshape(A,29), arr('marks').reshape(K,25)


def exponent(b,u):
    return b*36*u if u<13 else b*6*(u-15) if 15<=u<21 else b*(u-23) if 23<=u else 0


def power(e):
    v,n,acc=11,e,1
    for _ in range(32):
        if n==0:
            break
        if n%2==1:
            acc=acc*v%MOD
        v=v*v%MOD
        n//=2
    assert n==0
    return acc


def coefficient(base,b,t,u):
    return int(base[t,u])*power(exponent(b,u))%MOD


def reindex(base):
    old=[coefficient(base,b,t,u) for b in range(Q) for t in range(A) for u in range(29)]
    new=[coefficient(base,i//(A*29),(i//29)%A,i%29) for i in range(Q*A*29)]
    assert old==new
    for b in range(Q):
        for t in range(A):
            for u in range(29):
                i=(b*A+t)*29+u
                assert (i//(A*29),(i//29)%A,i%29)==(b,t,u)
                assert new[i]==coefficient(base,b,t,u)
    return np.asarray(old,dtype=np.int64).reshape(Q,A,29)


COORDS=np.array([(i,j,k) for i in range(A) for j in range(L) for k in range(L) if j<2 or k<2]
                +[(i,j,k) for i in range(A) for j in range(2,L) for k in range(2,L)],dtype=np.int64)
I,J,T=COORDS.T
WX=np.arange(A)*36
WY=np.array([0,0]+[6*j for j in range(H)])
WZ=np.array([0,0]+list(range(H)))
CW=WX[I]+WY[J]+WZ[T]


def arms(x,y,z):
    return np.concatenate([(np.arange(A)[:,None]==I)*y[J]*z[T],
                           (np.arange(L)[:,None]==J)*x[I]*z[T],
                           (np.arange(L)[:,None]==T)*x[I]*y[J]],axis=0)


def local_matrix(pure,marks):
    rows=[arms(v[:A],v[A:A+L],v[A+L:]) for v in pure]
    for mark in marks:
        x,y,z=mark[:A],mark[A:A+H],mark[A+H:]
        a=arms(x,np.r_[0,0,y],np.r_[0,0,z])
        rows.append(np.concatenate([a[A:A+2],a[A+L:A+L+2]],axis=0))
    return np.concatenate(rows,axis=0)%P


def core_matrix(marks):
    rows=[]
    for mark in marks:
        x,y,z=mark[:A],mark[A:A+H],mark[A+H:]
        a=arms(x,np.r_[0,0,y],np.r_[0,0,z])[:,B:]
        rows.append(np.concatenate([a[:A],a[A+2:A+L],a[A+L+2:]],axis=0))
    return np.concatenate(rows,axis=0)%P


def order(M,n):
    """HeadCorePackedCheck.order: dynamic swaps, trailing columns only."""
    M=M.copy()%P
    codes=np.arange(len(M),dtype=np.int64)
    for k in range(n):
        nz=np.flatnonzero(M[k:,k])
        if not len(nz):
            raise AssertionError(('zero pivot',k))
        u=k+int(nz[0]); M[[k,u]]=M[[u,k]]; codes[[k,u]]=codes[[u,k]]
        rows=np.flatnonzero(M[k+1:,k])+k+1
        M[rows,k:]=(M[k,k]*M[rows,k:]-M[rows,k,None]*M[k,k:])%P
    return codes,M


def identity_replay(M,n):
    """RectangularReplay1009.replay: no swaps after initial row permutation;
    clearBelow updates ALL columns, but only rows with nonzero pivot entry.
    Integer residues suffice because all final predicates are modulo 1009.
    """
    M=M.copy()%P
    for k in range(n):
        if not M[k,k]:
            raise AssertionError(('fixed-order zero pivot',k))
        rows=np.flatnonzero(M[k+1:,k])+k+1
        M[rows,:]=(M[k,k]*M[rows,:]-M[rows,k,None]*M[k,:])%P
    return M


def upper_ok(M):
    return bool(np.all(np.diag(M)!=0) and not np.tril(M,-1).any())


def digest(M):
    return hashlib.sha256(np.asarray(M,dtype='<i8').tobytes()).hexdigest()


def audit(old,candidate=None,certificate=None):
    source,base,marks=parse(old,OLD)
    if candidate:
        ns,nb,nm=parse(candidate,NEW)
        assert np.array_equal(base,nb) and np.array_equal(marks,nm)
        assert source.split('def data : Data := Id.run do')[0]==ns.split('/-- One original coefficient')[0]
    data=reindex(base)
    print('authenticated input',OLD,'candidate',NEW if candidate else 'not supplied')
    print('exact coefficients and decoded indices',data.size)
    M=local_matrix(data[0],marks)
    assert M.shape==(N,B+C)
    perm,dynamic=order(M,B)
    E=identity_replay(M[perm],B)
    assert np.array_equal(E,dynamic), 'order and identity replay differ modulo P'
    assert upper_ok(E[:B,:B]) and not E[B:,:B].any()
    R=E[B:,B:]
    S=np.concatenate([core_matrix(marks)]+[R*np.array([pow(11,b*int(w),P) for w in CW[B:]])[None,:]%P for b in range(Q)],axis=0)
    assert S.shape==(100+Q*(N-B),C)
    stack_order,stack_dynamic=order(S,C)
    picks=stack_order[:C]
    F=identity_replay(S[picks],C)
    assert upper_ok(F) and np.array_equal(F,stack_dynamic[:C])
    print('base localOK residue predicates',B,'nonzero pivots;', (N-B)*B,'zero residual-border entries')
    print('selected stack upperOK',C,'nonzero pivots;', C*(C-1)//2,'zero lower entries')
    print('base residue SHA256',digest(E))
    print('stack triangular residue SHA256',digest(F))
    print('selected core/residual rows',int(np.sum(picks<100)),int(np.sum(picks>=100)))
    if certificate:
        cert={'schema':'torus-base-replay-v1','input_blob':OLD,'candidate_blob':NEW if candidate else None,
              'prime':P,'base_order':perm.tolist(),'stack_pick':picks.tolist(),
              'base_replay_sha256':digest(E),'stack_replay_sha256':digest(F),
              'status':'external exact modular replay only; not Lean checked'}
        Path(certificate).write_text(json.dumps(cert,separators=(',',':'))+'\n')
    print('PASS: exact modular replay; no Lean verification')


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('old');p.add_argument('--candidate');p.add_argument('--certificate')
    x=p.parse_args();audit(x.old,x.candidate,x.certificate)
