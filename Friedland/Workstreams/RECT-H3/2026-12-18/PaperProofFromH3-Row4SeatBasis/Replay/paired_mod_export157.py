#!/usr/bin/env python3
"""Exact finite-field audit of actual projected paired rows, NOT a Lean/GridSpan receipt.

All 15 receivers share the one matrix of physical middle factors. The row
coefficients are evaluated in the actual successor projection kernels.
Third slot placements are the checked receiver-specific tests from the replay.
Arithmetic uses signed 64-bit integers, and the largest unreduced dot product
is at most R*(p-1)^2 < 2**42 for the pinned pilot (R=593, p=65521).
"""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np

p = 65521

def rref(A):
    A = np.array(A, dtype=np.int64) % p
    piv = []
    dp = 1
    for j in range(A.shape[1]):
        i = len(piv)
        if i == A.shape[0]:
            break
        cand = np.flatnonzero(A[i:,j])
        if not len(cand):
            continue
        k = i + int(cand[0])
        if k != i:
            A[[i,k]] = A[[k,i]]
            dp = -dp % p
        d = int(A[i,j])
        dp = dp*d % p
        A[i,:] = A[i,:]*pow(d,-1,p) % p
        col = A[:,j].copy()
        col[i] = 0
        A = (A-col[:,None]*A[i,:]) % p
        piv.append(j)
    return A, piv, dp

def ker(A, charts, label):
    E, piv, _ = rref(A)
    n = A.shape[1]
    fs = [j for j in range(n) if j not in piv]
    Z = np.zeros((n,len(fs)),np.int64)
    Z[fs, range(len(fs))] = 1
    Z[piv,:] = -E[:len(piv),:][:,fs] % p
    if len(piv) != A.shape[0]:
        return Z, len(piv)
    _, rank, det = rref(A[:,piv])
    assert len(rank) == len(piv) and det
    Z = Z * det % p
    assert not (A@Z%p).any()
    # This is exactly the adjugate/determinant kernel frame of the
    # corresponding integer matrix chart after reduction.
    charts.append(dict(label=label,pivots=piv,det=det))
    return Z, len(piv)

def digest(matrix):
    return hashlib.sha256(np.asarray(matrix,dtype="<i8").tobytes()).hexdigest()

def test(receipt, seed, proof=None, seat=(0,0)):
    a,b,c,R = [receipt[x] for x in ("a","b","c","rank")]
    assert (a,b,c,R) == (15,66,118,593)
    assert R*(p-1)**2 < 2**42
    M = receipt["owner_counts"]
    d = receipt["degree"]
    starts = np.r_[0,np.cumsum(M)]
    # Literal Park–Miller sequence, fixed common data rather than NumPy RNG.
    def rnd():
        nonlocal seed
        seed = seed*48271 % 2147483647
        return seed % p
    Y = np.asarray([[rnd() for _ in range(b)] for _ in range(R)],dtype=np.int64)
    Yblock = [Y[starts[i]:starts[i+1]] for i in range(a)]
    Q = []
    charts = []
    for i in range(a):
        q, rank = ker(Yblock[i],charts,["receiver",i])
        if rank != M[i]:
            return None
        Q.append(q)
    W = []
    for i in range(a):
        proj = Yblock[i]@Q[(i+1)%a]%p
        w, rank = ker(proj.T,charts,["successor",i])
        if rank != b-M[(i+1)%a] or w.shape[1] != d[i]:
            return None
        W.append(w)
    count_pivot = 0
    combo = {}
    for i, (k,q,mask) in enumerate(receipt["data"]):
        fixed = W[i]
        # Core and plain core unit extracts use exactly these d coordinates.
        for first, n in ((0,k),(k+q,M[i]-k-q)):
            for v in range(first,first+n):
                chosen = [u for u in range(first,first+n) if u != v][:d[i]]
                if len(chosen) != d[i] or len(rref(fixed[chosen])[1]) != d[i]:
                    return None
                count_pivot += 1
        for j in range(q):
            # One actual pivot basis for this tail: all earlier tails and
            # enough core coordinates. The free remainder spans the same
            # kernel of the earlier evaluations, not a new chosen product.
            chosen = list(range(k,k+j))+list(range(d[i]-j))
            assert len(chosen) == d[i]
            if len(rref(fixed[chosen])[1]) != d[i]:
                return None
            count_pivot += 1
            T, rk = ker(fixed[k:k+j],charts,["tail",i,j])
            if rk != j:
                return None
            basis = fixed[:k]@T%p
            if len(rref(basis)[1]) != d[i]-j:
                return None
            combo[int(starts[i])+k+j] = basis.T@Yblock[i][:k]%p
    out = []
    for r in receipt["receivers"]:
        i, cap = r["g"],r["K"]
        for slot_id, slot in enumerate(r["slots"]):
            actual = []
            for t in slot["tickets"]:
                actual.append(Y[t["eval"]])
                actual.extend(Y[t["pure"]])
                if t["combination"] is not None:
                    actual.extend(combo[t["eval"]])
            actual.extend(Y[slot["completion"]])
            B = np.asarray(actual,dtype=np.int64)@Q[i]%p
            assert B.shape == (cap,cap)
            _, piv, dt = rref(B)
            if len(piv) != cap:
                return None
            if proof is not None and (i,slot_id)==seat:
                # The certificate can verify this candidate by a product,
                # without running search or recomputing its inverse in Lean.
                Mi = np.c_[B, np.identity(cap,dtype=np.int64)]
                E,pv,_ = rref(Mi)
                assert pv == list(range(cap)) and np.array_equal(E[:,:cap],np.identity(cap,dtype=np.int64))
                B_inv=E[:,cap:]
                assert np.array_equal(B@B_inv%p,np.identity(cap,dtype=np.int64))
                proof.update(dict(receiver=i,seat=slot_id,prime=p, matrix=B.tolist(),
                    right_inverse=B_inv.tolist(), raw_rank=cap, determinant=dt,
                    roster=slot, middle_sha256=digest(Y)))
            out.append(dict(receiver=i,seat=slot_id,rank=cap,det=dt,sha256=digest(B)))
    return dict(prime=p,actual_middle_sha256=digest(Y),owner_and_successor_kernel_checks=2*a,
                required_kernel_pivot_checks=count_pivot,kernel_charts=charts,seat_matrices=out)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("receipt")
    ap.add_argument("--seeds",type=int,default=16)
    args=ap.parse_args()
    data=Path(args.receipt).read_bytes()
    receipt=json.loads(data)
    for seed in range(1,args.seeds+1):
        success=test(receipt,seed)
        if success:
            print(json.dumps(dict(seed=seed,receipt_sha256=hashlib.sha256(data).hexdigest(),**success),separators=(",",":")))
            return
    raise SystemExit("no full-rank seed within budget")
if __name__=="__main__":
    main()
