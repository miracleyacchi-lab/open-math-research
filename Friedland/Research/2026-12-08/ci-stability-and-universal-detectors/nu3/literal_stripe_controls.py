"""Reconstruct finite original nu3 radial/mixed stripe systems exactly.

Finite modular minors control transcription and actual correction terms.
They are not a proof of the uniform large-a theorem. Source basis changes
and first-reserve normalization are retained in the literal equations.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys
sys.dont_write_bytecode=True
import numpy as np
import sympy as S

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]/'linear-surplus-and-attainable-kernel-jets/nu3/experiment_pair_gadget.py'
spec=importlib.util.spec_from_file_location('frozen_modular_linear_algebra',BASE)
mod=importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
P=mod.P
rref,rank,kernel=mod.rref,mod.rank,mod.kernel


def full_case(a,g,z,extra_kind,seed):
    rng=np.random.default_rng(seed)
    s=(a-1)//2;h=s+1;rho=s-1
    eps=0 if (3*a+g)%8==0 else 4
    n=a-eps;u=(3*n+g)//8
    cells=[(0,b,0) for b in range(rho)]
    extra=g-z-rho
    if extra_kind=='long':
        cells.extend((0,b,1) for b in range(extra))
    else:
        cells.extend((i+1,0,0) for i in range(extra))
    assert len(cells)==g-z
    cells.extend((0,rho+e,0) for e in range(z))
    ell=max(i for i,b,c in cells)+1
    t=np.arange(1,a+1,dtype=np.int64)
    U=np.zeros((a,ell),dtype=np.int64)
    for j in range(ell):
        U[:n,j]=[pow(int(v),3*j,P) for v in t[:n]]
    ann=kernel(U[:n].T)
    ann_exact=S.Matrix.hstack(*S.Matrix(U[:n].T.tolist()).nullspace())
    assert S.Matrix(U[:n].T.tolist())*ann_exact==S.zeros(ell,ann_exact.cols)
    ann_mod=np.asarray([[int(v.p)*pow(int(v.q),-1,P)%P for v in row]
                        for row in ann_exact.tolist()],dtype=np.int64)
    assert np.array_equal(ann,ann_mod)
    x_coeff=rng.integers(0,P,(u,ann.shape[1]),dtype=np.int64)
    X0=x_coeff@ann.T%P
    assert rank(X0)==u and not np.any(X0@U[:n]%P)
    paired=np.zeros((u,a),dtype=np.int64);paired[:,:n]=X0
    X=np.repeat(paired,2,axis=0)
    tags=[0,1]*u
    if eps:
        pad=np.zeros((3,a),dtype=np.int64)
        pad[0,n:]=1;pad[1,n:n+2]=1;pad[2,n+2:]=1
        X=np.vstack((X,pad));tags.extend([0,1,1])
    k=X.shape[0]
    assert 4*k==3*a+g and not np.any(X@U%P)
    ym=np.zeros((k,h),dtype=np.int64)
    for j,e in enumerate(tags):ym[j,rho+e]=1
    zm=ym.copy()
    MB=rng.integers(0,P,(rho,rho),dtype=np.int64)
    MC=rng.integers(0,P,(rho,rho),dtype=np.int64)
    assert rank(MB)==rank(MC)==rho
    Y=np.zeros((a,h),dtype=np.int64);Z=np.zeros((a,h),dtype=np.int64)
    Y[:,:rho]=np.array([[pow(int(v),s+1+j,P) for j in range(rho)] for v in t],dtype=np.int64)@MB%P
    Z[:,:rho]=np.array([[pow(int(v),3+j,P) for j in range(rho)] for v in t],dtype=np.int64)@MC%P
    Y[:,rho]=[pow(int(v),3,P) for v in t]
    Y[:,rho+1]=[pow(int(v),2,P) for v in t]
    Z[:,rho]=t
    Z[:,rho+1]=[pow(int(v),s+2,P) for v in t]
    forcing=[(U[:,i],b,c) for i,b,c in cells]
    H=np.zeros((4*k,3*a),dtype=np.int64)
    B=np.zeros((4*k,g),dtype=np.int64)
    gv=np.zeros((a,g),dtype=np.int64)
    correction_nonzero=0
    radial_ranks=[]
    for i in range(a):
        rows=[];rhs=[]
        for j in range(a):
            if i==j:continue
            dy=(Y[j]-Y[i])%P;dz=(Z[j]-Z[i])%P
            dt=int(t[j]-t[i])%P;ds=int(t[j]**2-t[i]**2)%P
            rows.append(list(dt*dz%P)+list(ds*dy%P)+[dt*ds%P])
            rhs.append([(-int(alpha[i])*int(dy[b])*int(dz[c]))%P for alpha,b,c in forcing])
        raw=np.asarray(rows,dtype=np.int64)
        augmented=np.column_stack((raw,np.asarray(rhs,dtype=np.int64)))
        rr,piv=rref(augmented,2*h+1)
        assert len(piv)==a-1
        radial_ranks.append(len(piv))
        free=[j for j in range(2*h+1) if j not in piv]
        K=np.zeros((2*h+1,3),dtype=np.int64)
        K[free,np.arange(3)]=1
        K[piv]=-rr[:len(piv),free]%P
        particular=np.zeros((2*h+1,g),dtype=np.int64)
        particular[piv]=rr[:len(piv),2*h+1:]
        relation=np.zeros(2*h+1,dtype=np.int64)
        relation[rho]=1;relation[rho+1]=pow(int(t[i]),s+1,P)
        relation[h+rho]=-pow(int(t[i]),3,P)%P
        relation[h+rho+1]=-pow(int(t[i]),2,P)%P
        assert not np.any(relation@K%P)
        gv[i]=-relation@particular%P
        mix=np.zeros((4*k,2*h+1),dtype=np.int64)
        corr=np.zeros((4*k,g),dtype=np.int64)
        for mu in range(k):
            x=int(X[mu,i])
            mix[4*mu,:h]=x*zm[mu]%P
            mix[4*mu+1,:h]=x*int(t[i])*zm[mu]%P
            mix[4*mu+2,h:2*h]=x*ym[mu]%P
            mix[4*mu+3,h:2*h]=x*int(t[i])**2*ym[mu]%P
            for j,(alpha,b,c) in enumerate(forcing):
                corr[4*mu+1,j]=x*int(alpha[i])*int(Y[i,b])*int(zm[mu,c])%P
                corr[4*mu+3,j]=x*int(alpha[i])*int(ym[mu,b])*int(Z[i,c])%P
        correction_nonzero+=int(np.count_nonzero(corr))
        H[:,3*i:3*i+3]=mix@K%P
        B=(B+mix@particular+corr)%P
    h_rank=rank(H);aug_rank=rank(np.column_stack((H,B)))
    g_rank=rank(gv[:n,:g-z])
    assert h_rank==3*a
    assert aug_rank==3*a+g,(a,g,aug_rank)
    assert g_rank==g-z
    assert correction_nonzero>0
    data={'a':a,'gamma':g,'z':z,'epsilon':eps,'n':n,'u':u,'ell':ell,
          'prime':P,'seed':seed,'nodes':t.tolist(),'X':X.tolist(),
          'Y_mod_prime':Y.tolist(),'Z_mod_prime':Z.tolist(),'U':U.tolist(),'cells':cells,
          'reserved_B_basis':MB.tolist(),'reserved_C_basis':MC.tolist(),
          'first_row_coefficients_in_rational_annihilator_basis':x_coeff.tolist(),
          'rational_lift':'Use the SymPy rational nullspace basis of U_main.T, in its deterministic free-column order; multiply its transpose by the recorded first-row coefficients. Evaluate the displayed monomial tail bases before reduction modulo the prime.'}
    serialized=json.dumps(data,sort_keys=True,separators=(',',':')).encode()
    (HERE/f'LITERAL_FACTORS_A{a}_G{g}.json').write_bytes(serialized+b'\n')
    return {'a':a,'gamma':g,'special_cells':z,'epsilon':eps,'first_levels':ell,
            'homogeneous_rank':h_rank,'augmented_rank':aug_rank,
            'actual_reserved_radial_rank':g_rank,
            'nonzero_actual_core_tail_corrections':correction_nonzero,
            'all_radial_ranks':sorted(set(radial_ranks)),
            'seed':seed,'factor_data_sha256':hashlib.sha256(serialized).hexdigest()}

cases=[(23,11,1,'long',202612081),(27,15,2,'long',202612082),
       (31,15,1,'long',202612083),(35,19,2,'first',202612084)]
records=[full_case(*args) for args in cases]
report={'status':'PASS','prime':P,'literal_cases':records,
        'scope':'These smaller dimensions control the exact actual equations, arbitrary reserved bases, nonzero stripe corrections, independent first levels and optional padding. They do not prove the large-dimension incidence inequalities or extend the stated universal theorem to these dimensions.',
        'characteristic_zero_meaning':'The first rows are lifted through the exact rational annihilator of the integer first covectors, and this basis agrees with its modular reduction. Long tails are the unreduced integer monomial-basis evaluations. All rational denominators and elimination pivots are nonzero modulo the prime. Thus X alpha=0 holds over Q as well as the finite field, and nonzero modular minors lift to nonzero rational minors for the same actual-factor recipe.',
        'utility_source':str(BASE.relative_to(HERE.parents[4])),
        'utility_sha256':hashlib.sha256(BASE.read_bytes()).hexdigest(),
        'proof_sha256':hashlib.sha256((HERE/'FULL_PAIRED_NU3_CAP.md').read_bytes()).hexdigest()}
(HERE/'LITERAL_STRIPE_CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
