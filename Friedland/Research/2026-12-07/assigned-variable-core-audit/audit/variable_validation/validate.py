"""Exact tests of arbitrary-core, independently routed scalar quotas.

All actual slopes lie on the same epsilon curve used for the formal limit.
The unchanged generic-overmarked block solver is copied under deps/.
Literal factors are additionally checked by independent full-Jacobian C++.
"""
from pathlib import Path
import argparse, contextlib, hashlib, json, os, subprocess, sys, time
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'deps'))
import verify as old
from variable_core import parameters,quota_cap,plans

CASES=[
    dict(s=5,m=12,h=4,q2=2,q3=0,Z=[1]*5,X=[[2]*5,[2]*5],Y=[[0]*5,[0]*5]),
    dict(s=6,m=15,h=5,q2=1,q3=1,Z=[2,2,1,1,1,1],
         X=[[1,1,2,2,0,0],[1,1,0,0,2,2]],Y=[[1,1,1,1,2,2],[1,1,2,2,1,1]]),
    dict(s=10,m=20,h=8,q2=3,q3=0,Z=[2]*8+[1]*2,
         X=[[5]*8+[7]*2,[5]*8+[7]*2],Y=[[0]*10,[0]*10]),
]

def prime_divisors(n):
    out=[];q=2
    while q*q<=n:
        if n%q==0:
            out.append(q)
            while n%q==0:n//=q
        q+=1
    if n>1:out.append(n)
    return out

def primitive_root(p):
    divisors=prime_divisors(p-1)
    for g in range(2,p):
        if all(pow(g,(p-1)//q,p)!=1 for q in divisors):
            assert pow(g,p-1,p)==1
            return g
    raise AssertionError('primitive root not found')

def captured_block(*args):
    accepted=[];previous=sys.getprofile()
    def profile(frame,event,result):
        if event=='return' and frame.f_code is old.block.__code__ and result is not None:
            accepted.append({name:np.array(frame.f_locals[name],copy=True) for name in ('P','ZH','U','V')})
    sys.setprofile(profile)
    try:
        result=old.block(*args)
    finally:
        sys.setprofile(previous)
    assert len(accepted)==1
    return result,accepted[0]

def write_factors(path,P,blocks,Y,Z,lam,amp,p):
    a=2*P.s;factors=[];offset=0
    for block in blocks:
        B=block['P'].shape[1]
        for i in range(P.s):
            for t in range(B):
                x=np.zeros(a,np.int64);x[2*i]=1;x[2*i+1]=block['tau'][i,t]
                y=np.zeros(P.m,np.int64);z=np.zeros(P.m,np.int64)
                y[offset:offset+B]=block['P'][i,:,t]
                z[offset:offset+B]=block['ZH'][i,:,t]
                y[P.W:]=block['U'][i,t];z[P.W:]=block['V'][i,t]
                factors.append((x,y,z))
        offset+=B
    assert offset==P.W
    for l in range(P.k):
        x=np.zeros(a,np.int64);x[::2]=amp[:,l];x[1::2]=amp[:,l]*lam[:,l]%p
        y=np.zeros(P.m,np.int64);z=np.zeros(P.m,np.int64)
        y[P.W:]=Y[l];z[P.W:]=Z[l]
        factors.append((x,y,z))
    assert len(factors)==P.r
    assert all(np.all((0<=v)&(v<p)) for triple in factors for v in triple)
    assert p<=2*a*P.m*P.m+1
    text=f'{a} {P.m} {P.r} {p}\n'+''.join(' '.join(map(str,np.concatenate(triple)))+'\n' for triple in factors)
    path.write_text(text)
    return hashlib.sha256(text.encode()).hexdigest()

def evaluate(case,p,literal):
    P=parameters(case['s'],case['m'],case['h'])
    cap,residuals=quota_cap(P,case['q2'],case['q3'],case['Z'],case['X'],case['Y'])
    assert cap==0 and sum(case['Z'])==P.k and P.k>=P.s and P.k>P.h
    schedule=plans(P,case['q2'],case['q3'],case['X'],case['Y'])
    assert all(active for _,_,_,active in schedule)
    tag=f'variable_{2*P.s}_{P.m}_h{P.h}_{p}'
    eps=primitive_root(p)
    bc,core_owner=old.intervals(case['Z'],P.k)
    ex=bc[:,None]-2*np.arange(P.s)[:,None]*np.arange(P.k)[None,:]
    C=-int(ex.min());ex=ex+C
    assert int(ex.min())>=0
    amp=np.array([[pow(eps,int(v),p) for v in row] for row in ex],dtype=np.int64)
    rng=np.random.default_rng(202612070000+p+1000*P.s+10*P.m+P.h)
    failed=[]
    for trial in range(5):
        Y,Z,N=old.marks(P.h,P.k,p,rng)
        assert N.shape==(P.h*P.h,P.Q)
        lam=np.stack([rng.choice(np.arange(3,p),P.k,replace=False) for _ in range(P.s)])
        used=[set() for _ in range(P.s)]
        limits=[[] for _ in range(P.s)];actual=[];blocks=[];rate_records=[];strip_retries=0
        for block_index,(B,theta,counts,active) in enumerate(schedule):
            bb,owner=old.intervals(counts,P.k)
            qbase=bc-bb
            D=int(ex.max())+1-int(qbase.min())
            for bump in range(p-1):
                qexp=qbase+D+bump
                assert int(qexp.min())>int(ex.max())
                tau=np.array([[(theta+1+pow(eps,int(qexp[i]),p)*kap)%p for kap in range(1,B+1)] for i in range(P.s)],dtype=np.int64)
                if all(not (set(tau[i].tolist())&used[i]) and len(set(tau[i].tolist()))==B for i in range(P.s)):
                    D+=bump
                    break
            else:raise AssertionError('could not separate actual slopes')
            for l,i in enumerate(owner):
                exponent=int(ex[i,l]-qexp[i])
                assert exponent<0
                assert all(exponent<int(ex[j,l]-qexp[j]) for j in range(P.s) if i!=j)
            for i in range(P.s):
                labels=[l for l,o in enumerate(owner) if o==i]
                assert len(labels)==counts[i]<=P.L
                if labels:
                    assert old.rank(Y[labels],p)==len(labels) and old.rank(Z[labels],p)==len(labels)
                used[i].update(tau[i].tolist())
            (L,A,M,retry),captured=captured_block(P.s,P.h,P.k,B,p,rng,Y,Z,N,owner,theta,tau,lam,amp,active)
            strip_retries+=retry;captured['tau']=tau.copy();blocks.append(captured)
            for i in range(P.s):
                limits[i].append(L[i])
                row=np.zeros((len(A[i]),2*P.s*P.Q),np.int64)
                row[:,2*i*P.Q:2*(i+1)*P.Q]=A[i]
                actual.append(row)
            actual.append(np.concatenate(M,axis=1))
            rate_records.append(dict(block=block_index,width=B,theta=theta+1,counts=list(map(int,counts)),owner=list(map(int,owner)),intercepts=bb.tolist(),D=D,q=qexp.tolist(),tau=tau.tolist()))
        assert all(len(v)==P.W for v in used)
        for l,i in enumerate(core_owner):
            assert all(ex[i,l]<ex[j,l] for j in range(P.s) if i!=j)
            arm=old.arm(Y,Z,N,l,p)
            limits[i].append(np.c_[(2-lam[i,l])*arm,(lam[i,l]-1)*arm]%p)
            actual.append(np.concatenate([amp[j,l]*np.c_[(2-lam[j,l])*arm,(lam[j,l]-1)*arm]%p for j in range(P.s)],axis=1))
        limit_ranks=[old.rank(np.concatenate(rows),p) for rows in limits]
        limit_coranks=[2*P.Q-r for r in limit_ranks]
        matrix=np.concatenate(actual)
        actual_rank=old.rank(matrix,p)
        actual_corank=2*P.s*P.Q-actual_rank
        summary=dict(tag=tag,p=p,epsilon=eps,parameters=P.__dict__,cap=cap,residuals=residuals,
                     limit_ranks=limit_ranks,limit_coranks=limit_coranks,actual_shape=list(matrix.shape),actual_rank=actual_rank,actual_corank=actual_corank,strip_retries=strip_retries,trial=trial)
        print('CURVE_CHECK',json.dumps(summary),flush=True)
        if sum(limit_coranks)>cap or actual_corank>cap:
            failed.append(summary)
            print('RANK_FAILURE_RETRY',json.dumps(summary),flush=True)
            continue
        factor_path=HERE/(tag+'.txt')
        summary['factor_file']=factor_path.name
        summary['factor_sha256']=write_factors(factor_path,P,blocks,Y,Z,lam,amp,p)
        curve=dict(case=case,prime=p,epsilon=eps,core_intercepts=bc.tolist(),C=C,powers=ex.tolist(),lambda_values=lam.tolist(),core_owner=list(map(int,core_owner)),blocks=rate_records)
        curve_path=HERE/(tag+'_curve.json');curve_path.write_text(json.dumps(curve,indent=2)+'\n')
        started=time.monotonic()
        direct=subprocess.run([str(literal),str(factor_path)],text=True,capture_output=True)
        summary['literal_elapsed_seconds']=round(time.monotonic()-started,4)
        summary['literal_exit_code']=direct.returncode
        summary['literal_stdout']=direct.stdout;summary['literal_stderr']=direct.stderr
        summary['rank_failure_retries']=failed
        (HERE/(tag+'_literal.log')).write_text(direct.stdout+direct.stderr)
        (HERE/(tag+'_result.json')).write_text(json.dumps(summary,indent=2)+'\n')
        print('LITERAL',direct.stdout.strip(),flush=True)
        assert direct.returncode==0,(summary,direct.stderr)
        return summary
    raise AssertionError(('no rank witness',tag,failed))

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--literal-exe',type=Path)
    args=parser.parse_args()
    literal=args.literal_exe
    if literal is None:
        literal=HERE/'literal_jacobian'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'deps/literal_jacobian.cpp'),'-o',str(literal)],check=True)
    literal=literal.resolve()
    results=[]
    for p in (1009,1013):
        for case in CASES:
            tag=f'variable_{2*case["s"]}_{case["m"]}_h{case["h"]}_{p}'
            with (HERE/(tag+'_compressed.log')).open('w') as stream,contextlib.redirect_stdout(stream):
                result=evaluate(case,p,literal)
            results.append(result)
            print(json.dumps({key:result[key] for key in ('tag','limit_coranks','actual_corank','literal_exit_code','strip_retries','trial')}),flush=True)
            (HERE/'results.json').write_text(json.dumps(results,indent=2)+'\n')
    print('ALL_ARBITRARY_CORE_ONE_EPS_6_LIMITS_6_ACTUAL_6_LITERAL_PASS',flush=True)

if __name__=='__main__':main()
