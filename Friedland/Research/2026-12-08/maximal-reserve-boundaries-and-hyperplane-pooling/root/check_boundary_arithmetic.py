#!/usr/bin/env python3
"""Exact checks of the new boundary arithmetic; no geometric inference from scans."""
import json
from pathlib import Path

def data(a):
    assert a>=9 and a%2
    s=(a-1)//2; rho=s-1; j=s%4; gamma=rho+j; k=(3*s+j)//4
    m0=a*a+1-j; q0=(m0-s)//2; r0=a*q0+k
    C=a*(a-2)**2; D0=a+2*m0-2
    sigma=r0*D0-a*m0*m0
    delta=D0-sigma
    bridge=delta-m0-2*k+2
    assert 4*k-a==gamma
    assert q0==a*(s+1)-2*k
    assert sigma==a*(k-1)+j*q0
    assert 8*sigma==(3+4*j)*a*a-11*a+6*j-4*j*j
    assert 8*delta==(13-4*j)*a*a+19*a+4*j*j-22*j
    assert 8*bridge==(5-4*j)*a*a+13*a+4*j*j-18*j+14
    assert 0<=sigma<D0
    assert r0==(a*m0*m0+D0-1)//D0
    assert k<=a-rho
    assert q0>s*s
    assert r0>=s*(m0-s//2)
    assert (bridge>0)==(j<=1)
    if gamma<=4:
        assert a==9 and gamma==3
        bmax=(bridge-1)//(gamma-2)
        assert bmax==66 and m0+2*bmax+1==215
        for m in [82,83,214,215,216,217,218,1000002,1000003]:
            D=a+2*m-2; actual=(a*m*m+D-1)//D
            if m%2==0:
                assert actual==a*((m-s)//2)+k
            elif m<=215:
                assert actual==a*((m-1-s)//2)+k+s+1
            else:
                assert actual==a*((m-5)//2)+7 and (m-5)//2>=106
        return {'a':a,'s':s,'rho':rho,'j':j,'gamma':gamma,'k':k,'m0':m0,'r0':r0,'sigma0':sigma,'direct_last':None,'direct_widths':'unbounded','bridge_last':215,'consecutive_last':215,'combined_tail_start':82,'prior_stronger_all_widths':9}
    lmax=(delta-1)//(gamma-4)
    mlast=m0+2*lmax
    for l in sorted({0,1,lmax//2,lmax,lmax+1}):
        m=m0+2*l; r=r0+a*l; D=a+2*m-2
        actual=(a*m*m+D-1)//D
        assert (r==actual)==(l<=lmax)
        assert r>=actual
        assert gamma*D-C==4*(r*D-a*m*m)
    bmax=(bridge-1)//(gamma-2) if bridge>0 else -1
    if bmax>=0:
        assert bmax<=lmax
        for l in sorted({0,bmax//2,bmax,bmax+1}):
            m=m0+2*l+1; r=r0+a*l+s+1; D=a+2*m-2
            assert (r==(a*m*m+D-1)//D)==(l<=bmax)
    return {'a':a,'s':s,'rho':rho,'j':j,'gamma':gamma,'k':k,'m0':m0,'r0':r0,'sigma0':sigma,'direct_last':mlast,'direct_widths':lmax+1,'bridge_last':m0+2*bmax+1 if bmax>=0 else None,'consecutive_last':m0+2*bmax+1 if bmax>=0 else None}

if __name__=='__main__':
    dimensions=list(range(9,1002,2))+[10001,10003,10005,10007,1000001,1000003,1000005,1000007]
    rows=[data(a) for a in dimensions]
    chosen=[x for x in rows if x['a'] in {33,35,37,39,65,67,69,71,101,103,10001,10003,10005,10007}]
    out={'status':'PASS','field':'integer arithmetic','dimension_count':len(rows),'dimensions':dimensions,'selected':chosen,'notes':['Endpoints checked before and after critical-count switches.','No claim of geometric proof from finite checks.','Boundary geometric theorem supplies all rho-plane detectors separately.']}
    dest=Path(__file__).with_name('BOUNDARY_ARITHMETIC_CHECKS.json')
    dest.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'status':'PASS','dimension_count':len(rows),'selected':chosen},indent=2))
