#!/usr/bin/env python3
"""Exact arithmetic regression checks; these are not proofs of uniqueness."""
from math import gcd
from itertools import combinations

def seq(q, N):
    t=[0,1]; L=[0,1]; C=[2,q-2]
    for k in range(1,N):
        t.append((q-2)*t[-1]-t[-2]+1)
        L.append((q-2)*L[-1]-L[-2])
        C.append((q-2)*C[-1]-C[-2])
    return t,L,C

def prime(n):
    return n>=2 and all(n%d for d in range(2,int(n**.5)+1))

def leg(a,l):
    z=pow(a%l,(l-1)//2,l)
    return -1 if z==l-1 else z

def period(q,M):
    x,y=0,1%M
    for k in range(1,M*M+1):
        x,y=y,((q-2)*y-x+1)%M
        if (x,y)==(0,1%M): return k
    raise AssertionError('not periodic')

def main():
    identities=0; local_checks=0; rejected=0; mod4=0; obstruction=0
    for q in range(4,101):
        t,L,C=seq(q,81)
        for i,j in combinations(range(0,41),2):
            d=j-i; s=i+j+1; r=d//2; m=s//2
            A=lambda k:L[k]+L[k+1]
            B=lambda k:L[k+1]-L[k]
            if d%2==0:
                diff=L[r]*A(m); zsum=C[r]*B(m)
            else:
                diff=A(r)*L[m]; zsum=B(r)*C[m]
            S=q*L[r]**2 if d%2==0 else A(r)**2
            E=S*(S-1)//q
            J=q*(q+4)-16*(S-1)
            assert (q-4)*S==C[d]-2 and q*E==S*(S-1)
            assert t[j]-t[i]==diff
            assert (q-4)*(t[j]+t[i])+2==zsum
            assert q*(zsum**2)==(C[d]+2)*(C[s]+2)
            assert t[i]**2+t[j]**2-C[d]*t[i]*t[j]-S*(t[i]+t[j])+E==0
            assert (q*(2*t[j]*(2*t[j]-1)-2*t[i]*(2*t[i]-1)))==2*q*diff*(2*(t[i]+t[j])-1)
            identities+=1
            for ell in (3,5,7,11,13,17,19,23,29,31,37,41,43):
                if q%ell==0: continue
                x,y=t[i]%ell,t[j]%ell
                collision=(x*(2*x-1)-y*(2*y-1))%ell==0
                if q%ell==4%ell:
                    assert collision == ((d*s)%ell==0 or (d*d+s*s-3)%ell==0)
                    mod4+=1
                    continue
                same=(C[d]-2)%ell==0 or (C[s]-2)%ell==0
                comp=(2*zsum-q)%ell==0
                assert collision==(same or comp)
                if comp:
                    assert (C[d]+2)%ell and (C[s]+2)%ell
                    if S%ell and (C[d]+2)%ell:
                        assert leg(J,ell)!=-1
                if leg(q,ell)==-1 and leg(J,ell)==-1:
                    group=ell-leg(q*(q-4),ell)
                    even=d if d%2==0 else s
                    # maximal two-part of the group order must divide even index.
                    two=group & -group
                    if even%two:
                        assert not collision
                        rejected+=1
                local_checks+=1
    for q in range(4,20):
        for M in range(2,41):
            L=period(q,M)
            for d in range(1,16,2):
                i=L*(d+3)-(d+1)//2
                x,y=0,1%M
                vals=[]
                for k in range((i+d)%L+L+1):
                    vals.append(x)
                    x,y=y,((q-2)*y-x+1)%M
                assert vals[i%L]==vals[(i+d)%L]
                obstruction+=1
    print(f'integer_identity_cases={identities}\nlocal_cases_nonzero_discriminant={local_checks}\nlocal_cases_q_equals_4={mod4}\ncertified_local_exclusions={rejected}\nodd_gap_period_checks={obstruction}\nPASS')
if __name__=='__main__':main()

if __name__=='__main__':
    count=0
    for q in range(4,81):
        t,L,C=seq(q,40)
        def T(k): return L[k//2] if k%2==0 else L[k//2]+L[k//2+1]
        for i,j in combinations(range(1,31),2):
            D=1
            for a in [i,i+1]:
                for b in [j,j+1]: D*=T(gcd(a,b))
            G=gcd(t[i],t[j])
            assert G%D==0
            extra=G//D
            bad=2*q*(q-4)
            while extra>1:
                d=gcd(extra,bad)
                assert d>1,(q,i,j,G,D,extra)
                extra//=d
            count+=1
    print('cyclotomic_gcd_cases='+str(count),'PASS')
