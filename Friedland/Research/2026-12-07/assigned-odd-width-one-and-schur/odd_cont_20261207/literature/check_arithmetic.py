"""Exact arithmetic implications of the uniform auxiliary-arm lemma.

Only the 2/3-component sufficient menu is marked certified by this file.
An AOP child budget being nonnegative is not a geometric certificate.
"""
from pathlib import Path
from math import gcd
import json

HERE=Path(__file__).resolve().parent
def ceildiv(a,b):return (a+b-1)//b

def main():
    totals=dict(cases=0,perfect=0,first_three_numeric=0,
                first_three_multiple_numeric=0,two_three_menu=0,
                rank_multiple_first=0,perfect_first_split_blocked=0)
    per_axis=[]; witnesses={}
    for a in range(5,102,2):
        row=dict(a=a,cases=0,perfect=0,first_three_numeric=0,
                 first_three_multiple_numeric=0,two_three_menu=0,
                 rank_multiple_first=0,perfect_first_split_blocked=0)
        for m in range(a,2*a*a+1):
            D=a+2*m-2;r=ceildiv(a*m*m,D)
            J=2*m-2;L=m*m-r;sigma=r*D-a*m*m
            assert 0<=sigma<D and r*J-a*L==sigma and L>0
            q=ceildiv(L,J)
            first_min=ceildiv(3*L,J)
            first_max=r-ceildiv((a-3)*L,J)
            numerical=first_min<=first_max
            multiple=3*q<=first_max
            assert multiple==(3*(q*J-L)<=sigma)
            assert not multiple or numerical
            pair_need=ceildiv(2*L,J)
            menu=((a-3)//2)*pair_need+3*q<=r
            assert pair_need>=2 and 3*q<=r
            divisible=(r%a==0)
            if divisible:
                q0=r//a;h=m-2*q0;t=(a-3)//2
                assert 1<=h<=t
                A=h*h-(2*(t-h)+1)*q0
                assert A<=0 and a*A==-sigma
                assert menu
            perfect=(sigma==0)
            blocked=perfect and gcd(a,r)==1
            if perfect:
                # Exact numerical condition for every proper first-axis split.
                for b in range(1,a):
                    lo=ceildiv(b*L,J);hi=r-ceildiv((a-b)*L,J)
                    assert (lo<=hi)==((b*r)%a==0)
                assert not blocked or not numerical
            flags=dict(cases=True,perfect=perfect,first_three_numeric=numerical,
                       first_three_multiple_numeric=multiple,two_three_menu=menu,
                       rank_multiple_first=divisible,perfect_first_split_blocked=blocked)
            for key,value in flags.items():
                if value:totals[key]+=1;row[key]+=1
            for tag,condition in [('numeric_without_multiple',numerical and not multiple),
                                  ('multiple_without_menu',multiple and not menu),
                                  ('perfect_first_split_blocked',blocked),
                                  ('menu_not_divisible',menu and not divisible)]:
                if condition and tag not in witnesses:
                    witnesses[tag]=dict(a=a,m=m,r=r,J=J,L=L,sigma=sigma,
                                        three_interval=[first_min,first_max],q=q,pair_need=pair_need)
        per_axis.append(row)
    obstruction=[]
    for a in range(5,1002,2):
        d=a-2;v=(a*d-1)//2;m=d*v;r=v*v;D=a+2*m-2
        assert D==a*d*d and r*D==a*m*m and gcd(a,r)==1 and m>=a
        obstruction.append(dict(a=a,m=m,r=r))
    # Algebraic identity behind the exact auxiliary-arm corank.
    identity_cases=0
    for c in range(2,25):
        for h in range(1,16):
            for q in range(1,16):
                m=h+2*q;base=max(0,q*(2*h-c+2))
                for u in (base,base+h*h-1,base+h*h):
                    assert c*m*m-c*q*(c+2*m-2)-c*u==c*(h*h+q*(2*h-c+2)-u)
                    if q*(c+2*m-2)+u>=m*m:
                        assert u>=base
                    identity_cases+=1
    result=dict(scope='Odd a=5..101; a<=m<=2a^2. Numerical child gates are NOT geometric proofs.',
                totals=totals,examples=witnesses,per_axis=per_axis,
                obstruction_family_checks=len(obstruction),
                obstruction_first=obstruction[:4],identity_checks=identity_cases)
    (HERE/'arithmetic_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='per_axis'},indent=2))
    print('ALL_AUXILIARY_ARM_ARITHMETIC_CHECKS_PASS')

if __name__=='__main__':main()
