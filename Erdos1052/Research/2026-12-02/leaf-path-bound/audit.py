"""Exact rational checks for leaf-path upper envelopes. Not an H2 solver."""
from fractions import Fraction as F
from math import prod, isqrt
import json

def A(p): return 1+F(1,7*(p-1))
def kap(p): return F(p+1,p-1)
def r(p): return F(p+1,p)
# Tail for mixed leaves h>=1,t>=1,h+t odd; includes composite candidates.
def smooth_tail(B):
    t=1; S=F(0)
    while 2*5**t<=B+1:
        h=1 if t%2==0 else 2
        while 2**h*5**t<=B+1: h+=2
        S+=F(8,3*2**h*5**t)
        t+=1
    for k in (t,t+1):
        h=1 if k%2==0 else 2
        S+=F(8,3*2**h*5**k)*F(25,24)
    return S

def independent_tail(B):
    # Sum first over t, then h; geometric tail of both h parities.
    h=1;S=F(0)
    while 2**h*5<=B+1:
        t=1 if h%2==0 else 2
        while 2**h*5**t<=B+1:t+=2
        S+=F(2,2**h*5**t)*F(25,24)
        h+=1
    for k in (h,h+1):
        t=1 if k%2==0 else 2
        S+=F(2,2**k*5**t)*F(25,24)*F(4,3)
    return S

def R(a,e=41): return F(2,1)/(1+F(1,2**a))/(1+F(1,5**e))

def main():
    # Finite algebra sanity checks; the polynomial identity proves all p.
    for p in range(3,10003):
        assert A(p)-r(8*p-1)*A(8*p-1)==F(3*(9*p-2),7*(p-1)*(4*p-1)*(8*p-1))
        assert kap(14*p-1)<A(p)
    for n,x,y in [(55,5,11),(25,5,5),(247,13,19),(121,11,11),(973,7,139),(511,7,73),(2047,23,89),(295,5,59),(145,5,29),(583,11,53),(49,7,7)]: assert n==x*y and x>1 and y>1
    # In case 7 no next 13: coarse branching bound 97. Internal mixed >=139.
    C7=max(r(7)*kap(97),r(7)*r(13)*kap(181),r(7)*r(13)*r(103)*A(103))
    C31=max(r(31)*kap(433),r(31)*r(61)*kap(853),r(31)*r(61)*r(487)*kap(3895))
    C19=max(r(19)*kap(151),r(19)*r(37)*kap(517),r(19)*r(37)*r(73)*kap(1021))
    assert C7==F(45760,36771) and C31==F(2048,1947) and C19==F(56,51)
    U=C7*C31*kap(127)*F(3072,3071)
    assert U==F(558345748480,419737545297)
    C3=max(F(4,3),F(16,11),F(16,11)*kap(109),F(64,43)*A(43))
    assert C3==F(9440,6321)
    assert U*C3<R(8)
    assert kap(79)<C19
    B=100000
    S=smooth_tail(B)
    assert S==independent_tail(B) and 0<S<1
    for x in [5,19,49,79,100,1000,10000,100000,1000000]: assert smooth_tail(x)==independent_tail(x)
    # e odd: 3 source root. e=4 mod8: fixed 313->157->79; 3 root or beta high source root.
    K=F(2**21+2,2**21+1)
    Uodd=F(4,3)*U*C19/(1-S)
    Ufour=F(320,313)*F(4,3)*U*C19*K/(1-S)
    assert Uodd<R(6) and Ufour<R(8)
    # The relaxed small-beta example limits any approach using only these local forest rules.
    P=[3,11,43,7,13,103,31,61,487,127,8191,79,157,313]
    def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
    supplied=[]; leaves=[]
    for p in P:
        assert prime(p)
        z=p+1
        for q in (2,5):
            while z%q==0:z//=q
        if z==1:leaves.append(p)
        for q in P:
            if z%q==0: supplied.append(q); z//=q
        assert z==1
    assert len(supplied)==len(set(supplied))
    assert set(leaves)=={3,7,31,127,8191,79}
    witness=prod(r(p) for p in P)
    assert witness>2
    out={'status':'LEAF_PATH_RATIONAL_CHECKS_ACCEPTED','C7':str(C7),'C31':str(C31),'C19':str(C19),'U_pure_paths':str(U),'C3':str(C3),'all_pure_leaves_upper':str(U*C3),'B':B,'S_mixed_tail':str(S),'odd_e_upper':str(Uodd),'e4_high_binary_upper':str(Ufour),'odd_e_a_cap':5,'e4_high_binary_a_cap':7,'relaxed_small_beta_support':P,'relaxed_small_beta_ratio':str(witness),'finite_identity_regressions':10000,'tail_independent_comparisons':9,'new_lean_acceptance':0}
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__': main()
