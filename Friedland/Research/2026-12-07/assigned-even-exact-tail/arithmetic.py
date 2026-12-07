"""Exact arithmetic for the even square tail and the multiple-mixed-point budget."""
from collections import Counter
from multi import lengths, cd
from verify import plan, matchings

def R(d,m):return cd((d+1)*m*m,m+d)

def start(d,k):return cd((d+1)*d*d,k)-d

def audit():
    for d in range(4,2001):
        s=d+1;M=s*d*d-d;m=M+1
        assert R(d,m)==s*(m-d)+1 and R(d,M)==s*(M-d)+1
        # Avoid materializing huge matchings: exact arithmetic of the plan.
        if d%2:
            assert (d-1)**2//2>=s
            assert (2*s-1)*(d*d-1)//2+(d-1)**2//2+1==m-d
        else:
            assert (d*d-2)//2>=s
            H=(d//2)**2;assert H+1>=s and (H==4 or H>=6)
            assert 2*s*(d*d-2)//2+3==m-d
    print('TAIL_ARITHMETIC',1997)
    for d in range(4,81,2):
        _,_,k,tag=plan(d)[4]
        A,B,RS=matchings(d,k,tag,2)
        assert len(A)==len(B)==d*d//2 and not set(A)&set(B)
        assert len(RS)==2
    print('PRIMARY_MATCHING_CHECKS',39)
    C=Counter();ex=[];exact=[]
    for d in range(4,100):
        s=d+1;N=s*d*d
        for K in range(2,d//2+1):
            lo=max(2*s,start(d,K));hi=start(d,K-1)-1
            if hi<lo:continue
            b0,b1,b2=lengths(d,K)
            T=d+(2*s-2)*b0+b1+b2
            C['plateaus']+=1
            if T<=hi:
                C['nonempty_covered_plateaus']+=1
                C['formats_covered']+=hi-max(lo,T)+1
                assert cd(N,max(lo,T)+d)==K and cd(N,hi+d)==K
                assert R(d,max(lo,T))==s*(max(lo,T)-d)+K
                if len(ex)<12:ex.append((2*s,K,lo,hi,T))
            if T<=lo:
                C['whole_plateaus']+=1
                if len(exact)<12:exact.append((2*s,K,lo,hi,T))
            if (d-K)**2>=2*K*s:
                assert T<start(d,K)+2*s
    print('EVEN_A10_TO_200_K_GE_2',dict(C))
    print('EXAMPLES (a,K,lo,hi,T)',ex)
    print('WHOLE_PLATEAUS',exact)
    print('ALL_ARITHMETIC_OK')
if __name__=='__main__':audit()
