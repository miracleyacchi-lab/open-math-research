#!/usr/bin/env python3
"""Count candidate widths; not a rank test or a proof assumption."""
def cd(x,y):return (x+y-1)//y

def r(a,b,u):return cd(a*b*(b+u),a+2*b+u-2)

def work(a,u):
    D=a-u-2
    J=a+u-2
    W=a*D*J
    cap=W//2+2
    brutes=0
    seeds=set()
    for e in (a,a+1):
        brutes+=max(0,(cap-e)//2+1)
        for t in range(r(a,e,u)+1):
            s=4*t+a*D-2*a*e
            if s<=0:continue
            j=cd(max(0,W-(2*e+J)*s),4*s)
            b=e+2*j
            if r(a,b,u)==t+a*j:
                seeds.add(b)
    # Independent confirmation using the original step-change selector.
    old={b for b in range(a,cap+1) if b<a+2 or r(a,b,u)<r(a,b-2,u)+a}
    assert old==seeds,(a,u,old^seeds)
    return brutes,len(seeds)

def main():
    tested=before=after=0
    for a in range(4,25):
        for u in range(1,a-2):
            b,k=work(a,u);before+=b;after+=k;tested+=1
    print(f'axes_and_gaps={tested} width_candidates_bruteforce={before} direct_seeds={after}')
    b,k=work(24,1)
    print(f'a=24 u=1 width_candidates_bruteforce={b} direct_seeds={k}')
if __name__=='__main__':main()
