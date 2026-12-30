#!/usr/bin/env python3
"""Candidate generator for exact existing DPSound29.fastGrid.
General 13<=a, k=2..4, no width-payload packing truncation.
Based on pinned Proof38 rebuild_dp29.py reverse recurrence.
All arithmetic independently rechecked against literal DPRapid29.lane.
No proof by this script alone; Lean must check fast=true.
"""
def sub(a,b):return max(0,a-b)
def expected(a,b,c):
    L=sub(a+b,2);return (a*b*c+L+c-1)//(L+c)
def lane(a,b,c,r,k,y,i):
    j=(i+a-1)%a
    def M(t):return (t+1)*r//a-t*r//a
    mi=M(i);mj=M(j);d=sub(sub((i+2)*r//a,i*r//a),b);e=sub(mj+mi,b)
    g=i+k;mg=M(g);mp=M(g-1);mn=M(g+1)
    u=y[i];v=y[j]
    if not(0<=u<2048 and 0<=v<2048):return False
    # Lean Nat.div by zero=0, mod by zero=self; d>=2 necessary.
    q=u//d if d else 0;sr=u%d if d else u;ss=v%e if e else v
    pi=sub(mi,q);qi=sub(u+d,1)//d if d else 0;qj=sub(v+e,1)//e if e else 0
    pc=sub(mi,qi);pd=sub(mj,qj);ell=sub(c,mg+mp);h=sub(b,mg)
    need=sub(pi*(d+1),sr)+v+qj;vol=h*ell;cap=sub(sub(sub(sub(r,mg),mp),pi),qj);de=sub(vol,need)
    return (2<=d and d+1<=h and d+1<=sub(b,mn) and h+3<=pc and
            (sr==0 or sub(2*d,sr)<=pc) and mp+mg<=c and qj+1<=ell and
            pi*(d+1)<=h*sub(ell,qj) and need<=vol and
            ((ss==0 and sub(a,3)*h<=de) or (ss!=0 and sub(a,4)*h+pd<=de and
              pd+sub(h,sub(pd,sub(e,ss)))*ell<=de)) and de<=cap)
def exact_fast(a,b,c,k,y):
    return 13<=a and 2<=k<=4 and len(y)==a and all(lane(a,b,c,expected(a,b,c),k,y,i)for i in range(a))
def solution(a,b,c,k):
    r=expected(a,b,c);M=[(i+1)*r//a-i*r//a for i in range(a)]*3
    d=[M[i]+M[i+1]-b for i in range(a)]*3
    y=[0]*a
    for t in range(2*a):
        i=a-1-t%a;j=(i+1)%a;h=i+k+1
        if not 2<=d[i]<min(b-M[h-1],b-M[h]):return None
        z=max(0,y[j]+(b-M[h])*(c-b-d[h-1])-(r-M[h]-M[h-1])-M[j]*d[j])
        while z%d[i] and 2*d[i]-z%d[i]>M[i]-(z+d[i]-1)//d[i]:z+=1
        if not(z<2048 and z<=(M[i]-(b-M[h-1]+3))*d[i]):return None
        y[i]=z
    if exact_fast(a,b,c,k,y):return sum(x<<(11*i)for i,x in enumerate(y))
    return None
def best(a,b,c):
    for k in [2,3,4]:
        ans=solution(a,b,c,k)
        if ans is not None:return k,ans
    return None
if __name__=='__main__':
    # Small diagnostic only. Actual candidate roster must come from the
    # independent exact guard evaluator. No claim about true FB membership.
    for a,b in [(25,25),(25,50),(25,99),(35,35),(35,100),(47,47),(47,187)]:
        L=a+b-2
        for t in sorted(set([5,10,L//4,L//2,L-6])):
            c=L+t
            ans=best(a,b,c)
            print(a,b,c,expected(a,b,c),t,'PASS k='+str(ans[0]) if ans else 'not covered')
