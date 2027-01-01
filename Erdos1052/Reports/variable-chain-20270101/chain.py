from math import gcd
import sys
sys.setrecursionlimit(200000)
def test(d,M):
    A=[a for a in range(1,d,2) if gcd(a,d)==1]
    E={a:[(b,(d+b)//a) for b in A if (d+b)%a==0] for a in A}
    t,lo,stack,on={}, {}, [],set()
    def edges(u):
        a,x=u
        for b,m in E[a]:
            y=(m*x-1)%M
            if gcd(y,M)==1:yield b,y
    def visit(u):
        t[u]=lo[u]=len(t)
        stack.append(u)
        on.add(u)
        for v in edges(u):
            if v not in t:
                if visit(v):return True
                lo[u]=min(lo[u],lo[v])
            elif v in on:lo[u]=min(lo[u],t[v])
        if lo[u]==t[u]:
            C=set()
            while True:
                v=stack.pop()
                on.remove(v)
                C.add(v)
                if v==u:break
            if any(sum(v in C for v in edges(w))>1 for w in C):return True
        return False
    return any(visit((a,x)) for a in A for x in range(M) if gcd(x,M)==1 and (a,x) not in t)
for d in range(3,46,2):
    for M in [1,3,15,105,1155,15015]:
        if not test(d,M):
            print(d,M,flush=True)
            break
    else:print(d,'open',flush=True)
