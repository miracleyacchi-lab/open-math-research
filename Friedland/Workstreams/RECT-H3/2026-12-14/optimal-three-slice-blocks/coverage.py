from collections import Counter
INF=10**9

def costs(a,b,c):
    L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r
    n1=next((n for n in range(1,a+1) if n*(a+b-n-1)>=E),INF)
    n2=max(2,(2*E+L-1)//L); n3=max(3,(3*E+L-1)//L)
    if n2>a:n2=INF
    if n3>a:n3=INF
    return r,(n1,n2,n3)

def mincost(c,ns):
    n1,n2,n3=ns
    def two(d):return min(d*n1,(d//2)*n2+(d%2)*n1)
    Q=c//3
    return two(c),min(q*n3+two(c-3*q) for q in {0,1,Q,Q-1} if 0<=q<=Q)

if __name__=='__main__':
    C=Counter(); examples=[]
    for a in range(4,51):
        for b in range(a,51):
            for c in range(b+1,(a-1)*(b-1)):
                r,ns=costs(a,b,c);old,new=mincost(c,ns)
                C['total']+=1;C['old']+=old<=r;C['new']+=new<=r
                if old>r>=new:
                    C['additional']+=1;C['additional_a_ge_5']+=a>=5
                    if a>=5 and len(examples)<10:examples.append((a,b,c,r,ns))
    print(dict(C));print('examples a>=5:',examples)
