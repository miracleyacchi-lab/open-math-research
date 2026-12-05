from math import gcd
import random,json,hashlib

def fam(v):
    assert v>=3 and v%2==1
    m=(v*v-1)//2; a=(3*v*v+v)//2; c=(3*v*v+4*v+5)//2; r=v*v*c//2
    T=2*m+1; d=(a-m)**2-r+m; f=(a-m-1)**2-r+m+1
    assert c%2==0 and 3<=a<=c<=(a-1)**2
    assert r*(2*a+c-2)==a*a*c
    assert a>=T+m+2 and a>=T+m+1
    assert d>=0 and f>=0 and d+f==2*m*m
    assert 2*(2*T-a)>m

def find(a,b,c,r,tries=80,seed=17):
    m,q=divmod(r,c)
    if not m or not q:return
    sizes=[m]*(c-q)+[m+1]*q
    d=[max(0,(a-t)*(b-t)-r+t) for t in sizes]
    if min(d)==0:return
    rng=random.Random(seed)
    for _ in range(tries):
        small=list(range(c-q));big=list(range(c-q,c));rng.shuffle(small);rng.shuffle(big)
        clusters=[]
        while small and big:clusters.append([small.pop(),big.pop()])
        rest=small+big
        while rest:clusters.append([rest.pop()]+([rest.pop()] if rest and rng.random()<.5 else []))
        rng.shuffle(clusters)
        groups=list(range(c));rng.shuffle(groups)
        tokens=[(j,u,2*(sizes[j]-u-1)) for j in groups for u in range(sizes[j]-1)]
        at=0; routes=[]
        for I in clusters:
            D=sum(d[j] for j in I); S=sum(sizes[j] for j in I); R=max(sizes[j] for j in I)
            capacity=0; V=set(); assigned=[]
            while capacity<D and at<len(tokens):
                j,u,w=tokens[at];at+=1;V.add(j);capacity+=w;assigned.append((j,u))
            if capacity<D or set(I)&V or a<R+1+sum(sizes[j] for j in V) or b<S+max(sizes[j] for j in V) or max(sizes[j] for j in V)-1>min(sizes[j] for j in I):break
            routes.append(assigned)
        else:
            if any(len(I)>1 for I in clusters):return dict(a=a,b=b,c=c,r=r,sizes=sizes,clusters=clusters,routes=routes)

def verify(s):
    a,b,c,r=(s[x] for x in ('a','b','c','r'))
    sizes=s['sizes']; clusters=s['clusters'];routes=s['routes']
    assert len(sizes)==c and sum(sizes)==r and gcd(r,c)==1
    assert r==(a*b*c+a+b+c-3)//(a+b+c-2)
    assert sorted(sum(clusters,[]))==list(range(c)) and len(clusters)==len(routes)
    used=set(); demand=capacity=0; oldfails=0
    for I,route in zip(clusters,routes):
        V={j for j,u in route}; assert V and not(set(I)&V)
        T=sum(sizes[i] for i in I); R=max(sizes[i] for i in I); W=sum(sizes[j] for j in V)
        assert a>=R+1+W and b>=T+max(sizes[j] for j in V)
        assert max(sizes[j] for j in V)-1<=min(sizes[i] for i in I)
        D=sum(max(0,(a-sizes[i])*(b-sizes[i])-r+sizes[i]) for i in I)
        E=0
        for j,u in route:
            assert 0<=u<sizes[j]-1 and (j,u) not in used
            used.add((j,u)); E+=2*(sizes[j]-u-1)
        assert E>=D
        demand+=D;capacity+=E;oldfails+=a<T+W or b<T+W
    assert (len(clusters),demand,capacity,oldfails)==(53,1534,1638,19)

if __name__=='__main__':
    for v in range(3,20003,2):fam(v)
    s=find(25,27,95,443,50)
    assert s is not None
    verify(s)
    data=json.dumps(s,indent=2)+'\n'
    print('schedule sha256',hashlib.sha256(data.encode()).hexdigest())
    open('schedule.json','w').write(data)
    print('PASS 10000 family identities; 53 valid clusters; demand 1534 capacity 1638')
