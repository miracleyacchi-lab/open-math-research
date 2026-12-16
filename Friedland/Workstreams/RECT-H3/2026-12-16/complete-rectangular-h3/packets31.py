#!/usr/bin/env python3
"""Verify 31 explicit split and charged packet assignments. Standard Python only."""
from pathlib import Path
from hashlib import sha256
import json

assert __debug__
EXPECTED = [[13,13,29],[13,13,30],[13,13,31],[13,13,39],[13,14,34],[13,14,43],[13,15,35],[13,16,36],[13,20,47],[14,14,35],[14,14,45],[14,15,42],[14,16,38],[14,16,45],[15,16,47],[15,16,49],[15,18,49],[15,19,54],[16,18,51],[16,19,57],[17,17,37],[17,17,38],[17,17,57],[17,18,53],[18,18,43],[18,19,59],[18,25,46],[19,19,50],[20,21,44],[20,21,64],[21,21,46]]

def verify(a,b,c,packets):
    L=a+b-2
    assert 13<=a<=b<=64 and L+5<=c<=2*L-6 and c<(a-1)*(b-1)
    R=(a*b*c+L+c-1)//(L+c)
    M=[(i+1)*R//a-i*R//a for i in range(a)]
    K=[b-m for m in M]
    d=[M[i]-K[(i+1)%a] for i in range(a)]
    e=[c-M[g]-M[g-1] for g in range(a)]
    X=[K[g]*e[g]-R+M[g]+M[g-1] for g in range(a)]
    assert sum(M)==R and min(K)>0 and min(e)>0 and min(d)>0 and min(M)>=max(K)
    used=[0]*a
    cost=[0]*a
    delivered=[0]*a
    active=[[] for _ in range(a)]
    plain=filled=special=0
    for i,m,j,q,t in packets:
        assert all(type(n) is int for n in [i,m,j,q,*t])
        assert 0<=i<a and m>0 and len(t)>0
        used[i]+=m
        assert all(0<=g<a and g not in (i,(i+1)%a) for g in t)
        vectors={g:[1]*m for g in t}
        if j==-1:
            assert m==4 and q==0 and d[i]==2 and len(t)==1
            colors=[0,0,1,2]
            for h in range(m):
                for l in range(m):
                    if colors[l]!=colors[h]:
                        vectors[t[0]][h]+=1
            cost[i]+=2
            special+=1
        elif j>d[i]:
            assert q==0 and j==m-1 and len(t)==j
            for h in range(m):
                for l in range(m):
                    if h!=l:
                        vectors[t[min(h,l)]][h]+=1
            cost[i]+=m*(m-1-d[i])
            filled+=1
        else:
            assert j==d[i] and 0<=q<=j and m-q>=j+1 and len(t)==j+q
            k=m-q
            for h in range(k):
                others=[l for l in range(k) if l!=h][:j]
                assert len(others)==j
                for l in others:
                    vectors[t[min(h,l)]][h]+=1
            for h in range(q):
                for l in range(h):
                    vectors[t[j+l]][k+h]+=1
                vectors[t[j+h]][k+h]+=j-h
            plain+=1
        for g,row in vectors.items():
            assert len(row)==m and min(row)>=1 and m<=e[g]
            delivered[g]+=sum(row)-m
            active[g].append(sorted(row,reverse=True))
    assert used==M
    assert all(0<=cost[i]<=max(0,-X[(i+1)%a]) for i in range(a))
    assert sum(delivered)==sum(m*j for m,j in zip(M,d))+sum(cost)
    for g in range(a):
        loads=[0]*e[g]
        for row in sorted(active[g],reverse=True):
            for idx,w in enumerate(row):
                loads[idx]+=w
            loads.sort()
        assert max(loads)<=K[g] and delivered[g]>=X[g]
    return plain,filled,special,sum(cost),sum(delivered)

def main():
    raw=Path(__file__).with_name('packets31.json').read_bytes()
    cases=json.loads(raw)
    assert [x[:3] for x in cases]==EXPECTED and len(EXPECTED)==31
    counts=[0]*5
    charged=[]
    for a,b,c,packets in cases:
        result=verify(a,b,c,packets)
        if result[3]:
            charged.append([a,b,c,result[3]])
        counts=[x+y for x,y in zip(counts,result)]
    assert len(charged)==7
    print('verified',len(cases),'formats; plain, complete charged, 2+1+1 charged, cost, delivered',counts)
    print('charged a,b,c,cost',charged)
    print('SHA256 packets31.json',sha256(raw).hexdigest())

if __name__=='__main__':
    main()
