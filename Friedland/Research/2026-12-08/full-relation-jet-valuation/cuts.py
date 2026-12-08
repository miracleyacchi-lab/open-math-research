from itertools import combinations
s=[0,3,0,3,4,3,3,4,2,1,3,2]; t=[4,2,3,0,2,1,3,3,3,0,2,1]; m=[6,2,0,8,2,10,0,0,0,2,6,6]
def expr(j,I):
    v=[0]*12;base=0
    for i in I:
        if s[i]==j:base+=10;v[i]-=1
        if t[i]==j:v[i]+=1
    return v,base
assert sum(m)==42 and m[6]==0 and all(0<=x<=10 for x in m)
count=0
for j in range(5):
    ids=[i for i in range(12) if j in (s[i],t[i])]
    v,b=expr(j,ids);assert b+sum(x*y for x,y in zip(v,m))==24
    for k in range(1,len(ids)+1):
        for I in combinations(ids,k):
            v,b=expr(j,I);cap=min(24,k*(11-k)) if k<=6 else 24
            assert b+sum(x*y for x,y in zip(v,m))<=cap;count+=1
v,b=expr(4,[i for i in range(12) if 4 in (s[i],t[i])]); rhs=24-b
for j,I,c,w in [(0,[2,3],18,1),(1,[5,9],18,1),(2,[1,4,8,10,11],24,1),(3,[1,2,3,5,6,10],24,1),(3,[1,3,5,6,7,10],24,1),(4,[4,7],18,3)]:
    z,b=expr(j,I); v=[a-w*d for a,d in zip(v,z)];rhs-=w*(c-b)
assert rhs==42 and v==[1,1,0,1,1,1,0,1,1,1,1,1]
print(f'exact allocation checks={count}; total=42; dual coefficients={v}; lower bound={rhs}; PASS')
