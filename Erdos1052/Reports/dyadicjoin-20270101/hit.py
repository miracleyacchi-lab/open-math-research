from math import isqrt,lcm,prod
def prime(x):
    return x>1 and all(x%i for i in range(2,isqrt(x)+1))
data=[
(3,8,[193,97,7],[193,97,7]),
(2,68,[17],[17]),
(2,12,[241,11],[241,11]),
(2,20,[61681,30841,2203,19,5],[61681,30841,2203,29,5]),
(2,44,[2931542417,23],[2931542417,8269,827,23])]
seen={3}
for u,d,a,b in data:
    support=set(a+b)
    assert seen.isdisjoint(support) and all(map(prime,support))
    seen.update(support)
    assert a[-1]==b[-1]
    for path in (a,b):
        x=u**d+1
        for p in path:
            assert x%p==0
            parent=x
            x=p+1
    if a==b:assert parent%(a[-1]**2)==0
    else:assert a[-2]!=b[-2]
assert lcm(*(d for u,d,a,b in data if u==2))==11220
assert (3**8+1)%17==0
print('verified',len(data),'disjoint supports')
