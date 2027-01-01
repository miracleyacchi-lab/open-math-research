"""The case v_3(N)=2 with all other odd bases occurring to odd exponents."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions required")


def prime(p):
    return p >= 3 and p % 2 == 1 and all(p%i for i in range(3,isqrt(p)+1,2))


def order(b,p):
    return next(i for i in range(1,p) if pow(b,i,p)==1)


def possible(s):
    if not prime(s) or (s+1)%9 == 0:
        return False
    return not any(prime(q) and (s+1)%q == 0 for q in range(11,s,6))


def oddhalf(d):
    return d % 4 == 2


def chain(r, paths):
    ends = []
    for path in paths:
        assert all(prime(q) for q in path) and pow(5,r,path[0]) == path[0]-1
        assert all((a+1)%b == 0 for a,b in zip(path,path[1:]))
        assert path[-1]>5 and path[-1]%3==2
        ends.append(path[-1])
    assert len(set(ends)) >= 2
    print("two forced bases",r,*ends)


if __name__ == '__main__':
    S = [s for s in range(11,257,6) if possible(s)]
    print("s  ord(2) ord(5)")
    for s in S:
        print(s, order(2,s), order(5,s))
    assert all(order(2,s)%8 for s in S)
    assert {order(2,s)//4 for s in S if order(2,s)%4==0} == {5,7,37}
    assert [s for s in S if order(2,s)==20] == [41]
    assert {order(5,s)//2 for s in S if oddhalf(order(5,s))} == {7,11,23,41,83,113}
    for d,q in [(5,41),(7,29),(7,113),(37,149),(37,593),(25,101)]:
        assert prime(q) and pow(4,d,q) == q-1 and q%3==2
    assert [s for s in S if order(5,s)==166] == [167]
    print("83 would force 167, excluded separately by rare.py")
    chain(7,[(29,),(449,)])
    chain(11,[(23,),(67,17)])
    chain(41,[(83,),(43543,5443,1361)])
    chain(113,[(227,),(1387189,149)])
    q = 42272797713043
    assert 5**23+1 == 6*47*q and prime(q) and prime(47)
    assert (q+1)%8==4 and (q+1)//4%3==2 and (q+1)%5 and (q+1)%47
    print("23 forces 47 and another base via",q)
    print("OK")
