from math import gcd,prod
from functools import lru_cache
from sympy import factorint
@lru_cache(None)
def prove(p):
    if p==2:return True
    assert p>2
    F=factorint(p-1)
    assert prod(q**a for q,a in F.items())==p-1
    for q in F:
        assert prove(int(q))
        assert any(pow(x,p-1,p)==1 and gcd(pow(x,(p-1)//q,p)-1,p)==1 for x in range(2,1000))
    return True
for p in [3407,100198817,184189,292979,193,16762657,2100665535649,24247505338384261412931031390165249,658619809,590188897,13,131,17]:
    assert prove(p)
print(prove.cache_info())
