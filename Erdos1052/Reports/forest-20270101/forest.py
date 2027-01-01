"""Python 3, no dependencies. State (numerator,denominator,unused primes)."""
from functools import lru_cache
from math import isqrt
@lru_cache(None)
def prime(p):
    assert p >= 3 and p % 2
    return all(p % d for d in range(3, isqrt(p)+1, 2))

def advance(a,b,u,X):
    choices = [(1,())]
    for r in u:
        choices += [(d*r,w+(r,)) for d,w in choices if d*r <= X]
    states = [(a,b,u)]
    for d,w in choices:
        power = 2*d
        while power-1 <= X:
            power *= 2
        p = power-1
        if p > 2*X or not prime(p):
            continue
        states += [(c*(p+1),e*p,tuple(r for r in t if r not in w)+(p,))
                   for c,e,t in states if all(r in t for r in w)
                   and c*(p+1) < 2*e*p]
    for c,e,t in states:
        if (2*e-c)*(2*X) <= 2*e*(2*len(t)+6):
            yield c,e,t

def certificate():
    states = [(1,1,())]
    for j in range(1,40):
        states = [s for a,b,u in states for s in advance(a,b,u,1<<j)]
        print(j+1,len(states))
    assert not states

if __name__ == "__main__":
    certificate()
