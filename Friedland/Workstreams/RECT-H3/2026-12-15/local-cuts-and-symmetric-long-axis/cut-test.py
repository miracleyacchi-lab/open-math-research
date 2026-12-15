"""Exact finite arithmetic consequences of the radial Grassmann cuts. Python 3.9+."""
from math import comb
from collections import Counter

TRIPLES = ((20,80,936),(21,91,1360),(22,90,1100),(23,93,1653),
           (24,97,1309),(25,101,1426),(26,104,1920),(27,108,2135),
           (28,112,2550),(29,117,2664),(30,120,2812),(31,124,3009),
           (32,128,2370))

def pure(H,E,size,limit):
    return min([size]+[H*i//min(limit,i*E//size) for i in range(1,limit+1)])

def test(a,b,c):
    L,N = a+b-2,a*b
    r = (N*c+L+c-1)//(L+c)
    E,h = N-r,r-c
    d,sig = E-L,r*L-c*E
    assert 4<=a<=b<c<(a-1)*(b-1) and L<E<2*L-2 and E<c and r>5*L+11
    K = min(k for k in range(1,a) if k*(L-k)>r-1)
    def fails(e0,J):
        # covering rank in [1,e0]; one common lower bound J for the number covered
        return J>r or all(e*(N-e)+(e-1)*J < 2*K*J for e in range(1,min(e0,N)+1))
    def route(M,u):
        H,w,p,s = M+u,L-M,E-M-u,d-u
        jmax = min(M-1,(h*M-sig-1-(c-w)*u)//(r-w))
        if jmax<max(0,2*K+1-2*w):
            return 'movement'
        X,Y = pure(H,E,a-1,b),pure(H,E,b-1,a)
        delta = max(0,M-Y-jmax-(a-1-K))
        if delta:
            n,z = N-p,1
            while comb(delta+z,z)<n:
                z += 1
            if delta*n>(z+1)*(w*H-max(0,1+r*w-c*p)):
                return 'shadow'
        v0 = u+1
        e0 = v0*w//s+1
        if (v0+e0<a or (M>Y and 2*(v0+e0)<b and r-v0-e0>=b)) and fails(e0,r):
            return 'global'
        cap = max(min(a,b-M,a-X),min(b,a-M,b-Y))
        for q in range(1,M+1):
            for v in range(q,u+q+1):
                t = v*p//(q*s)+1
                if t>cap:
                    break
                if t*(u-v+q)>(v//q)*(H-v):
                    continue
                if fails(v*w//s+1,N-t*(L-t+1)+1):
                    return 'line' if q==1 else 'multi'
        return 'open'
    out = Counter(route(M,u) for M in range(1,L) for u in range(1,d))
    print((a,b,c),'r',r,'E',E,'sigma',sig,'K',K,sorted(out.items()))
    assert not out['open']
    return out

if __name__=='__main__':
    assert __debug__
    total = Counter()
    for triple in TRIPLES:
        total.update(test(*triple))
    print('PASS',len(TRIPLES),'formats;',sum(total.values()),'profiles;',sorted(total.items()))
