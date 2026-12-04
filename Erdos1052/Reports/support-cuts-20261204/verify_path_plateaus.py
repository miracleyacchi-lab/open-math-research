"""Verify the transfer automata and unary bit intervals using integer arithmetic."""
from math import gcd
from verify_unary_path import data, ordinary_factors, product_check
from sympy import isprime, n_order


def extensions(modulus, width, steps):
    size = 2**width
    states = size // 2
    allowed = []
    for u in range(size):
        low = modulus*u//size + 1
        high = (modulus*(u+1) + size - 1)//size
        allowed.append(not (low == high and low%2 == 1 and gcd(low, modulus) > 1))
    transitions = [[(2*j+s)%states for s in (0,1) if allowed[2*j+s]]
                   for j in range(states)]
    counts = [1]*states
    for _ in range(steps):
        counts = [sum(counts[index] for index in targets) for targets in transitions]
    return max(counts)


def verify_source(a):
    source = 2**a+1
    bits = rows = high = 0
    for root in ordinary_factors(product_check(source)):
        cofactor = source//root
        p = root
        H = W = B = 0
        while True:
            factors = product_check(p+1)
            ordinary = ordinary_factors(factors)
            if len(ordinary) > 1:
                break
            h, w = factors[2], factors.get(5, 0)
            D = cofactor*5**W
            n = a-H
            A = 2**H*5**W
            U = p*D-2**n
            assert 0<U<=D and 2**H*U==1+cofactor*B and U%2
            for v in range(n-h+1,n+1):
                assert v>=0
                bits += 1
                if 2**v<=7*D:
                    continue
                high += 1
                candidate = 2**v+1 if D==1 else (2**v+D-1)//D
                if v==n:
                    assert candidate==p and isprime(p)
                else:
                    assert candidate%2==0
                if D>1:
                    for modulus in (6,30,210):
                        u = pow(2,v-1,(modulus//2)*D)
                        ceiling = modulus*u//((modulus//2)*D)+1
                        assert candidate%modulus==ceiling%modulus
                        assert ceiling%2==0 or gcd(ceiling,modulus)==1
            H += h
            W += w
            B += A
            rows += 1
            if not ordinary:
                assert 2**a <= cofactor*2**H*5**W
                break
            p = ordinary[0]
    return rows,bits,high


def check_period_trap(D):
    k = D.bit_length()
    delta = 2*D - 2**k
    j = 0
    while 2**j*delta <= D:
        j += 1
    r = 2**(j+1)-1
    g = gcd(r,D)
    assert 1<=j<=k-1 and (2**(k+j)+D-1)//D==r
    assert g*g<8*D and (delta+2**(k-j-1))%g==0
    d = int(n_order(2,D))
    period = int(n_order(2,D*r))
    assert d*(j+1)*g % period==0
    for multiple in (1,2,3):
        v = k+j+multiple*period
        residue = pow(2,v,2*D*r)
        ceiling = (residue+D-1)//D
        assert ceiling%r==0 and ceiling%2==1


if __name__ == '__main__':
    controls = ((6,1),(60,2),(90,1),(87360,6),(146361946186458562560000,18))
    for x,a in controls:
        print('known binary projection',x,'rows,bits,high',verify_source(a))
    total = [0,0,0]
    for a in map(int,data['binary']):
        total = [left+right for left,right in zip(total,verify_source(a))]
    print('all',len(data['binary']),'binary exponents: rows,bits,high',total)
    for modulus,width,exponent in ((30,12,165),(210,15,150)):
        count = extensions(modulus,width,300)
        assert count<2**exponent
        print('modulus,width,steps,max,strict-power-bound',modulus,width,300,count,exponent)
    for D in range(3,4096,2):
        check_period_trap(D)
    print('variable-cofactor Mersenne traps checked for 2047 odd denominators, 3 periodic recurrences each')
