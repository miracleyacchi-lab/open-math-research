from random import Random
def family(B,s):
    assert B>=5 and s>=B
    A=2*s+1;m=2*B-3;R=s*m+B-1;E=3*s+1;L=2*s+B-1;C=(R-1)*L//(E+1)+1
    assert A>B and L<C<(A-1)*(B-1)
    assert E==A*B-R and (R-1)*(L+C)<A*B*C<=R*(L+C)
    assert 3*C<=2*R+(B-2)*m and R>=C
    return A,B,C,R
if __name__=='__main__':
    rng=Random(4710)
    for _ in range(12000):
        B=2*rng.randrange(2,10**12)+1;s=B+rng.randrange(10**13)
        family(B,s)
    for B in range(5,100):
        for s in range(B,B+100):family(B,s)
    print('PASS 12000 big odd B, 9500 small arbitrary parity exact integer checks')
    print('B=5, s=5',family(5,5),'B=9,s=11',family(9,11))
