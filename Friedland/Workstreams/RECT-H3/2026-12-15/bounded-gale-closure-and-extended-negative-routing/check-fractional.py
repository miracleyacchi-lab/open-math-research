"""Exact rational endpoints; optional finite-field replay of the pure-arm packing.
The latter is a check of a local interpolation construction, not H3 itself.
"""
from fractions import Fraction as F

def constants():
    X0 = F('1.1')
    assert (F('1.021')/1998 + F('.02')) / F('.98') < F('.022')
    assert (F('.022')+F('.002'))/F('.998') < F('.025')
    assert F('.4995')-F('.025') > F('.474')
    assert F('.474') - 1/(100*(X0-1)) >= F('.37')
    assert F('.37')*F('.12') > F('.04')
    assert F('.04')**7 * 1000**5 > 5040
    assert F('.37')/8 > F(2,98)
    assert F('1.022')*F('.12')/F('1.998') < F('.062')
    assert F(1,98) + F('.501') < F('.512')
    assert F('.5')*F('.438') > F('1.022')*F('.12')
    assert F('2.61')**5 > 120 and F('.14')**5*1000**2 > 2**5
    assert (F('2.75')*2*F('2.044')/F('.979'))**5 < F('.19')**5*1000**3
    assert 4/F('.37') < 11 and 11*F('2.044') < 23
    assert 7*F('1.002') < (7-4)**2
    assert F('.6')*F('.977') > F('.023')
    assert 6*F('2.044') < 13
    assert 12*(1+2/F('.687')) < 48
    assert F(50,1000)/(X0*(1+X0-F('.002'))) + F(2,979) < F('.04')
    assert F(300,1000)<F('.96')
    print("fractional pure-arm rational endpoints passed")

def replay(a,b,t,e,p=1009):
    B = b-1
    k = (t+e-1)//e
    u = k*e-t
    D = B*u//e
    basis = {}
    def unit(i):
        return {i: 1}
    def add(x,y,z):
        v = {((i*b+j)*e+l): (xx*yy*zz)%p
             for i,xx in x.items() for j,yy in y.items() for l,zz in z.items()}
        while v:
            i = min(v)
            c = v[i]
            if i not in basis:
                inv = pow(c,-1,p)
                basis[i] = {k: (s*inv)%p for k,s in v.items()}
                return
            for k,s in basis[i].items():
                q = (v.get(k,0)-c*s)%p
                if q:
                    v[k] = q
                elif k in v:
                    del v[k]
        raise AssertionError((a,b,t,e))
    def arm(x,y):
        for l in range(e):
            add(x,y,unit(l))
    for i in range(t):
        arm(unit(i),unit(B))
        z = {l:pow(i+1,l,p) for l in range(e)}
        for j in range(B):
            add(unit(i),unit(j),z)
    for i in range(t,a):
        for j in range(b):
            arm(unit(i),unit(j))
    for j in range(B):
        missing = {(j*u+w)%e for w in range(u)}
        last = [i for i in range(e) if i not in missing]
        rest = [i for i in range(t) if i not in last]
        groups = [rest[m:m+e] for m in range(0,len(rest),e)] + [last]
        assert len(groups)==k
        for g in groups:
            for i in g[1:]:
                arm({g[0]:1,i:-1},unit(j))
    for l in range(D):
        arm({i:1 for i in range(t)}, {j:pow(j+1,l,p) for j in range(B)})
    assert len(basis)==(a*b-(t*B+e-1)//e)*e+t*B
    return int(D>0)

if __name__=='__main__':
    constants()
    results = [replay(a,a+1,t,e) for a in range(2,8)
               for t in range(1,a+1) for e in range(1,t+1)]
    print(f"pure-arm packing mod 1009 passed: {len(results)} local matrices, {sum(results)} with mixed arms")
