"""Small exact controls for the paper's polynomial identities, not Lean verification."""
import sympy as s
x=s.symbols('x')
checks=0
for d in [1,2,3]:
    H=s.zeros(d+1,d)
    for i in range(d):
        H[i,i]=x*x
        H[i+1,i]=1
    assert H[1:,:].det()==1
    checks+=1
    c=s.Matrix([i+2 for i in range(d)])
    F=H*c
    M=H[:d,:]
    den=s.expand(M.det())
    num=M.adjugate()*F[:d,:]
    assert all(s.expand(a-b)==0 for a,b in zip(num,den*c))
    assert all(s.expand(a-b)==0 for a,b in zip(H*num,den*F))
    checks+=2
    for a in [0,1,-2]:
        den2=(x-a)**3
        num2=den2*c
        assert all(s.expand(a-b)==0 for a,b in zip(H*num2,den2*F))
        assert all(s.div(t,den2,x)[1]==0 for t in num2)
        checks+=2
    c2=s.Matrix([1+x**(i+1) for i in range(d)])
    assert max(s.degree(t,x) for t in H*c2)==d+2
    checks+=1
print(f'EXACT_CONTROL_CHECKS={checks}; PASS (not Lean)')
