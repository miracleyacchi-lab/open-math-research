import sympy as s
k,a,b,c,z,y=s.symbols('k a b c z y')
L=a+b-2
d=(4*k-2)/3
B=c*d+k*(k+1)*(a+b-2*k)/2+(2*k+1)*(k*k-d)/3+k*(k-1)/6
G=2*k*a*b*c/(L+c)-B
def coeff(P):
    p=s.Poly(s.cancel(P),z,y)
    assert all(x > 0 for x in p.coeffs()),p
    print(p.as_expr())
coeff((18*(k+2*b)*G).subs(c,b+1).subs(a,k+1).subs(b,k+1+y).subs(k,z+6))
coeff((18*(3*b-1)*G).subs(c,b+1).subs(a,b).subs(b,k+1+y).subs(k,z+6))
Z=a*b-a-b
g=s.cancel(6*G.subs(c,Z)-24*k*Z/(a*b-2))
print(s.factor(g.subs({a:k+1,b:k+1})))
assert s.simplify(g.subs({a:k+1,b:k+1})-(k*k/3-9*k-s.Rational(16,3)))==0
assert s.simplify(s.diff(g,a).subs(b,k+1)) == k*(k+1)
assert s.simplify(s.diff(g,b).subs(a,k+1)) == k*(k+1)
