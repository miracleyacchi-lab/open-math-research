import sympy as s
a,u,v,z=s.symbols('a u v z');b=a+u;c=b+v;G=a+b+c-3;P=a*b*c;P0=(a-1)*(b-1)*(c-1)
D=s.expand(P0*(G+c)-P*(G-2)-(G-3)*(G-2)*(G+c))
lower=s.expand(D+2*v**3-2*a*v**2)
p=s.Poly(D,u,v)
for term,f in p.terms():print(term,s.factor(f))
for term,f in s.Poly(lower,u,v).terms():
 p=s.Poly(f.subs(a,z+42),z);assert min(p.all_coeffs())>0
 print('positive lower',term,p.as_expr())
assert s.expand(D-lower-2*v**2*(a-v))==0
assert 176400//255-169==522
print('exact identity D-lower=2v²(a-v)≥0, example upper522')
