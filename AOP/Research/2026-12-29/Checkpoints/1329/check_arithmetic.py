import sympy as s
a,b,v,t,z=s.symbols('a b v t z');c=b+v;G=a+b+c-3;P=a*b*c;P0=a*(b-1)*(c-1)
D=P0*(G+c)-P*(G-1)-(G-1)**2*(G+c)
F=P*(c-1)-(G+3)*(G+1)*(G+c)
for name,R,q in [('crop',D,7*a-19),('full',F,5*a-7)]:
 lo=s.expand(R+2*v**3-2*b*v**2+q*v**2-q*b*v)
 assert s.expand(R-lo-(2*v**2+q*v)*(b-v))==0
 p=s.Poly(s.expand(lo.subs(b,17*a+t).subs(a,13+z)),z,t,v)
 coeff=p.coeffs();assert min(coeff)>0
 print(name,'terms',len(coeff),'min coeff',min(coeff),'constant',p.coeff_monomial(1),'exact nonnegative remainder')
 print('polynomial',p.as_expr())
print('PASS symbolic arithmetic; no rank calculation')
