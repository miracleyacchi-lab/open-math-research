# Exact symbolic coefficient replay (SymPy) of §3, no rank computation.
import sympy as s
a,z=s.symbols('a z');U=s.Rational(121,100)*a**3/(4*a-3);L=s.Rational(5,22)*a*a;J=s.Rational(16,5)*a-3
v=[(a-1)**3/(3*a-5)-(U-1),a**3/(3*a-2)-(U+2),(a-1)**2-(U+2*J-2),L-((3*J+1)/2+1),L*(a-2)-(2*J+1),3*(a-1)**2-2*J+1]
den=[100*(3*a-5)*(4*a-3),100*(3*a-2)*(4*a-3),100*(4*a-3),110,110,5]
want=[[37,2213,44817,320943,276102],[37,3050,91848,1196494,5670459],[279,13917,221517,1095579],[25,522,267],[25,1525,30271,195241],[15,568,5363]]
for i,(f,d,w) in enumerate(zip(v,den,want),1):
 p=s.Poly(s.cancel(f*d).subs(a,z+21),z);assert p.all_coeffs()==w and min(w)>0
 print(i,p.as_expr(),'positive coefficients')
