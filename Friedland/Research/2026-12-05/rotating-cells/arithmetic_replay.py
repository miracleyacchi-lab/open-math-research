# Arithmetic checks only; exact matrix code and raw logs are in the conversation ZIP.
import sympy as S
a,d,c,m=S.symbols('a d c m')
q=d*d-1; aa=q*(3*d-2); bb=2*d; cc=aa+4*d-2; rr=aa*d+q
checks=[a*2*d*c-a*d*(a+2*d+c-2)-a*d*(c-a-2*d+2),d*(a*(c-a-2*(d-1))-2*m)+(a-m)*(c-m)-a*d-(a*(2*d+1)*c-(a*d+m)*(a+2*d+c-1)+m*(m-1)),rr*(aa+bb+cc-2)-aa*bb*cc,cc-1-d*(cc-aa-1)-(d-1)*(3*d*d-3*d+1)]
for expr in checks: assert S.expand(expr)==0
print('PASS 4 symbolic identities')
for D in range(3,10001):
 Q=D*D-1; A=Q*(3*D-2); B=2*D; C=A+4*D-2; R=A*D+Q
 assert R*(A+B+C-2)==A*B*C and B<=A<=C<=(B-1)*(A-1) and C-1>D*(C-A-1)
print('PASS 9998 obstruction-family arithmetic checks')
