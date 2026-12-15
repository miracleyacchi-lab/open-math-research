from fractions import Fraction as F

def lower(x): return 1-x/2-x*x/(1-x*x)
def upper(x,j,d): return (1-F(3,4)*F(1,2)**j)/(1-x)+F(4,3)*F(1,4)**d/(1-x*F(1,4)**d)
for m, j, d in [(6,1,1),(8,1,2),(8,2,2),(8,3,2)]:
    x=F(1,2**m)
    assert upper(x,j,d)<lower(x)
    print(m,j,d, 'PASS', 'gap', lower(x)-upper(x,j,d))
assert F(1,3)/(1-F(1,256)) < lower(F(1,64))
assert pow(2,10,11)==1 and pow(2,8,11)==3 and pow(2,7,11)==7 and pow(2,2,11)==4
for t in range(4,401,4):
    assert pow(2,t,10)==6
for m in range(6,2001,2):
    if m%10==6: assert (pow(2,m+2,11)-3)%11==0
    if m%3==0 and m>=8:
        if m%4==2: assert (pow(2,m+3,5)-7)%5==0
        if m%10==4: assert (pow(2,m+3,11)-7)%11==0
        if m%10==8: assert (pow(2,m+4,11)-15)%11==0
for r in (3,7,11,13,17,19,23,29,31):
    z=1; k=0
    while True:
        k+=1; z=z*r%5
        if z==1: break
    assert k<=4
    for u in range(20): assert any(pow(r,u+j,5)==1 for j in range(k))
print('PASS leaf budget, modular identities, period checks')

# Every case of the uniform period obstruction: finite residue states, not a scan of indices.
for tmod in range(4):
    G5=pow(2,tmod or 4,5); G3=pow(2,tmod or 4,3)
    for rmod in (1,3,5,7,9,11,13,17,19,23,29):
        # actual odd prime residues modulo 30: exclude multiples of 3/5 except 3,5.
        if rmod%3==0 and rmod!=3 or rmod%5==0 and rmod!=5: continue
        def bad(u):
            m5=G5*pow(rmod,u,5)%5; m3=G3*pow(rmod,u,3)%3
            m10=2*(3*m5%5)
            return m3==2 or m5==4 or m10==6 or (m3==0 and m10 in (4,8))
        length=2 if tmod%2 else 4
        for u in range(1,21): assert any(bad(u+j) for j in range(length)), (tmod,rmod,u)
print('PASS uniform three-step bound residue checks')
