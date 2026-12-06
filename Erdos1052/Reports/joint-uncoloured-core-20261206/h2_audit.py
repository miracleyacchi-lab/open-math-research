import json
D=(5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
R=(2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32)
def a_ok(a):
    return a%6 not in (3,5) and a%10!=5 and a%14!=7 and all(a%(2**(r+1))!=2**r for r in R)
def e_ok(e):
    return e>=41 and (e%2==0 or e%6==1) and all(e%(2*d)!=d for d in D) and e%8!=0 and all(e%l for l in (11497,18013,11071))
def odddiv(n):
    return (g for g in range(1,n+1) if n%g==0 and (n//g)%2)
a_checks=e_checks=0
for n in range(1,5001):
    if a_ok(n):
        for g in odddiv(n):
            assert a_ok(g)==(n%2==0 or (n//g)%6==1)
            a_checks+=1
    if e_ok(n):
        for h in odddiv(n):
            assert e_ok(h)==(h>=41 and (n%2==0 or (n//h)%6==1))
            e_checks+=1
print(json.dumps(dict(a_checks=a_checks,e_checks=e_checks),sort_keys=True))
