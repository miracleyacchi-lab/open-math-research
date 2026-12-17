from math import gcd

def seq(x, n):
    a, b = 0, 1
    T = [a, b]
    for i in range(1, n):
        a, b = b, (x-2)*b-a+1
        T.append(b)
    return T

def F(t):
    return t*(2*t-1)

assert all(F(t)==i*(i+1)//2 for i,t in enumerate(seq(0,1000)))
assert all(t==i*(i+1)//2 for i,t in enumerate(seq(4,1000)))
S={x:seq(x,16) for x in range(121)}
count=order=0
for p in range(5,121):
    for q in range(4,p):
        d=gcd(p,q)
        A,B=p//d,q//d
        e=gcd(p-4,q-4)
        for i in range(2,16):
            for j in range(i+1,17):
                a,b=F(S[p][i]),F(S[q][j])
                assert (A*a-B*b-(A*i*(i+1)//2-B*j*(j+1)//2))%d==0
                k=4*(j-i)*(i+j+1)*(i*(i+1)+j*(j+1)-1)
                assert (2*p*a-2*q*b+k)%e==0
                if q>=16 and p*i*(i+1)<=q*j*(j+1):
                    assert p*a<q*b
                    order+=1
                count+=1
print(dict(specialization_checks=2002,congruence_pairs=count,ordering_checks=order,status="PASS"))
