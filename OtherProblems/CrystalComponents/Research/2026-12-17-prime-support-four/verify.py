"""Finite diagnostics for the prime-support lemmas, not a full conjecture search."""
from math import gcd, isqrt

def t_seq(p,n):
    out=[0,1]
    while len(out)<=n:out.append((p-2)*out[-1]-out[-2]+1)
    return out

def T_seq(p,n):
    L=[0,1]
    while len(L)<=n//2+1:L.append((p-2)*L[-1]-L[-2])
    return [0]+[L[m//2] if m%2==0 else L[m//2]+L[m//2+1] for m in range(1,n+1)]

def pow2(x):return x>0 and x&(x-1)==0

def expected(p,m):
    if m in (1,2):return True
    if p==4:return m%2==0 and pow2(m)
    if p%2==0:return m==4 and pow2(p-2)
    return (m==3 and pow2(p-1)) or (p==5 and m==6)

counts={'specializations':0,'factorizations':0,'power_of_two_classifications':0,'growth_inequalities':0,'small_D1_cases':0,'cubic_prime_power_exception_cases':0}
for i,t in enumerate(t_seq(0,400)):
    assert 2*t-1 == (i if i%2 else -(i+1));counts['specializations']+=1
for p in range(4,301):
    t=t_seq(p,120);T=T_seq(p,121)
    for m in range(1,122):
        assert pow2(T[m])==expected(p,m),(p,m,T[m]);counts['power_of_two_classifications']+=1
    for i in range(2,121):
        assert t[i]==T[i]*T[i+1] and gcd(T[i],T[i+1])==1
        if i>=3:assert T[i]>1 and T[i+1]>1
        counts['factorizations']+=1
        if p>=5 and i>=3:
            k=2*t[i]-1
            assert k>p*(i+1)
            if i>=4:assert k>p*(i-1)**2 and k>2*p*(p-1)
            if i>=5:assert k>p**3
            counts['growth_inequalities']+=1
for p,q in [(5,4),(6,4),(6,5),(7,5)]:
    k=2*t_seq(p,3)[3]-1;N=p*k*(k+1)
    tt=t_seq(q,20)
    candidates=[q*(2*t-1)*2*t for t in tt[4:]]
    assert N not in candidates and candidates[-1]>N
    counts['small_D1_cases']+=1
for p in (9,27):
    assert 88%(3*p+1)!=0;counts['cubic_prime_power_exception_cases']+=1
assert 3*81+1>88
print(counts,'PASS')

def factor(n):
    f={};d=2
    while d*d<=n:
        while n%d==0:
            f[d]=f.get(d,0)+1;n//=d
        d=3 if d==2 else d+2
    if n>1:f[n]=f.get(n,0)+1
    return f

def component_pairs(n):
    a_all=[];crystal=[]
    for a in range(3,isqrt(n)+1,2):
        if n%a:continue
        b=n//a;a_all.append((a,b));den=(a+1)*(b+1)
        if (a+b)**2%den==0:crystal.append((a,b,(a+b)**2//den))
    return a_all,crystal

rows=[(6,3),(9,3),(18,3),(10,4),(5,5),(5,6)]
for p,i in rows:
    t=t_seq(p,i)[i];k=2*t-1;N=p*k*(k+1)
    a_all,crystal=component_pairs(N-1)
    assert len(crystal)==1 and crystal[0][2]==p
    print(dict(parameter=p,index=i,N=N,N_factorization=factor(N),n=N-1,n_factorization=factor(N-1),all_pairs=a_all,crystal=crystal))
print('six_row_exclusion=PASS')
for p in range(5,9):
    k=2*t_seq(p,4)[4]-1
    for v in range(5,p+1,2):
        if p%v:continue
        for u in range(3,v,2):
            assert k%u!=0 or gcd(u,v)!=1
print('small_support_inclusion_cases=PASS')
