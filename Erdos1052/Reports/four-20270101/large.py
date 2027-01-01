from sparse import *
def allowed(r,n,absent):
    if r in absent or r%3!=1 or not prime(r):return False
    m=r+1
    while m%2==0:m//=2
    for q in range(3,m+1,2):
        if m%q:continue
        if q>=n:break
        if q*q<=m and m%(q*q)==0:return False
        if q!=5 and not allowed(q,n,absent):return False
        m//=q
    return True
for n in [132,1000,10000]:
    B=sum(loghi(p)+up(p,n) for i in range(4,19) if prime(p:=2**i-1))+F(4,2**18)
    A=B+F(2*n,(n-1)**2)+F(1,n*n)+F(1,2**20)+loghi(3)+loghi(5)+loghi(7)
    print('base',n,int(A*10**6)+1)
    for absent in [(13,19,79),(13,19)]:
        table={m:F(2,1000) for m in [1,2,3]}
        for r in range(13,1001,2):
            m=int((r+1)%5==0)+2*int((r+1)%7==0)
            if m and allowed(r,n,absent):table[m]=max(table[m],loghi(r)+up(r,n))
        print(absent,[int(x*10**6)+1 for x in table.values()],int((A+max(table[1]+table[2],table[3]))*10**6)+1)
