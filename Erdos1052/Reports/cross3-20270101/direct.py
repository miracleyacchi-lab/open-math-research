from search import prime
def conflict(q,d):
    queue=[(p,[p]) for p in primes if p!=q and pow(2,d,p)==p-1]
    used={}
    for p,path in queue:
        if p in used:return used[p],path
        used[p]=path
        x=p+1
        while x%2==0:x//=2
        for r in primes:
            if x==1:break
            while x%r==0:
                if r!=q:queue.append((r,path+[r]))
                x//=r
    return None
primes=[p for p in [*range(3,100000,2),38048723] if prime(p)]
for q in primes:
    if q>100:break
    r=next((i for i in range(1,q) if pow(2,i,q)==q-1),None)
    if not r:
        print(q,0,'no order')
        continue
    for k in range(4):
        z=conflict(q,r*q**k)
        if z:
            c=1
            while pow(2,r,q**(c+1))==q**(c+1)-1:c+=1
            print(q,c+k-1,r*q**k,z)
            break
    else:print(q,'open')
