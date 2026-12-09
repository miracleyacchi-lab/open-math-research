from math import gcd, lcm, prod
P=(3,5,7,11,13); M=lcm(*P,*(p-1 for p in P)); B=prod(P)

def prefixes(m,t,force=False):
    if gcd(m+t,B)!=1:return set()
    r=(pow(2,m+t,B)-1)%B
    if gcd(r,B)!=1:return set()
    if force:
        r=(2*r-1)%B
        if gcd(r,B)!=1:return set()
        initial=(t+1,2**(8-t)+2**(7-t),r)
    else:initial=(t,2**(8-t),r)
    stack=[initial];out=set()
    while stack:
        z,w,r=stack.pop();out.add(w)
        for n in range(z+1,9,2):
            s=(pow(2,n-z,B)*r-1)%B
            if gcd(s,B)==1:stack.append((n,w+2**(8-n),s))
    return out
stats={0:[0,0,0],1:[0,0,0]}
for m in range(0,M,4):
    if m%3==2 or m%5 not in (0,2,3):continue
    st=stats[m%3];st[0]+=1
    a=prefixes(m,1,True)
    if not a:continue
    st[1]+=1
    for t in (3,5,7):
        v=prefixes(m,t)|{0}
        a={s+w for s in a for w in v if s+w<256}
    if a:st[2]=max(st[2],max(a))
assert stats=={0:[3003,2160,255],1:[3003,2160,250]}
print('independent',M,stats,'PASS')
