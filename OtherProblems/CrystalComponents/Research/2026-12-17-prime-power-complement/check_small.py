"""Complete component enumeration of all finite exceptional rows used in PROOF.md."""
from math import isqrt
from verify import Nval,K,tval
rows=[(x,3) for x in (5,6,8,9,10,18)]+[(x,4) for x in (5,6,8,10,18)]
for x,i in rows:
    n=Nval(x,i)-1
    pairs=[];divisors=0
    for a in range(3,isqrt(n)+1,2):
        if n%a:continue
        b=n//a;divisors+=1
        den=(a+1)*(b+1)
        if (a+b)**2%den==0:
            pairs.append((a,b,(a+b)**2//den))
    assert len(pairs)==1 and pairs[0][2]==x
    print(x,i,n,divisors,pairs)
print('PASS',len(rows))
