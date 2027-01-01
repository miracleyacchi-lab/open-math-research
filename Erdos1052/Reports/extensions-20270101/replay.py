"""Check all records and apply them to known inputs. Run without -O."""
from ast import literal_eval
from pathlib import Path
from extensions import factors,prod,gcd
known=(6,60,90,87360,146361946186458562560000)
count=0
edges=[]
for line in Path(__file__).with_name('results.txt').read_text().splitlines():
    l,h,v=line.split(" ",2)
    for a,b,m,f in literal_eval(v):
        assert b-a==int(l) and a<=int(h) and f==factors(m)
        assert (2**b+1)*prod(p**e+1 for p,e in f)==2**(b-a)*(2**a+1)*m
        count+=1
        for n in known:
            if n%(2**(a+1))==2**a and gcd(n,m)==1:
                z=n*2**(b-a)*m
                assert prod(p**e+1 for p,e in factors(z))==2*z
                edges.append((n,z))
assert count==43
print(count,edges)
