from fractions import Fraction as F
from math import isqrt
B=4096
T=F(3,2)
def factor(n):
    ans={}; p=2
    while p*p<=n:
        while n%p==0:
            ans[p]=ans.get(p,0)+1;n//=p
        p+=1
    if n>1:ans[n]=1
    return ans
# Root closures built by descending child labels.
trees={}
for z in range(3,B+1,2):
    f=factor(z)
    if len(f)!=1:continue
    p=next(iter(f)); bases={p}; ratio=F(z+1,z); good=True
    for q,k in factor(z+1).items():
        if q==2:continue
        c=q**k
        if c not in trees:good=False;break
        b,r=trees[c]
        if bases&b:good=False;break
        bases|=b;ratio*=r
    if good and ratio<T:trees[z]=(bases,ratio)
# Enumerate unordered sets of disjoint root closures.
roots=sorted(trees); count=0; best=(F(0),()); upper=(F(0),())
def visit(i,bases,ratio,chosen):
    global count,best,upper
    count+=1
    if ratio>best[0]:best=(ratio,chosen)
    U=F(2*len(chosen),B-1)+F(8,3*(8192-2))
    cap=ratio/(1-U)
    if cap>upper[0]:upper=(cap,chosen)
    for j in range(i,len(roots)):
        z=roots[j];b,r=trees[z]
        if not bases&b and ratio*r<T:visit(j+1,bases|b,ratio*r,chosen+(z,))
visit(0,set(),F(1),())
assert len(trees)==69 and count==900
assert upper[0]==F(412216197120,275119558853)<F(2997,2000)<F(1024,683)
H=2**20
U=F(360,H-1)+F(77,H+1)
assert upper[0]+F(3,2)*U<F(1499,1000)
assert F(2999,2000)/(1+F(1,4096))>F(1499,1000)
assert [(2**t+1)//3 for t in [3,5,7,9]]==[3,11,43,171]
print('trees',len(trees),'forests',count,'prefix',best,'upper',upper,'mixed_tail',U,'PASS')
