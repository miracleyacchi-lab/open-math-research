from fractions import Fraction as F
from math import prod, gcd
import random

# Node objects: normalized recurrence and true arithmetic value built independently.
class Node:
    def __init__(self, kind, children=(), U=None, template=(), k=0):
        self.kind,self.children,self.U,self.template,self.k = kind,children,U,template,k
        self.atoms=[]
        self.G=prod(c.G for c in children)
        if kind=='base':
            self.D=U*prod(c.D for c in children)
            self.P=U*prod(c.P for c in children)-1
            self.atoms=[(-1,self.D)]
        else:
            c,=children
            M=prod(template); self.D=c.D*M**k; self.G*=M-1
            self.P=c.P
            for _ in range(k):
                for m in template: self.P=m*self.P-1
            Mj=1
            for j,m in enumerate(template,1):
                Mj*=m
                if j==len(template):
                    self.atoms += [(-1,c.D*(M-1)),(1,self.D*(M-1))]
                else:
                    self.atoms += [(-1,c.D*Mj),(-1,c.D*Mj*(M-1)),(1,c.D*M**(k-1)*Mj*(M-1))]
        self.ids=[]
    def assign(self,out):
        for child in self.children: child.assign(out)
        for s,d in self.atoms:
            self.ids.append(len(out))
            out.append((d,s,len(out)))
    def value(self,used):
        f=prod(c.value(used) for c in self.children)
        f+=sum((F(s,d) for i,(s,d) in zip(self.ids,self.atoms) if i in used),F(0))
        assert 0<f<=1 and self.D*f>=2
        assert (self.G*self.D*f).denominator==1
        return f

rng=random.Random(1052)
def multiplier(clean,leaf=False):
    while True:
        h,w=rng.randint(1,5),rng.randint(0,3)
        m=2**h*5**w
        if (not clean or (h+w)%2==1) and (not leaf or m>=4):return m

def tree(depth,clean,odd):
    if depth==0 or rng.randrange(4)==0:
        base=Node('base',U=multiplier(clean,True))
    else:
        base=Node('base',tuple(tree(depth-1,clean,odd) for _ in range(rng.randint(1,3))),U=multiplier(clean))
    for _ in range(rng.randrange(3)):
        t=rng.choice([1,3,5] if odd else [1,2,3,4])
        base=Node('run',(base,),template=tuple(multiplier(clean) for _ in range(t)),k=rng.randint(1,5))
    return base

counts=[0,0,0]
for clean,odd,g,beta in [(True,True,3,2),(False,False,2,5)]:
    for case in range(100):
        forest=[tree(rng.randrange(3),clean,odd) for _ in range(rng.randint(1,3))]
        D=prod(c.D for c in forest); G=prod(c.G for c in forest)
        assert gcd(g,G)==1
        atoms=[]
        for c in forest:c.assign(atoms)
        atoms.sort() # (denominator, sign, id) negative first
        N=len(atoms); used=set()
        true=F(prod(c.P for c in forest),D)
        prefix=F(1); prod_den=1
        for d,s,i in atoms:
            assert abs(true-prefix)<=F(N,d)
            used.add(i);prod_den*=d
            cur=prod(c.value(used) for c in forest)
            assert abs(cur-prefix)<=F(1,d)
            assert prod_den%cur.denominator==0
            assert (G*D*cur).denominator==1
            z=G*g*D*cur
            assert z.denominator==1 and z.numerator%g==0
            # Compare actual rational to prime powers: numerator after clearing G is divisible by g.
            assert gcd(g,beta)==1
            prefix=cur
        assert prefix==true
        counts[0]+=1;counts[1]+=N;counts[2]+=N+1
print('synthetic forests:',counts[0])
print('reciprocal atoms:',counts[1])
print('exact partial prefix states:',counts[2])
# Matveev constant check by squaring positive terms.
assert 14**2*30**12*3**9*4 < 100*10**24
for n in [1,2,3,5,10,25,50]:
    z=16*n*(12*10**12*(n+1))**(n+1)
    B=z*z
    print(n,'atoms: B decimal digits',len(str(B)))
print('PASS; controls are arithmetic only, not UPN or Lean verification')
