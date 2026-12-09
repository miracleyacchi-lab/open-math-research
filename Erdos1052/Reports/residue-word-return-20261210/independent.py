# Independent implementation: group elements as full permutations;
# check all repeated-prefix translations in random words and exhaustive short words.
from itertools import product
from random import Random

def compose(f,g):return tuple(f[i] for i in g)
def check(word,p,initial=0):
    I=tuple(range(p));P=[I]
    for g in word:P.append(compose(g,P[-1]))
    if any(g[initial]==initial for g in P[1:]):return None
    checks=0
    for t in range(1,len(word)):
        L=0
        while t+L<len(word) and word[L]==word[t+L]:
            L+=1
            left=set(P[:L+1]);right=set(P[t:t+L+1]);union=set(P[:t+L+1])
            assert right=={compose(g,P[t]) for g in left}
            assert I in left and I not in right
            assert len(right)==len(left)
            assert len(union)>len(left)
            checks+=1
    return checks
n=c=0
for p in (2,3,4,5):
    G=[tuple((x+m)%p for x in range(p)) for m in range(p)]
    for L in range(1,7):
        for w in product(G,repeat=L):
            r=check(w,p)
            if r is not None:n+=1;c+=r
print('EXHAUSTIVE_TRANSLATIONS',n,c)
rng=Random(120610);n=c=0
for p in (3,5,7,11,13):
    G=[tuple((m*x-1)%p for x in range(p)) for m in range(1,p)]
    for _ in range(500):
        s=0;w=[]
        for j in range(rng.randrange(1,120)):
            g=rng.choice([g for g in G if g[s]!=0]);w.append(g);s=g[s]
        r=check(w,p);assert r is not None;n+=1;c+=r
print('AFFINE_PERMUTATIONS',n,c)
# Independent shift-discard identity for all finite residue count profiles.
n=0
for p in (3,5,7):
    for counts in product(range(4),repeat=p-1):
        N=sum(counts);m=min(counts)
        assert (p-1)*m<=N
        assert (p-2)*N<=(p-1)*(N-m)
        n+=1
print('SHIFT_PROFILES',n)
print('PASS: independent permutation and integer counting replay')
