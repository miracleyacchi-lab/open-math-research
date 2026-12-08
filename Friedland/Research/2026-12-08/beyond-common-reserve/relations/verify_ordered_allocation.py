"""Exact constructive checks for GLOBAL_ORDERED_ALLOCATION.md."""
from pathlib import Path
from itertools import product,permutations
import hashlib,json,random
HERE=Path(__file__).resolve().parent

def pack(initial,positive,ordinary):
    rows=[list(sorted(r,reverse=True)) for r in initial]
    assert all(r and len(set(r))==len(r) and r[-1]==0 for r in rows)
    N=sum(map(len,rows));d=len(positive)
    assert sum(positive)+sum(ordinary)==N and len(rows)<=N-d
    assert positive==sorted(positive) and all(c>=2 for c in positive)
    result=[]
    def active():return [i for i,r in enumerate(rows) if r]
    def take(i,k,out):
        out.extend((i,v) for v in rows[i][:k]);del rows[i][:k]
    for c in positive:
        N=sum(map(len,rows));ids=active();ell=len(ids);Np=N-c
        assert ell<=N-d and Np>=c*(d-1)
        t=max(0,ell-(Np-d+1))
        assert 0<=t<=min(c-1,ell)
        out=[]
        if t:
            selected=sorted(ids,key=lambda i:(len(rows[i]),i))[:t]
            assert sum(len(rows[i]) for i in selected)<=c
            for i in selected:take(i,len(rows[i]),out)
            if len({v for i,v in out})==1:
                i=next(i for i in active() if len(rows[i])>=2)
                take(i,1,out)
        else:
            i=next(i for i in active() if len(rows[i])>=2)
            take(i,2,out)
        while len(out)<c:
            i=active()[0]
            take(i,min(len(rows[i]),c-len(out)),out)
        assert len(out)==c and len({v for i,v in out})>=2
        assert sum(map(len,rows))==Np
        assert len(active())<=Np-(d-1)
        d-=1;result.append(out)
    for c in ordinary:
        out=[]
        while len(out)<c:
            i=active()[0]
            take(i,min(len(rows[i]),c-len(out)),out)
        result.append(out)
    assert not active()
    for i,row in enumerate(initial):
        assert [v for b in result for j,v in b if j==i]==sorted(row,reverse=True)
    return result

def partitions(n,maximum=None):
    if n==0:
        yield ()
        return
    if maximum is None:maximum=n
    for v in range(min(maximum,n),0,-1):
        for rest in partitions(n-v,v):yield (v,)+rest

count=0;maxN=0
for ten in (0,1):
 for eleven in range(5):
  pos=[6]*ten+[7]*eleven
  for nine in range(5):
   ordinary=[5]*nine
   N=sum(pos)+sum(ordinary)
   if not 1<=N<=35:continue
   for shape in partitions(N):
    if len(shape)>N-len(pos):continue
    pack([list(range(l)) for l in shape],pos,ordinary)
    count+=1;maxN=max(maxN,N)

rng=random.Random(20261208)
random_cases=0
for _ in range(300):
    pos=sorted(rng.choices([6,7],k=rng.randrange(1,35)))
    ordinary=[5]*rng.randrange(0,20)
    N=sum(pos)+sum(ordinary);ell=rng.randrange(1,N-len(pos)+1)
    lengths=[1]*ell
    for _ in range(N-ell):lengths[rng.randrange(ell)]+=1
    rows=[[0]+rng.sample(range(1,10000),l-1) for l in lengths]
    pack(rows,pos,ordinary);random_cases+=1

# Independently enumerate column assignments with the same row/block counts
# in small examples, and confirm the prescribed partition uniquely maximizes
# the vector of exponent sums. This does not use the greedy proof to compare.
lex_cases=0
examples=[([[0,1,2],[0],[0]], [2], [3]),
          ([[0,1,3],[0,2],[0,4]], [2,2], [3]),
          ([[0,2,5],[0,1,4],[0,3]], [2,3], [3]),
          ([[0,1,2,3],[0,4],[0],[0]], [2,3], [3])]
for rows,pos,ordinary in examples:
    alloc=pack(rows,pos,ordinary);G=len(alloc)
    counts=[[sum(i==j for j,n in b) for b in alloc] for i in range(len(rows))]
    perrow=[]
    for i,row in enumerate(rows):
        labels=tuple(sorted(row,reverse=True));words=[]
        bins=tuple(g for g in range(G) for _ in range(counts[i][g]))
        for bs in set(permutations(bins)):
            words.append(tuple((labels[k],bs[k]) for k in range(len(labels))))
        perrow.append(words)
    score_target=tuple(sum(n for i,n in b) for b in alloc)
    best=None;num_best=0;target_found=False
    for choice in product(*perrow):
        score=tuple(sum(n for rr in choice for n,gg in rr if gg==g) for g in range(G))
        if best is None or score>best:best=score;num_best=1
        elif score==best:num_best+=1
    assert best==score_target and num_best==1
    lex_cases+=1

report={'status':'PASS','exhaustive_partition_cases':count,'maximum_exhaustive_cells':maxN,
        'random_arbitrary_label_cases':random_cases,'independent_lexicographic_assignment_cases':lex_cases,
        'scope':'Finite controls of the general induction and unique-leading-term proof; local receiver hypotheses are separate.',
        'proof_sha256':hashlib.sha256((HERE/'GLOBAL_ORDERED_ALLOCATION.md').read_bytes()).hexdigest()}
(HERE/'ORDERED_ALLOCATION_CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
