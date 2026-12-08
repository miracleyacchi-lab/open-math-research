"""Independent exact modular/skeleton controls using only the standard library."""
from itertools import product
from math import isqrt
import json

# Directly enumerate all start residues, using actual 2^h for h=1,3.
words=0
for n in range(12):
    for hs in product((1,3), repeat=n):
        for start in (1,2,3):
            x=start; history=[x]
            for h in hs:
                x=((1<<h)*x-1)%5
                if x not in (1,2,3): break
                history.append(x)
            else:
                words+=1
                assert all(x<=y for x,y in zip(history,history[1:]))
                runs=[]
                for h in hs:
                    if not runs or runs[-1]!=h: runs.append(h)
                assert len(runs)<=4
# All odd-residue mixed periodic words up to length 12, all possible input residues.
period_checks=0
for n in range(2,13):
    for hs in product((1,3), repeat=n):
        if len(set(hs))==1: continue
        for start in (1,2,3,4):
            x=start
            for h in hs*3:
                x=((1<<h)*x-1)%5
                if x in (0,4): break
            else: raise AssertionError((hs,start))
            period_checks+=1
# Genuine local counterexample to same-residue-height constancy, trial division only.
path=[37591,75181,2405791,4811581,153970591]
for x,y,h in zip(path,path[1:],(1,5,1,5)):
    assert y==2**h*x-1 and y%15==1
for p in [19,37,127]+path:
    assert all(p%d for d in range(2,isqrt(p)+1))
assert 37591+1==8*37*127
assert 37+1==2*19 and 19+1==4*5 and 127+1==128
print(json.dumps({'residue_words':words,'three_copy_mixed_word_checks':period_checks,'fixture_primes':8},sort_keys=True))
