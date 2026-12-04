#!/usr/bin/env python3
"""Independent exact multiplicative-residue DP; no discrete logarithms.
A Fermat witness or small proper divisor alone is used to remove labels.
Surviving composite labels, if any, only enlarge the allowed set.
"""
import json
from math import isqrt
from audit import CASES

# Different sieve implementation from audit.py.
S = bytearray(b'\x01') * 1000
S[0:2] = b'\x00\x00'
for i in range(2, isqrt(999) + 1):
    if S[i]:
        S[i*i:1000:i] = b'\x00' * len(range(i*i, 1000, i))
PS = tuple(i for i in range(2, 1000) if S[i])

def keep(q):
    if q < 2 or q in (3, 5):
        return False
    for d in PS:
        if q % d == 0:
            return q == d
    return all(pow(b, q-1, q) == 1 for b in (2,3,5,7,11,13,17,19,23,29,31,37))

def canon(q, mask):
    q &= mask
    return q if q % 4 == 1 else (-q) & mask

def run(B,T):
    mask = (1 << T) - 1
    groups = {j: [] for j in range(2,T)}
    for w in range(B+1):
        for h in range(1,T):
            q = (1<<h)*5**w-1
            if (h+w)%2 == 0 or (w==0 and (h<3 or not S[h])) or not keep(q):
                continue
            g = max(2,h)
            r = canon(q,mask)
            assert r % (1<<g) == 1
            groups[g].append((r,w))
    states = {}
    for w0 in range(B+1):
        r = canon(3*5**w0, mask)
        states[r] = min(w0,states.get(r,B+1))
    peak, sizes = len(states), []
    for g, items in groups.items():
        # different candidate order (increasing w, then h)
        for u,w in items:
            old = tuple(states.items())
            for r,c in old:
                if c+w <= B:
                    t = r*u & mask
                    if c+w < states.get(t,B+1):
                        states[t]=c+w
            peak=max(peak,len(states))
        bitmask=(1<<(g+1))-1
        states={r:c for r,c in states.items() if r & bitmask == 1}
        sizes.append(len(states))
        if not states:
            break
    return {"B":B,"T":T,"candidates":sum(map(len,groups.values())),
            "terminal_group":g,"excluded":not states,"peak":peak,
            "layer_sizes":sizes,"minimum_cost":states.get(1)}

def main():
    rows=[run(B,T) for B,T in CASES]
    assert all(r['excluded'] for r in rows)
    c=run(36,40)
    assert c['minimum_cost']==33
    print(json.dumps({"exclusions":rows,"nonempty_control":[36,40,33]},indent=2))

if __name__=='__main__':main()
