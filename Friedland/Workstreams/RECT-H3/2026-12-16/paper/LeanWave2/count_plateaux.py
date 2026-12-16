#!/usr/bin/env python3
"""Resource planning only: exact cardinalities of the narrow atlas before/after
endpoint compression. Does not check any witness or rank.
"""
from collections import defaultdict

def verify():
    buckets = defaultdict(set)
    counts = defaultdict(int)
    for a in range(13,25):
        for b in range(a,65):
            L = a+b-2
            upper = (a-1)*(b-1)
            for c in range(max(b+1,L+5),upper):
                r = (a*b*c+L+c-1)//(L+c)
                if a*b-r <= 3*b:
                    continue
                region = 'lower' if c <= 2*L-6 else ('upper34' if b <= 34 else 'upper35')
                buckets[region].add((a,b,r))
                counts[region] += 1
    for k in ('lower','upper34','upper35'):
        print(k, 'formats', counts[k], 'rank endpoints', len(buckets[k]), 'saved', counts[k]-len(buckets[k]))
    assert sum(counts.values())==26430+103368
if __name__ == '__main__':
    verify()
