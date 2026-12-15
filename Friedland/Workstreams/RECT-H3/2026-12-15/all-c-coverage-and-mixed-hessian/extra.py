import json,sys
from last80 import one
cases=json.load(sys.stdin)
assert len(cases)==112
for row in cases:
    n,m,r=one(*row)
    print(*row,n,m,r,flush=True)
    assert n>0 and n==r
