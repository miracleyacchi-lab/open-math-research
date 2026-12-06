"""Compact independent unrestricted-rank replay; not full local literal replay."""
import sys,json
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"component-reserve-flow"))
from residual import build
from verify import rank
for d in json.loads(Path(__file__).with_name("compact.json").read_text()):
    a,b,c,r,m,T=[d[k] for k in ("a","b","c","r","m","T")]
    assert sum(m)==r==(a*b*c+a+b+c-3)//(a+b+c-2)
    flow={(g,j):v for g,j,v in d["flow"]}
    for p in (1009,1013):
        for attempt in range(5):
            try:
                B,H,W,cd=build(a,b,c,m,T,p,attempt)
                assert cd==0
            except AssertionError:
                continue
            out=[]
            for eps in (0,1,2):
                J=np.vstack([np.hstack([(B[j,g]*(1 if (g,j) in flow else eps))%p if (j,g) in B else np.zeros((H[j],W[g]),dtype=np.int64) for g in range(b)]) for j in range(b)])
                out.append(rank(J,p))
            if out[0]==sum(W) and max(out[1:])==sum(W):
                print(a,b,c,r,p,sum(H),sum(W),out,flush=True)
                break
        else:
            raise AssertionError("rank failure")
