import json
from pathlib import Path
C = json.loads(Path(__file__).with_name("offset-patterns.json").read_text())
for a in range(5,9):
    for h in range(a):
        z=C[f"{a},{h}"]
        u,y=z["u"],z["ymin"]
        assert len(u)==a and sum(u)==h and all(abs(v)<=2 for v in u)
        expected= (4*(h-1))//a+1
        assert y=={(5,0):1,(5,2):2,(5,3):3}.get((a,h),expected)
        d=[u[i]+u[(i+1)%a] for i in range(a)]
        allowed=lambda i,g:g not in (i,(i+1)%a)
        assert min(a-2+y-d[i]-d[(g-1)%a] for i in range(a) for g in range(a) if allowed(i,g))>=2
        assert len(z["tree"])==a-1
        seen={0}
        for edge in z["tree"]:
            g,j=edge["targets"]; i,k=edge["donors"]
            assert g!=j and i!=k and abs(d[i]-d[k])==1
            assert all(allowed(s,r) for s in [i,k] for r in [g,j])
        for _ in range(a):
            for edge in z["tree"]:
                g,j=edge["targets"]
                if g in seen or j in seen: seen.update([g,j])
        assert seen==set(range(a))
print("26 exact owner-offset and unit-correction tree certificates PASS")
