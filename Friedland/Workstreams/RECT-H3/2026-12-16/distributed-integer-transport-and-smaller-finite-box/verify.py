import json
from pathlib import Path
C=json.loads(Path(__file__).with_name("offset-patterns.json").read_text())
for a in range(5,9):
    for h in range(a):
        z=C[f"{a},{h}"]
        u,k,y=z["u"],z["k"],z["ymin"]
        assert len(u)==a and sum(u)==h and all(abs(x)<=2 for x in u)
        assert k in (-1,0,1) and y==4*h//a+1
        s=[u[i]+u[(i+1)%a] for i in range(a)]
        assert s[:4]==[k,k+1,k,k+1]
        assert min(a-2+y-s[i]-s[j] for i in range(a) for j in range(a) if i!=j)>=2
assert 900**3<165**4
assert 10**6>6000*165
assert 10**12>6*10**9*165
assert 800**12<10**36
print("26 exact offset certificates and numerical exponent constants PASS")
