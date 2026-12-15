from residual_sieve import classify, FIRST_CUTOFF
for a in range(4,25):
    for b in (a,a+1,100,1000):
        if b<a: continue
        c=(a-1)*(b-1)
        L,R,E,got=classify(a,b,c)
        assert R==c+1 and E==L and "inclusive upper boundary" in got
assert FIRST_CUTOFF==10000
assert "explicit first-axis cutoff" in classify(10_000,10_000,10_001)[3]
assert "effective high-ratio sector" in classify(5,200,601)[3]
assert "full multibatch or small-axis upper gate" in classify(7,499,2987)[3]
print("exact inclusive ceilings and certified-gate membership: PASS")
