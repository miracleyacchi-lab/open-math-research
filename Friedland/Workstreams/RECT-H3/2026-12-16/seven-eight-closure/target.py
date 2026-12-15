"""Generate maximum-c all strict tuples above E=2b, a=7,8, b<=77."""
for a in (7,8):
    for b in range(a,78):
        L=a+b-2
        for E in range(2*b+1,(a*b)//2+1):
            r=a*b-E
            lo=max(L+1,(r-1)*L//(E+1)+1)
            hi=min((a-1)*(b-1)-1,r*L//E)
            if lo<=hi: print(a,b,hi)
