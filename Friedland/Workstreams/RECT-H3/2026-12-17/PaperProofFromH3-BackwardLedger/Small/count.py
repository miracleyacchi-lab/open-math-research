from collections import Counter
rows, ends = Counter(), Counter()
for a in range(13,25):
    for b in range(a,65):
        L=a+b-2; keys=set()
        for c in range(b+1,(a-1)*(b-1)):
            E=a*b*L//(L+c)
            k=('short-or-diagonal' if c<=L else 'early-long') if c<=L+4 else ('third' if E<=3*b else (5 if c<=2*L-6 else (6 if b<=34 else 7)))
            rows[k]+=1; keys.add((k,E))
        ends.update(k for k,E in keys)
assert sum(rows.values())==365855
assert [rows[k] for k in ('short-or-diagonal','early-long','third',5,6,7)]==[9064,2232,224761,26430,25726,77642]
for k,n in rows.items(): print(k,n,ends[k])
