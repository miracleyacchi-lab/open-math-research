"""One bounded, exact small-bank comparison, not a Lean proof or generator."""
import hashlib,json,sys,time
from pathlib import Path
p=Path(sys.argv[1]);q=1009
d=json.loads(p.read_bytes()); R=[dict(r) for r in d['rows']]
L={i for i in range(len(R))}; C=[set() for _ in R]
for i,r in enumerate(R):
    for j in r:C[j].add(i)
det,steps,updates,stored=1,0,0,0
N=sum(len(r) for r in R); peak=N
t=time.monotonic()
while L:
    if time.monotonic()-t>8: break
    i=min(L,key=lambda i:len(R[i]))
    if not R[i]: raise ArithmeticError(('singular row',steps))
    j=min(R[i], key=lambda j:len(C[j]))
    val=R[i][j]; det=det*val%q
    js=tuple(R[i].items()); is_=tuple(C[j])
    s=pow(val,-1,q)
    N-=len(js); stored+=len(js)+len(is_)-1
    for k in is_:
        if k==i:continue
        r=R[k]; f=r.pop(j)*s%q; N-=1
        for l,a in js:
            if l==j:continue
            updates+=1
            v=r.get(l,0); w=(v-f*a)%q
            if v:
                if not w: del r[l]; C[l].remove(k); N-=1
                else:r[l]=w
            elif w:r[l]=w; C[l].add(k);N+=1
    for l,_ in js:C[l].discard(i)
    C[j].clear();L.remove(i);steps+=1
    peak=max(peak,N)
print('inputSHA',hashlib.sha256(p.read_bytes()).hexdigest())
print(f'rows={len(R)} steps={steps} complete={not L} peak_nonzeros={peak} coeff_updates={updates} factor_nonzeros={stored} wall={time.monotonic()-t:.3f}s')
print('Only a numeric comparison; the nonzero modular pivots and all coefficient updates are unverified in Lean.')
