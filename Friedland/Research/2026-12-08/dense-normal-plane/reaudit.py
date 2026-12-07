"""Reaudit prior derivative rank with correct RHS column ordering."""
from pathlib import Path
s=Path(__file__).with_name('prior.py').read_text()
a='.reshape(d,w,q,-1).sum(axis=1)[q:,:,:].reshape((d-q)*q,-1)'
b='.reshape(d,w,q*(d-q),q).sum(axis=1)[q:,:,:].transpose(0,2,1).reshape((d-q)*q,-1)'
assert s.count(a)==1
s=s.replace(a,b)
ns={'__name__':'prior_reaudit'}
exec(compile(s,'prior.py (corrected chart extraction)','exec'),ns)
cases=[(2,4,1,1),(3,5,1,1),(3,6,1,10),(3,6,1,2),(3,6,1,3),(4,4,1,1),(4,7,2,2),(5,5,1,1),(5,5,1,3),(6,6,1,1),(6,10,2,2),(6,10,3,3),(7,7,1,1),(8,8,1,1),(8,13,4,4),(4,5,1,2)]
count=0
for p in [1009,1013]:
    for d,b,h,u in cases:
        t=(d-1)*(b-1)+1-h
        r=ns['derivative'](d,b,t,p)
        if r is not None:count+=1;print('PASS corrected old differential',p,d,b,h,r,flush=True)
print('PASS',count,'corrected old differential ranks (repeats original fixture list)',flush=True)
