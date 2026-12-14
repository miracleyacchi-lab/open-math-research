# Reuse the previously saved exact cutoff bound, before its top-level case runs.
from pathlib import Path
import sys
base_path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent / "even-parity-local-dyadic-20261214" / "even_branch.py"
source = base_path.read_text()
exec(compile(source.split("remaining_s=[]", 1)[0], str(base_path), "exec"))
from functools import lru_cache
from collections import Counter
for s in [11,23,29,47,59]:
    bound,D,parents,leaves=forest(s)
    # Every tree must respect given assignments and known roots.
    roots={13}; required={3:s,7:13};
    if s in (29,47,59):required[19]=37
    if s in (47,59):required[31]=61
    if s==59:required[79]=157
    # assume those assignments derived by earlier exact bounds, recheck sequentially.
    mm={3:s,7:13}
    for p,q in required.items():
        if p in mm:continue
        c=bound(mm,roots,[(p,q)]);assert c<2,(s,p,q,float(c)); print("forced",s,p,q,up9(c),flush=True); mm[p]=q
    mandatory=set(required)|set(required.values())
    opt={}; choices={}; idx={p:i for i,p in enumerate(leaves)}
    for q,sd in D.items():
        labels=set(sd)|{q}
        if 13 in labels and q!=13:continue
        if any(p in sd and sd[p]!=r for p,r in required.items()):continue
        if any(p in labels and r not in labels for p,r in required.items()):continue
        if any(r in labels and p not in sd for p,r in required.items()):continue
        mask=sum(1<<idx[p] for p in leaves if p in labels)
        assert mask
        f=prod(F(p+1,p) for p in labels)*(1 if q==13 else T)
        if f>opt.get(mask,F(0)):opt[mask]=f;choices[mask]=q
    per=[[] for p in leaves]
    for mask,f in opt.items():
        for i in range(len(leaves)):
            if mask>>i&1:per[i].append((mask,f))
    must=sum(1<<idx[p] for p in leaves if p in mandatory)
    @lru_cache(None)
    def best(avail):
        if not avail:return F(1)
        i=(avail&-avail).bit_length()-1
        ans=F(0) if must>>i&1 else best(avail^(1<<i))
        for mask,f in per[i]:
            if mask&avail==mask:ans=max(ans,f*best(avail^mask))
        return ans
    val=scale*best((1<<len(leaves))-1)
    print('pack',s,'leaves',len(leaves),'masks',len(opt),'states',best.cache_info(),'upper',up9(val),flush=True)
