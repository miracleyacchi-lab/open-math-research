"""Replay the pinned deterministic generator with a provably equivalent
first eligible tail search. Hash printed by the generator is the mask hash."""
from pathlib import Path
from hashlib import sha256
import sys
gen,src=sys.argv[1:3]
data=Path(gen).read_bytes()
assert sha256(data).hexdigest()=='5404efef1a02ceba185d01b6bdebe7b6158a126d6186c540a7547be7fd2d09b0'
s=data.decode()
left=s.index('        for tc in range(T[1]+1):')
right=s.index('        if found:break',left)
s=s[:left]+'''        # First tail with sufficient upper weight (possibly Q+1).
        lo,hi=0,T[1]+1
        while lo<hi:
            mid=(lo+hi)//2
            if ch+interval(T[0],T[1],mid)[1]>=need: hi=mid
            else: lo=mid+1
        tc=lo
        # Tail endpoint parity is tc*T[0] mod 2.
        if T[0]%2: tc+=(need-ch-tc)%2
        elif (need-ch)%2: continue
        if tc>T[1]:continue
        tests+=1
        tl,th=interval(T[0],T[1],tc)
        if cl+tl>need:continue
        x=max(cl,need-th)
        assert (ch-x)%2==0 and x<=min(ch,need-tl)
        for data,amount,nn,hi in ((C,x,cc,ch),(T,need-x,tc,th)):
            for i in positions(data[1],nn,(hi-amount)//2):bits|=1<<(data[2]+data[3]+i)
        found=True
'''+s[right:]
sys.argv=[sys.argv[0],src]
exec(compile(s,'verified_token_interval_generator.py','exec'),{})
