#!/usr/bin/env python3
"""Usage: python3 -B eleven.py ../first-gap-and-widthfree-third [eleven.log]
Outputs the full narrow interval list and seven upper exceptions on stdout.
Summaries go to stderr. No external Python modules. Node is required.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import json, subprocess, sys
assert __debug__ and len(sys.argv) in (2,3)

def frozen(name, digest):
    data = (Path(sys.argv[1])/name).read_bytes()
    assert sha256(data).hexdigest()==digest, name
    return data.decode("utf-8")

src = frozen("third.py","fb40b33958061044f1d03c06cd733cfce1db4f19f29c15887fed1706a881f945")
third = {"__name__":"third"}
exec(src,third)
src = frozen("nine-ten.py","b686583b94de1fe2414976d2d93a4f4447fc969e87c5b6a0a6fc16bd0f1d6ff7")
sector = {}
exec(src.split("special=[")[0],sector)
src = frozen("nine-ten.js","0d5a45b48f5d7a05e3b615af0aadb95fbbd95ef533758aa665d2d24a98ec0e95")
js = src.split("function runApp")[0] + """
function smaller(a,b,c){
    let t=c-(a+b-2),s=sieve(a,b,c,{steps:20});
    if(s==='fail')for(let rot=0;rot<a&&s==='fail';rot++)s=sieve(a,b,c,{steps:64,rot});
    if(s==='fail'&&['rep','mix'].includes(targeted(a,b,t).v))s='charged';
    if(s==='zero'||s==='fail')return 'rank';
    return s;
}
const triples=JSON.parse(require("fs").readFileSync(0,"utf8"));
console.log(JSON.stringify(triples.map(x=>smaller(...x))));
"""


def verdicts(triples):
    result = json.loads(subprocess.check_output(["node","-e",js],input=json.dumps(triples).encode()))
    assert len(result)==len(triples) and set(result)<={"rep","mix","charged","div","four","rank"}
    return result

def sector_ok(a,b,c):
    t=c-(a+b-2)
    answer=sector["fast"](a,b,t)
    if not answer: return False
    assert sector["check"](a,b,t,*answer)
    return True

a = 11
groups = defaultdict(list)
for b in range(a,70):
    L = a+b-2
    for c in range(L+3,(a-1)*(b-1)):
        E = a*b - (a*b*c+L+c-1)//(L+c)
        if E>3*b: groups[b,E].append(c)
rows = []
for b in range(a,70):
    L = a+b-2
    for E in range(3*b+1,(a*b-1)//2+1):
        r = a*b-E
        lo = max(L+3,(r-1)*L//(E+1)+1)
        hi = min((a-1)*(b-1)-1,r*L//E)
        if lo>hi: continue
        assert groups.pop((b,E))==list(range(lo,hi+1))
        c,gate,k,val = third["classify"](a,b,E,lo,hi)
        assert (c==0 and gate=="reduced") or lo<=c<=hi
        rows.append([a,b,E,lo,hi,c,gate,k,val])
assert not groups
triples = [(a,b,c) for _,b,E,lo,hi,c,gate,k,val in rows if gate=="rank"]
it = iter(verdicts(triples))
totals = Counter()
targets = []
for row in rows:
    _,b,E,lo,hi,c,gate,k,val = row
    if gate=="rank":
        gate=next(it)
        if gate=="rank":
            if sector_ok(a,b,c): gate="sector"
            else: targets.append((a,b,c,E))
        row[6]=gate
    totals[gate]+=1
    print(*row)
assert len(targets)==912
print("narrow",len(rows),sum(row[4]-row[3]+1 for row in rows),sorted(totals.items()),file=sys.stderr)
if len(sys.argv)==3:
    result=[tuple(map(int,line.split())) for line in Path(sys.argv[2]).read_text().splitlines()]
    assert [t[:4] for t in result]==targets
    for A,b,c,E,seed,lag,peak,cols in result:
        L = a+b-2
        f = E-L
        assert cols==c*f and 1<=seed<=12 and 0<peak<=3000
        assert lag==min(6*f,(max(6,(f-L+9)//2) if f>=L-3 else 0)+(seed-1)*(f//4+1))
    print("certificate index",len(result),sum(t[7] for t in result),max(t[6] for t in result),
          sorted(Counter(t[4] for t in result).items()),file=sys.stderr)

wide=[]
for b in range(70,600):
    L=b+9
    for c in range(L+3,2*L-5):
        E=(11*b*L)//(L+c)
        assert E>3*b
        wide.append((11,b,c))
totals=Counter()
pending=[]
digest=sha256()
for (a,b,c),gate in zip(wide,verdicts(wide)):
    if gate=="rank":
        if sector_ok(a,b,c): gate="sector"
        else:
            gate="ladder"
            pending.append((a,b,c))
            print(a,b,a*b-(a*b*c+a+b+c-3)//(a+b+c-2),c,c,c,gate,0,0)
    totals[gate]+=1
    digest.update(f"{a} {b} {c} {gate}\n".encode())
assert pending==[(11,78,92),(11,108,121),(11,110,123),(11,181,196),(11,183,198),(11,185,200),(11,231,244)]
print("wide",len(wide),sorted(totals.items()),digest.hexdigest(),file=sys.stderr)
