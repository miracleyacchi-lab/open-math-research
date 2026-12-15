#!/usr/bin/env python3
"""Usage: python3 -B narrow.py ../first-gap-and-widthfree-third [nine.log ten.log]
Outputs the full list of selected intervals and their gates on stdout.
Summaries go to stderr. No external Python modules. Node is required.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import json, subprocess, sys
assert __debug__ and len(sys.argv) in (2,4)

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
  for (let rot=0;rot<a;rot++){
    let out=sieve(a,b,c,{noMix:true,steps:64,rot});
    if(out==='rep') return 'rep';
    if(out!=='fail') break;
  }
  return 'rank';
}
const triples=JSON.parse(require("fs").readFileSync(0,"utf8"));
console.log(JSON.stringify(triples.map(x=>smaller(...x))));
"""

for a in [9,10]:
    groups = defaultdict(list)
    for b in range(a,65):
        L = a+b-2
        for c in range(L+2,(a-1)*(b-1)):
            E = a*b - (a*b*c+L+c-1)//(L+c)
            if E>3*b: groups[b,E].append(c)
    rows = []
    for b in range(a,65):
        L = a+b-2
        for E in range(3*b+1,(a*b-1)//2+1):
            r = a*b-E
            lo = max(L+2,(r-1)*L//(E+1)+1)
            hi = min((a-1)*(b-1)-1,r*L//E)
            if lo>hi: continue
            assert groups.pop((b,E))==list(range(lo,hi+1))
            c,gate,k,val = third["classify"](a,b,E,lo,hi)
            assert (c==0 and gate=="reduced") or lo<=c<=hi
            rows.append([a,b,E,lo,hi,c,gate,k,val])
    assert not groups
    triples = [(a,b,c) for _,b,E,lo,hi,c,gate,k,val in rows if gate=="rank"]
    verdicts = json.loads(subprocess.check_output(["node","-e",js],input=json.dumps(triples).encode()))
    assert len(verdicts)==len(triples) and set(verdicts)<={"rep","rank"}
    it = iter(verdicts)
    totals = Counter()
    targets = []
    for row in rows:
        _,b,E,lo,hi,c,gate,k,val = row
        if gate=="rank":
            gate=next(it)
            if gate=="rank":
                t = c-(a+b-2)
                answer = sector["fast"](a,b,t)
                if answer:
                    assert sector["check"](a,b,t,*answer)
                    gate="sector"
                else:
                    targets.append((a,b,c,E))
            row[6]=gate
        totals[gate]+=1
        print(*row)
    summary = [a,len(rows),sum(hi-lo+1 for _,b,E,lo,hi,c,gate,k,val in rows),
               sorted(totals.items())]
    if len(sys.argv)==4:
        result = [tuple(map(int,line.split())) for line in Path(sys.argv[a-7]).read_text().splitlines()]
        assert [t[:4] for t in result]==targets
        for A,b,c,E,seed,lag,peak,cols in result:
            L = a+b-2
            f = E-L
            assert cols==c*f and 1<=seed<=12 and 0<peak<=3000
            assert lag==min(6*f,(max(6,(f-L+9)//2) if f>=L-3 else 0)+(seed-1)*(f//4+1))
        summary.extend([sum(t[7] for t in result), max(t[6] for t in result),
                        sorted(Counter(t[4] for t in result).items())])
    print(*summary,file=sys.stderr)
