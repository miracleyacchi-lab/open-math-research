"""Resume the verified production order, split only on logged memory failures."""
import re, subprocess, sys
from pathlib import Path
root=Path(sys.argv[1])
src=Path(sys.argv[2])
logroot=Path(sys.argv[3])
launcher=root/'replay-grouped-resumable.sh'
canonical=root/'production-grouped.order'
active=root/'remaining-production.order'
log=root/'grouped-continue.log'
pattern=re.compile(r'^CenteredGroupA(\d+)B(\d+)N(\d+)$')
def make(a,b,n):
    name=f'CenteredGroupA{a:02}B{b:03}N{n:02}'
    target=src/(name+'.lean')
    if not target.exists():
        target.write_text(f'''import CenteredGroupedWidthRange

namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 24000000
theorem group_{a}_{b}_{n}_ok : checkGroupedRange {a} {b} {n}=true := by decide +kernel
#print axioms group_{a}_{b}_{n}_ok
end RectangularH3.Centered.ResidueGridAudit
''')
    return name
def passed(n):
    files=[logroot/(n+ext) for ext in ('.strict','.kernel')]
    return all(f.exists() and 'exit=0' in f.read_text() for f in files)
def splitmem(n):
    detail=(logroot/(n+'.log'))
    if not detail.exists() or not re.search(r'excessive memory consumption|out of memory|memory limit',detail.read_text(),re.I):return None
    a,b,k=map(int,pattern.fullmatch(n).groups())
    if k==1:return None
    x=k//2
    return [make(a,b,x),make(a,b+x,k-x)]
order=(active if active.exists() else canonical).read_text().splitlines()
with log.open('a',buffering=1) as out:
    while True:
        order=[n for n in order if not passed(n)]
        if not order:
            print('COMPLETE',file=out);break
        names=splitmem(order[0])
        if names:
            print('SPLIT memory:',order[0],*names,file=out)
            order=names+order[1:]
        active.write_text('\n'.join(order)+'\n')
        result=subprocess.run(['bash',str(launcher),str(active)],stdout=out,stderr=out)
        if result.returncode not in (0,53,55):sys.exit(result.returncode)
        order=[n for n in order if not passed(n)]
        if result.returncode!=0 and (not order or not splitmem(order[0])):sys.exit(result.returncode)
