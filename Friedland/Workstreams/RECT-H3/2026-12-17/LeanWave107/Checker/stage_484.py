#!/usr/bin/env python3
"""Generate a lintable *fragment*, not an H3 submission. Sources are never edited."""
import argparse, hashlib, json, re, subprocess, sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
def sha(data):return hashlib.sha256(data).hexdigest()
def clean(m,s):
    s=re.sub(r'^#print axioms [^\n]+\n?', '', s,flags=re.M)
    s=s.replace('set_option linter.style.haveILetI false in\n','')
    if m=='EarlyPacketLadder97':
        s=s.replace('@[instance_reducible] noncomputable def pivotFintype97',
                    'noncomputable abbrev pivotFintype97')
    if m=='ThirdGapInterval484107':
        s=s.replace('set_option maxRecDepth 12000\n','')
        s=s.replace('/-- Third-gap pointwise','set_option maxRecDepth 12000 in\n/-- Third-gap pointwise')
    return s
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('official',type=Path,help='Left to Solve tree at pin.json')
    ap.add_argument('research',type=Path,help='open-math-research tree')
    ap.add_argument('out',type=Path,help='fresh scratch directory')
    ap.add_argument('--from-dir',type=Path,action='append',default=[],help='flat source folder(s) for changed or restored modules')
    a=ap.parse_args()
    pin=json.loads((HERE/'pin.json').read_text())
    lint=(a.official/'tools/lint.py').resolve()
    if sha(lint.read_bytes())!=pin['files']['tools/lint.py']['sha256']:raise SystemExit('unrecognized linter')
    records=[r.split('\t') for r in (HERE/'fragment484.map').read_text().splitlines()]
    sections=['import Mathlib','/- Arithmetic-family fragment only: not a solution declaration. -/']
    used=set(); raw=0; delta={}
    for m,h,rel in records:
        p=next((p for p in [a.research/rel,*[d/(m+'.lean') for d in a.from_dir]]
                if p.is_file() and sha(p.read_bytes())==h),None)
        if p is None:raise SystemExit('missing or changed source: '+m)
        b=p.read_bytes()
        if sha(b)!=h:raise SystemExit('concurrent source change: '+m)
        raw+=len(b)
        text=clean(m,b.decode('utf-8'))
        if m in ['EarlyPacketLadder97','ThirdGapInterval484107']:delta[m]=text
        for i in re.findall(r'^import\s+([\w.]+)',text,re.M):
            if i not in used and i.split('.')[0] not in {'Lean','Mathlib','Init','Std'}:
                raise SystemExit('missing or late local import: '+i)
        body=re.sub(r'^import [^\n]+\n?', '',text,flags=re.M).strip()
        sections.extend(['section',body,'end'])
        used.add(m)
    a.out.mkdir(parents=True,exist_ok=False)
    bodyfile=a.out/'Fragment484.lean'
    bodyfile.write_text('\n'.join(sections)+'\n',encoding='utf-8')
    for name,text in delta.items():
        (a.out/(name+'.lean')).write_text(text,encoding='utf-8')
    code=subprocess.run([sys.executable,'-I',str(lint),'--code',bodyfile.name],
                        cwd=a.out,text=True,capture_output=True)
    result=json.loads(code.stdout)
    if not (result.get('ok') and result['checked']==[bodyfile.name] and code.returncode==0):
        raise SystemExit(code.stdout+code.stderr)
    report=dict(sources=len(used),rawBytes=raw,fragmentBytes=bodyfile.stat().st_size,
                fragmentSha256=sha(bodyfile.read_bytes()),lintCodeOnly=result,
                localCopies={n:sha(t.encode('utf-8')) for n,t in delta.items()},
                compiledFlattened=False,officialCheck=False,proofOfH3=False)
    print(json.dumps(report,indent=2))
if __name__=='__main__':main()
