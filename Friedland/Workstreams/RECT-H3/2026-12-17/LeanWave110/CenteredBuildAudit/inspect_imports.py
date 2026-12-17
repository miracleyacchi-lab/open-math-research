#!/usr/bin/env python3
"""Fingerprint a Lean research import DAG; no elaboration, no build and no proof claims."""
import argparse, hashlib, json, os, re, subprocess
from pathlib import Path
from functools import lru_cache
@lru_cache(None)
def digest(path):
    with path.open('rb') as f:
        h = hashlib.sha256()
        for chunk in iter(lambda:f.read(1<<20),b''):
            h.update(chunk)
    return h.hexdigest()
def signature(obj):
    return hashlib.sha256(json.dumps(obj,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def get(*args):
    return subprocess.check_output(args,text=True).strip()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('modules',nargs='+',help='flat, already-built research module name(s)')
    ap.add_argument('--mathlib',type=Path,required=True,help='pinned Mathlib checkout with its Lake packages')
    ap.add_argument('--baseline',type=Path,help='previous JSON; nonzero on changed terminal or stale edge')
    ap.add_argument('--sources',type=Path,action='append',default=[],help='extra source directories, if separate from object tree')
    a=ap.parse_args()
    roots=[Path(p).resolve() for p in os.getenv('LEAN_PATH','').split(os.pathsep) if p]
    if not roots: raise SystemExit('set LEAN_PATH to the exact path used at compile time')
    pin=json.loads(Path(__file__).with_name('pin.json').read_text())
    math=a.mathlib.resolve()
    lib=Path(get('lean','--print-prefix')).resolve()/'lib/lean'
    ver=get('lean','--version')
    if pin['lean'].split(':v')[-1] not in ver or get('git','-C',math,'rev-parse','HEAD')!=pin['mathlib']:
        raise SystemExit('pin mismatch')
    base=dict(lean=ver,mathlib=pin['mathlib'],manifest=digest(math/'lake-manifest.json'))
    local={}; active=set(); old=[]; ext={}
    def visit(obj):
        obj=obj.resolve()
        if obj.is_relative_to(lib) or obj.is_relative_to(math):
            name=('core/' if obj.is_relative_to(lib) else 'mathlib/')+obj.relative_to(lib if obj.is_relative_to(lib) else math).as_posix()
            if name not in ext:
                files={obj.name:digest(obj)}
                for suffix in ('.private','.server'):
                    part=obj.with_name(obj.name+suffix)
                    if part.is_file(): files[part.name]=digest(part)
                ext[name]=signature(files)
            return ext[name]
        m=obj.stem
        if m in active: raise SystemExit('cycle: '+m)
        if m in local:
            if local[m]['olean']!=digest(obj):raise SystemExit('ambiguous research module: '+m)
            return local[m]['key']
        active.add(m)
        d=obj.parent
        candidates=[d,d.parent/'src',d.parent,d/'deps',*a.sources] if d.name in ('obj','olean') else [d,d/'deps',d/'src',*a.sources]
        src=next((p/(m+'.lean') for p in candidates if (p/(m+'.lean')).is_file()),None)
        if src is None: raise SystemExit('no source for '+str(obj)+'; pass --sources DIR')
        deps=list(dict.fromkeys(Path(p).resolve() for p in get('lean','--deps',src).splitlines() if p))
        if src.stat().st_mtime_ns>obj.stat().st_mtime_ns or any(p.stat().st_mtime_ns>obj.stat().st_mtime_ns for p in deps):
            old.append(m)
        parts={p.name:digest(p) for p in (obj.with_name(obj.name+s) for s in ('.private','.server')) if p.is_file()}
        record={'source':digest(src),'bytes':src.stat().st_size,'olean':digest(obj),'parts':parts,
                'deps':[visit(p) for p in deps]}
        record['key']=signature([m,base,record])
        record['imports']=[p.stem for p in deps if not p.is_relative_to(lib) and not p.is_relative_to(math)]
        local[m]=record
        active.remove(m)
        return record['key']
    terminal={}
    for m in a.modules:
        if not re.fullmatch('[A-Za-z_][A-Za-z0-9_]*',m): raise SystemExit('flat module required')
        obj=next((p/(m+'.olean') for p in roots if (p/(m+'.olean')).is_file()),None)
        if obj is None: raise SystemExit('missing object: '+m)
        terminal[m]=visit(obj)
    out={'base':base,'terminal':terminal,'research':local,'external':ext,'newerInputs':sorted(set(old))}
    mismatch=False
    if a.baseline:
        baseline=json.loads(a.baseline.read_text())
        delta=[m for m,row in local.items() if row['key']!=baseline['research'].get(m,{}).get('key')]
        out['changedIncludingConsumers']=sorted(delta)
        mismatch=any(baseline['terminal'].get(m)!=k for m,k in terminal.items())
    print(json.dumps(out,indent=2))
    if mismatch:raise SystemExit(3)
if __name__=='__main__':main()
