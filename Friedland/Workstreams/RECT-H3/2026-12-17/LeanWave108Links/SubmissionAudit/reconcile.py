#!/usr/bin/env python3
"""Validate the observed research import graph without compiling any modules."""
import argparse, csv, hashlib, json, os, subprocess
from pathlib import Path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('deps',type=Path,help='topologically sorted DEPS.tsv from the certificate archive')
    ap.add_argument('--sources',action='append',type=Path,default=[],help='extra directory of matching source files')
    args=ap.parse_args()
    roots=[Path(x).resolve() for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    if not roots:raise SystemExit('set exact LEAN_PATH first')
    with args.deps.open() as f:rows=list(csv.DictReader(f,delimiter='\t'))
    ledger={r['module']:r for r in rows}
    if len(ledger)!=len(rows):raise SystemExit('duplicate module')
    paths={}; errors=[]; cache={}
    order={r['module']:i for i,r in enumerate(rows)}
    for r in rows:
        m=r['module']
        obj=next((root/(m+'.olean') for root in roots if (root/(m+'.olean')).is_file()),None)
        if obj is None:
            errors.append(m+': no resolved .olean');continue
        if sha(obj)!=r['observed_olean_sha256']:errors.append(m+': changed .olean')
        d=obj.parent
        candidates=[d,d/'src',d.parent/'src',d.parent,d/'deps',*args.sources]
        src=next((p/(m+'.lean') for p in candidates if (p/(m+'.lean')).is_file()),None)
        if src is None:
            errors.append(m+': unknown .lean');continue
        if sha(src)!=r['source_sha256']:errors.append(m+': changed .lean')
        paths[m]=obj.resolve(),src
    for m,(_,src) in paths.items():
        raw=subprocess.check_output(['lean','--deps',src],text=True).strip()
        actual={}
        for dep in raw.splitlines():
            p=Path(dep).resolve()
            if p.stem in ledger:
                actual[p.stem]=p
                if p.stem not in paths or paths[p.stem][0]!=p:
                    errors.append(f'{m}: unexpected local resolution of {p.stem}')
            else:
                if p not in cache:cache[p]=sha(p)
        imports=[x for x in ledger[m]['imports'].split(',') if x in ledger]
        if list(actual)!=imports:errors.append(f'{m}: changed local direct imports')
        if any(order[x]>=order[m] for x in imports):errors.append(f'{m}: invalid graph order')
    print(json.dumps(dict(sourceModules=len(rows),resolvedLocal=len(paths),externalDirectObjects=len(cache),
                         externalObjectMultiset=sorted(cache.values()),
                         reportedErrors=errors,declaredOrderVerified=not errors),indent=2))
    if errors:raise SystemExit(1)
if __name__=='__main__':main()
