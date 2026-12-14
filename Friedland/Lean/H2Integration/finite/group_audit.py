"""Bind project case receipts to the regenerated Lean sources and arithmetic imports.
--require-all additionally checks the two final Lean modules. Upstream acceptance is
always a separate operation.
"""
import argparse,json,re,sys,subprocess
from pathlib import Path
from group_cases import (ANCHOR,BASE,HERE,FLAGS,bundle,grouped,hashed,formats,
                         check_table,closure,endpoint)

def audit(d,w,catalog,need):
    keys,table=formats()
    check_table(d,table)
    ledger=HERE.parent/'records/integration'
    project=json.loads((ledger/'checked.json').read_bytes())['modules']
    index=json.loads((catalog/'seed_sources.json').read_bytes())
    numbers=json.loads((catalog/'number_receipts.json').read_bytes())
    ref=catalog/'number_sources.json'
    if hashed(ref)!=numbers['sources']:raise ValueError('Numeric references changed')
    if hashed(catalog/'seed_sources.json')!=json.loads(ref.read_bytes())['plan']:
        raise ValueError('Source reference changed')
    if set(keys)!=set(index['cases']):raise ValueError('Wrong case set')
    version=subprocess.check_output(['lean','--version'],text=True,cwd=d).strip()
    lock={p:hashed(HERE.parents[3]/p) for p in ('lean-toolchain','lake-manifest.json')}
    seen=set()
    groupnames=[]
    missing=set()
    entries={}
    numeric_ancestors={}
    for file in ('numeric61.json','marked61.json'):
        pages=json.loads((ledger/file).read_bytes())['pages']
        if set(pages)&set(numeric_ancestors):raise ValueError('Ambiguous numeric parent')
        numeric_ancestors.update(pages)
    used={}
    def validate(name,ks,source):
        f=d/(name+'.lean')
        rec=json.loads(f.with_suffix('.group.json').read_bytes())
        if f.read_text()!=source or rec.get('leanchecker') is not True:raise ValueError(name)
        deps=closure(d,w,source)
        if rec['inputs']!=dict(keys=ks,version=version,flags=FLAGS,project=lock,dependencies=deps):
            raise ValueError('Changed dependencies '+name)
        for k,ext in [('source','.lean'),('olean','.olean'),('axioms','.log'),('replay','.kernel')]:
            if hashed(f.with_suffix(ext))!=rec['outputs'][k]:raise ValueError(name+' '+k)
        subprocess.run([sys.executable,'-B',str(HERE.parent/'audit.py'),str(f),str(f.with_suffix('.log'))],
                       check=True,stdout=subprocess.DEVNULL)
        for dep,hashes in deps.items():
            if dep in project:
                r=project[dep]
                if not r['lean'] or r['source_sha256']!=hashes['source'] or r['olean_sha256']!=hashes['olean']:
                    raise ValueError('Project module '+dep)
                if not r['leanchecker']:missing.add(dep)
            elif dep in numbers['verified']:
                row=numbers['verified'][dep]
                if any(row[x]!=hashes[x] for x in ('source','olean')):raise ValueError(dep)
            elif dep in entries:
                if any(entries[dep]['digests'][x]!=hashes[x] for x in ('source','olean')):raise ValueError(dep)
            elif dep in numeric_ancestors:
                row=numeric_ancestors[dep]
                if row.get('leanchecker') is not True or any(row[x]!=hashes[x] for x in ('source','olean')):
                    raise ValueError('Numeric ancestor '+dep)
                if hashed(w/(dep+'.log'))!=row['axioms']:raise ValueError('Numeric audit '+dep)
                used[dep]={k:row[k] for k in ('source','olean','axioms','leanchecker')}
            else:raise ValueError('Unaccounted dependency '+dep)
        entries[name]={'cases':ks,'digests':rec['outputs'],'imports':len(deps)}
        return f.with_suffix('.log').read_text()
    for receipt in [d/(BASE+'.group.json'),*sorted(d.glob('SeedGroup*.group.json'))]:
        ks=json.loads(receipt.read_bytes())['inputs']['keys']
        if not ks or set(ks)&seen or len(set(ks))!=len(ks):raise ValueError(receipt)
        name=BASE if ks==[ANCHOR] else 'SeedGroup'+'_'.join(str(keys.index(k)) for k in ks)
        if receipt.name!=name+'.group.json':raise ValueError(receipt)
        walk='import PanelWalk\n' in (d/(name+'.lean')).read_text()
        segmented='import PanelSplit\n' in (d/(name+'.lean')).read_text()
        partition='def matchPivotRow ' in (d/(name+'.lean')).read_text()
        src=bundle(d,ANCHOR,w) if name==BASE else grouped(d,w,ks,walk,segmented,partition)
        log=validate(name,ks,src)
        for k in ks:
            i=keys.index(k)
            if index['cases'][k]['index']!=i or index['cases'][k]['parameters']!=list(table[i]):raise ValueError(k)
            if src.count('theorem verified_'+k+' : compactCheck '+str(i)+' :=')!=1:raise ValueError(k)
            if log.count(".Mark.verified_"+k+"' depends on axioms:")!=1:raise ValueError(k)
        seen.update(ks)
        groupnames.append(name)
    remaining=[k for k in keys if k not in seen]
    if need:
        if remaining or numbers['pending'] or missing:raise ValueError('Incomplete project verification')
        subprocess.run([sys.executable,'-B',str(ledger/'closure.py'),str(d),'PanelSound','--objects'],check=True)
        template=endpoint(keys)
        target=''.join('import '+n+'\n' for n in groupnames)
        target+=template[template.index('namespace '):template.index('theorem verified_')]
        target+=template[template.index('theorem all_cases'):]
        validate('SquareEndpoint',keys,target)
        guard=(catalog/'ReviewSquare.lean').read_text().replace('import SquareAssembly\n','import SquareEndpoint\n',1)
        if validate('ReviewSquare',keys,guard).count('OMA guard: ok')!=1:raise ValueError('Guard')
    return dict(mode='project only',direct_case_replays=len(seen),missing_cases=remaining,
                project_imports_without_leanchecker=sorted(missing),endpoints_checked=need,
                upstream_checked=False,numeric_ancestors=used,modules=entries)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('numbers',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--require-all',action='store_true')
    p.add_argument('--mixed',type=Path,help='Use the alternate catalog bound by combined.json')
    args=p.parse_args()
    from band_union import checked_catalog
    report=audit(args.work.resolve(),args.numbers.resolve(),checked_catalog(args.mixed),args.require_all)
    args.out.write_text(json.dumps(report,indent=2)+'\n')
    print('Case replays',report['direct_case_replays'],'of 61. Project dependencies still awaiting leanchecker:',
          len(report['project_imports_without_leanchecker']))
