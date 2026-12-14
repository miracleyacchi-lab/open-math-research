"""Make a reproducible mixed working directory for already checked proofs.
No existing .ok, .olean or source is changed. A case must select exactly
one compatible version of each import throughout its closure.
"""
import argparse,json
from pathlib import Path
from band_receipts import prepare,HERE,hashed
from number_audit import verify

def select(ref,base,alternatives):
    if set(base['verified']) & set(base['pending']):raise ValueError('Inconsistent base')
    if set(base['verified']) | set(base['pending']) != set(ref['modules']):raise ValueError('Missing source')
    if base['sources']!=alternatives['base']:raise ValueError('Incompatible records')
    selected={}
    for n,r in alternatives['modules'].items():
        if r['original']!=ref['modules'][n] or r['leanchecker'] is not True:raise ValueError(n)
        if n in base['pending']:selected[n]=r
    return selected

def link(f,d):
    if not f.is_file():raise FileNotFoundError(f)
    q=d/f.name
    if q.is_symlink() and q.resolve()==f.resolve():return
    if q.is_symlink() or q.exists():raise ValueError('Conflicting source '+str(q))
    q.symlink_to(f.resolve())

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ('originals','numbers','bands','output'):ap.add_argument(k,type=Path)
    ap.add_argument('--helpers',nargs='+',type=Path,required=True)
    a=ap.parse_args()
    prior=HERE.parent/'records/integration/square_groups'
    base_path=prior/'number_sources.json'
    ref=json.loads(base_path.read_bytes())
    old=json.loads((prior/'number_receipts.json').read_bytes())
    if hashed(base_path)!=old['sources']:raise ValueError('Stale base')
    record=prior/'band_receipts.json'
    alts=json.loads(record.read_bytes())
    if prepare(a.originals,a.bands,a.helpers,alts['modules'])!=alts:
        raise ValueError('Alternative proofs changed')
    selected=select(ref,old,alts)
    newref=json.loads(base_path.read_bytes())
    work=a.output/'numbers'
    meta=a.output/'catalog'
    for folder in [work,meta]:folder.mkdir(parents=True,exist_ok=True)
    for f in a.numbers.iterdir():
        if f.stem in selected or f.suffix not in {'.lean','.olean','.ok','.kernel','.log','.json'}:continue
        if f.stem in ref['modules'] and f.stem not in old['verified']:continue
        if f.is_file():link(f,work)
    for name,row in selected.items():
        for ext in ['.lean','.olean','.log','.ok','.kernel']:link(a.bands/(name+ext),work)
        newref['bytes']+=row['bytes']-ref['modules'][name]['bytes']
        newref['modules'][name]={'source':row['source'],'bytes':row['bytes']}
    for n in ('ColumnBands','InverseBands','ChunkDot','TargetChunks'):
        if n not in alts['helpers']:continue
        for ext in ('.olean','.lean'):
            link(next(p/(n+ext) for p in a.helpers if (p/(n+ext)).exists()),work)
    link(prior/'seed_sources.json',meta)
    newref['variants']=hashed(record)
    newref['base']=old['sources']
    newpath=meta/'number_sources.json'
    newpath.write_text(json.dumps(newref,indent=2,sort_keys=True)+'\n')
    # The previous receipts refer only to unchanged names. Still compare all
    # bytes and require a fresh axiom audit for each new or changed name.
    old=dict(old,sources=hashed(newpath))
    merged=verify(newpath,work,old)
    for name,row in selected.items():
        if any(merged['verified'][name][k]!=row[k] for k in ('source','olean','axioms','replay')):
            raise ValueError('Alternative mismatch '+name)
    path=meta/'number_receipts.json'
    path.write_text(json.dumps(merged,indent=2)+'\n')
    summary=dict(source_catalog=hashed(base_path),standard=hashed(prior/'number_receipts.json'),
        alternative=hashed(record),selected=sorted(selected),mixed_catalog=hashed(newpath),
        mixed_receipts=hashed(path),verified=len(merged['verified']),pending=merged['pending'],
        unchanged=len(old['verified']))
    if set(merged['verified'])!=set(old['verified'])|set(selected):raise ValueError('Unregistered proof')
    (meta/'combined.json').write_text(json.dumps(summary,indent=2)+'\n')
    print('Distinct numeric targets',len(merged['verified']),'pending',len(merged['pending']),'variants',sorted(selected))
def checked_catalog(other):
    base=HERE.parent/'records/integration/square_groups'
    if not other:return base
    if not (base/'combined.json').is_file():raise ValueError('Missing reference for mixed inputs')
    stored=json.loads((base/'combined.json').read_bytes())
    for file,key in ((base/'number_sources.json','source_catalog'),(base/'number_receipts.json','standard'),
                     (base/'band_receipts.json','alternative'),(other/'number_sources.json','mixed_catalog'),
                     (other/'number_receipts.json','mixed_receipts')):
        if hashed(file)!=stored[key]:raise ValueError('Different mixed verification record '+str(file))
    if hashed(other/'seed_sources.json')!=hashed(base/'seed_sources.json'):raise ValueError('Different seeds')
    return other

if __name__=='__main__':main()
