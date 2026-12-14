"""Reconstruct the numerical imports of SquareAfterPanel from the archived data.

Existing products with receipts are matched by digest without computing new
inverses for their whole case. Only missing source files are written to out.
"""
from pathlib import Path
from emit_rows import HERE,decode,units,sha
from compact_units import render as unit
from sparse_dot import render as sparse_unit
from linear_dot import render as linear
from schur_rows import inputs,render as product
from product_windows import split as split_product
from windows import split as split_unit
from verify_panels import hashed
import json,argparse,re

def expand(plan,folder,out,expected=None,only=None):
    reference=json.loads(expected.read_bytes()) if expected else None
    if reference and reference['plan']!=hashed(plan):raise ValueError('Unrelated plan')
    lin=expected.with_name('linear_upgrade.json') if expected else None
    trees={}
    pre_tree=hashed(expected) if expected else None
    tree_file=expected.with_name('tree_upgrade.json') if expected else None
    if tree_file and tree_file.exists():
        tree=json.loads(tree_file.read_bytes())
        if pre_tree==tree['new_manifest']:
            trees=tree['changed']
            pre_tree=tree['old_manifest']
    changes={}
    if lin and lin.is_file():
        amendments=json.loads(lin.read_bytes())
        if amendments['new_manifest']==pre_tree:changes=amendments['changed']
    def variant(n,s,default,split,limits):
        if not reference:return split(s,default) if default else s
        target=reference['modules'][n]['source']
        if n in changes:
            change=changes[n]
            for limit in [0,*limits]:
                old=split(s,limit) if limit else s
                if sha(old.encode())!=change['original']:continue
                out=linear(old,change['mode'])
                if sha(out.encode())!=target:raise ValueError('Linear product mismatch '+n)
                return out
            raise ValueError('Original certificate not reconstructed '+n)
        if sha(s.encode())==target:return s
        for length in limits:
            alt=split(s,length)
            if sha(alt.encode())==target:return alt
        if split is split_unit and re.fullmatch(r'(?:Check)?Unit\d+_\d+_b\d+',n):
            for length in [0,64,32]:
                alt=sparse_unit(s,length)
                if n in trees:
                    if sha(alt.encode())!=trees[n]['original']:continue
                    from tree_dot import render as tree_render
                    alt=tree_render(alt,trees[n]['depth'])
                if sha(alt.encode())==target:return alt
        raise ValueError('No source matches the stored digest for '+n)
    out.mkdir(exist_ok=True,parents=True)
    report={}
    def lookup(n):
        f=folder/(n+'.lean')
        if f.is_file():
            rec={'source':hashed(f),'bytes':f.stat().st_size}
            ok=f.with_suffix('.ok')
            if ok.is_file():
                group=[f,f.with_suffix('.olean'),f.with_suffix('.log')]
                if ok.read_text()!=''.join(hashed(p)+'  '+p.name+'\n' for p in group):raise ValueError(n)
                if not f.with_suffix('.kernel').is_file():raise FileNotFoundError(n)
            report[n]=rec
            return True
        return False
    obj=json.loads(plan.read_bytes())
    allmods=set(obj['imports'])-{'PanelSound'}
    if len(allmods)!=len(obj['imports'])-1:raise ValueError('Unexpected duplicate')
    if only is not None:
        selected=set(only)
        if not selected or not selected<=allmods:
            raise ValueError('Unknown or empty subset of numerical imports')
        allmods=selected
    for n in sorted(allmods):lookup(n)
    missing=allmods-set(report)
    data,core,prior=[json.loads(f.read_bytes()) for f in (HERE/'templates61.json',HERE/'core61.json',
        HERE.parent/'records/integration/inverses61.json')]
    if prior['certificate_file']!=hashed(HERE/'templates61.json'):raise ValueError('Changed seed archive')
    def put(name,s):
        b=s.encode()
        dest=out/(name+'.lean')
        if dest.is_file() and dest.read_bytes()!=b:raise ValueError(name)
        if not dest.exists():dest.write_bytes(b)
        report[name]={'source':sha(b),'bytes':len(b)}
        missing.remove(name)
    for k in obj['cases']:
        r=decode(data[k])
        old=prior['results'][k]
        if any(n.startswith('Product'+k+'_') for n in missing):
            for i,t,H,X,Y,S in inputs(k,r,old):
                name=f'Product{k}_{i}_{t}'
                if name not in missing:continue
                raw=product(name,H,X,Y)
                raw=variant(name,raw,16 if len(H)*len(X)>40000 else None,split_product,[8,16])
                put(name,raw)
        if any(n.startswith(('Unit'+k+'_','CheckUnit'+k+'_')) for n in missing):
            for part,A,X in units(r,decode(core[k]),old,{'core','border'}):
                name=f'Unit{k}_{part}'
                if 'Check'+name in missing:name='Check'+name
                if name not in missing:continue
                raw=unit(name,A,X)
                limit=16 if name.startswith('Check') else 32 if len(A)>400 else None
                raw=variant(name,raw,limit,split_unit,[16,32])
                put(name,raw)
        print(k,len(missing),flush=True)
    if missing:raise ValueError(sorted(missing))
    for n in allmods:
        f=out/(n+'.lean')
        if not f.exists():f=folder/f.name
        if hashed(f)!=report[n]['source']:raise ValueError('Changed during generation '+n)
        if re.search(rb'\b(sorry|axiom|admit|native_decide|unsafe)\b',f.read_bytes()):raise ValueError(n)
    proof={'mode':'source reconstruction only','plan':hashed(plan),'verified_by_this_step':False,
           'count':len(report),'bytes':sum(v['bytes'] for v in report.values()),'modules':report}
    if reference:
        if only is None and proof!=reference:raise ValueError('Source manifest mismatch')
        if only is not None:
            for n in allmods:
                if report[n]!=reference['modules'][n]:raise ValueError('Source manifest mismatch '+n)
    (out/'number_sources.json').write_text(json.dumps(proof,sort_keys=True,indent=2)+'\n')
    print('Direct imports:',len(report),proof['bytes'],flush=True)

if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('plan','existing','out'):p.add_argument(k,type=Path)
    p.add_argument("--expected",type=Path)
    p.add_argument('--only',nargs='+',help='Regenerate selected imports with identical archived source hashes')
    a=p.parse_args()
    expand(a.plan,a.existing,a.out,a.expected,a.only)
