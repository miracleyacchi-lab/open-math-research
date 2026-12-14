"""Expand the entire compact square argument for source/size inspection.
This file never issues verification receipts. Use group_cases.py for replay.
"""
from pathlib import Path
from group_cases import ANCHOR,BASE,bundle,grouped,formats,check_table,separate,endpoint
from emit_rows import sha
import json,argparse,re

def write(d,name,s):
    p=d/name
    if p.exists():
        if p.read_text()!=s:raise FileExistsError(name)
    else:p.write_text(s)
    return {'source':sha(s.encode()),'bytes':len(s.encode())}

def emit(d,w,out):
    keys,table=formats()
    check_table(d,table)
    out.mkdir(parents=True,exist_ok=True)
    anchor=bundle(d,ANCHOR,w)
    if (d/(BASE+'.lean')).exists() and (d/(BASE+'.lean')).read_text()!=anchor:
        raise ValueError('Changed anchor')
    dep,first=separate(anchor)
    bodies=[first]
    index={'mode':'source expansion only','kernel_checked':False,'inputs':{},'cases':{}}
    for i,k in enumerate(keys):
        raw=anchor if k==ANCHOR else grouped(d,w,[k])
        imports,s=separate(raw)
        if k!=ANCHOR:
            bodies.append(s)
            dep.extend(n for n in imports if n!=BASE and n not in dep)
        if re.findall(r'^theorem verified_(\d+_\d+) : compactCheck (\d+) :=',s,re.M)!=[(k,str(i))]:
            raise ValueError('Expected one closed theorem for '+k)
        row=write(out,(BASE if k==ANCHOR else 'SeedGroup'+str(i))+'.lean',raw)
        row.update(index=i,parameters=list(table[i]),imports=imports)
        index['cases'][k]=row
        print(i,k,row['bytes'],flush=True)
    closing=endpoint(keys)
    finish=closing[closing.index('namespace '):closing.index('theorem verified_')]
    finish+=closing[closing.index('theorem all_cases'):]
    if re.findall(r'· exact verified_(\d+_\d+)',finish)!=keys:raise ValueError('Coverage')
    names=[BASE if k==ANCHOR else 'SeedGroup'+str(i) for i,k in enumerate(keys)]
    close=''.join('import '+n+'\n' for n in names)+finish
    write(out,'SquareAssembly.lean',close)
    final=''.join('import '+n+'\n' for n in dep)+''.join(bodies)+finish
    if re.search(r'\b(sorry|axiom|native_decide|admit|unsafe)\b',final):
        raise ValueError('Incomplete or untrusted declaration')
    index['combined']=write(out,'SquareAfterPanel.lean',final)
    index['imports']=dep
    index['inputs']={m:sha((d/(m+'.lean')).read_bytes()) for m in
        ('Square61','PanelSound','SeedClosing','SeedRecord','WeightProof')}
    index['numeric_tables']={n:sha((w/n).read_bytes()) for n in ('Scatter.json','Restrict.json')}
    write(out,'seed_sources.json',json.dumps(index,indent=2)+'\n')
    print('Source only',index['combined'])

if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ('project','numbers','out'):ap.add_argument(k,type=Path)
    a=ap.parse_args()
    emit(a.project,a.numbers,a.out)
