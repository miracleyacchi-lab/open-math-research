"""Reconstruct both old and new proof bodies with precisely the same A and X."""
import argparse,hashlib,json,re
from pathlib import Path
from sparse_dot import render
from windows import split

def sha(b):return hashlib.sha256(b).hexdigest()
def run(catalog,dirs):
    meta=json.loads((catalog/'sparse_upgrade.json').read_bytes())
    src=(catalog/'number_sources.json').read_bytes()
    path=catalog/"tree_upgrade.json"
    trees={}
    if path.exists():
        from tree_dot import restore as restore_tree,revert
        tree_meta=json.loads(path.read_bytes())
        src=restore_tree(tree_meta,src,dirs)
        trees=tree_meta['changed']
        print("Restored separate interval statements for",len(trees),"modules")
    path=catalog/"linear_upgrade.json"
    if path.exists():
        from linear_dot import restore
        lin=json.loads(path.read_bytes())
        src=restore(lin,src,dirs)
        print("Restored preceding packed proof sources for",lin["module_count"],"modules")
    if sha(src)!=meta['new_manifest']:raise ValueError('Manifest changed')
    old=json.loads(src)
    entries=meta['changed']
    if len(entries)!=meta['module_count']:raise ValueError('Missing changes')
    count=nonzero=0
    for n,record in entries.items():
        if not re.fullmatch(r'(?:Check)?Unit\d+_\d+_b\d+',n):raise ValueError(n)
        paths=[d/(n+'.lean') for d in dirs if (d/(n+'.lean')).exists()]
        new=paths[0].read_bytes()
        if any(p.read_bytes()!=new for p in paths):raise ValueError('Conflicting sources '+n)
        if n in trees:new=revert(new.decode(),trees[n]['depth']).encode()
        if old['modules'][n]!={'source':sha(new),'bytes':len(new)}:raise ValueError(n)
        head=new.decode().split('theorem ',1)[0].replace('import SparseDot\n','import NumericRows\n',1)
        m=record['size']
        rows=head.split('def a : Array Nat := #[',1)[1].split(']',1)[0].split(',')
        if len(rows)!=m:raise ValueError(n)
        for row in rows:
            v=int(row,0)
            while v:
                nonzero+=int((v&1023)!=0)
                v>>=10
        count+=m*m
        base=(head+f'theorem proof : check {m} a x = true := by decide +kernel\n'
              f'#print axioms proof\nend Friedland.Word.Numeric.{n}\n')
        if render(base,record['window']).encode()!=new:raise ValueError('New proof body '+n)
        found=next((s for s in [base,split(base,16),split(base,32)]
                    if sha(s.encode())==record['original']),None)
        if not found:raise ValueError('Original proof body '+n)
        old['bytes']+=len(found.encode())-len(new)
        old['modules'][n]={'source':record['original'],'bytes':len(found.encode())}
    if sha((json.dumps(old,indent=2,sort_keys=True)+'\n').encode())!=meta['old_manifest']:
        raise ValueError('Original manifest not reproduced')
    print('Restored both source manifests.',len(entries),'identical input pairs,',nonzero,'nonzero entries out of',count)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('catalog',type=Path)
    p.add_argument('folders',nargs='+',type=Path)
    a=p.parse_args()
    run(a.catalog,a.folders)
