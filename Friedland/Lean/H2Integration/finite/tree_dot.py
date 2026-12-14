"""Combine the sparse interval test with sequential access to the right operand."""
from linear_dot import arrays,sha
import json,re

def render(s,depth):
    if not s.startswith("import SparseDot\n") or not 0<=depth<=14:
        raise ValueError('Expected the sparse proof and a bounded depth')
    t=arrays(s,'array').replace('import SparseDot\n','import TreeDot\n',1)
    t,n=re.subn(r'Sparse\.(part_ok|check_ok) ',lambda m:f'TreeDot.{m[1]} {depth} ',t)
    if n==0:raise ValueError('Missing sparse leaves')
    return t

def revert(t,depth):
    a,s=t.replace(': Array Nat := Array.mk [',': Array Nat := #[').split('def x : Array Nat := #[\n')
    raw,b=s.split(']\n',1)
    rhs=',\n'.join(n.removeprefix('expand ') for n in raw.split(',\n'))
    old=a+'def x : Array Nat := (#[\n'+rhs+'] : Array Nat).map expand\n'+b
    old=old.replace('import TreeDot\n','import SparseDot\n',1)
    old=re.sub(r'TreeDot\.(part_ok|check_ok) '+str(depth)+r' ',lambda m:'Sparse.'+m[1]+' ',old)
    if render(old,depth)!=t:raise ValueError('Tree proof does not reproduce')
    return old

def restore(meta,src,dirs):
    doc=json.loads(src)
    if sha(src)!=meta['new_manifest'] or len(meta['changed'])!=meta['module_count']:
        raise ValueError('Wrong tree manifest')
    for n,r in meta['changed'].items():
        paths=[d/(n+'.lean') for d in dirs if (d/(n+'.lean')).is_file()]
        data=paths[0].read_bytes()
        if any(p.read_bytes()!=data for p in paths):raise ValueError(n)
        if doc['modules'][n]!={'source':sha(data),'bytes':len(data)}:raise ValueError(n)
        b=revert(data.decode(),r['depth']).encode()
        if r['original']!=sha(b):raise ValueError('Original interval product '+n)
        doc['modules'][n]={'source':sha(b),'bytes':len(b)}
        doc['bytes']+=len(b)-len(data)
    out=(json.dumps(doc,indent=2,sort_keys=True)+'\n').encode()
    if sha(out)!=meta['old_manifest']:raise ValueError('Cannot reproduce previous manifest')
    return out
