"""Change evaluation of a certified packed product without changing its entries.
The statement of proof is still productCheck or check. Older proof headers and
the original arrays are recoverable from the generated text.
"""
import json,hashlib,re
from pathlib import Path
from windows import split as unit_split
from product_windows import split as product_split

def sha(b):return hashlib.sha256(b).hexdigest()
def spread(x):
    y=int(x,16)
    return hex(sum(((y>>(10*j))&1023)<<(39*j) for j in range((y.bit_length()+9)//10)))
def thin(x):
    y=int(x,16)
    return hex(sum(((y>>(39*j))&1023)<<(10*j) for j in range((y.bit_length()+38)//39)))

def arrays(t,mode):
    a,s=t.split('def x : Array Nat := (#[\n')
    raw,b=s.split('] : Array Nat).map expand\n')
    values=raw.split(',\n')
    rhs=',\n'.join(spread(n) if mode=='literal' else 'expand '+n for n in values)
    out=a+'def x : Array Nat := #[\n'+rhs+']\n'+b
    if mode in ('linear','array'):
        out=out.replace(': Array Nat := #[',': Array Nat := Array.mk [')
    return out

def render(t,mode='linear'):
    if mode not in ('linear','array','direct','literal'):raise ValueError(mode)
    ans=arrays(t,mode)
    if mode!='linear':return ans
    ans=re.sub(r'^import (?:RectRows|Window|NumericRows|ProductWindow)\n','import LinearDot\n',ans)
    if not ans.startswith('import LinearDot\n'):raise ValueError('Expected a packed check')
    def step(m):
        ty=m[1]
        parts=ty.split()
        if parts[0]=='productCheck':a='product_ok '+' '.join(parts[1:])
        elif parts[0]=='check':a='unit_ok '+' '.join(parts[1:])
        elif parts[0]=='window':a='window_ok '+' '.join(parts[1:])
        elif parts[:2]==['Interval.holds','(productRow']:
            a='part_ok '+' '.join(parts[2:]).replace(')','')
        else:raise ValueError(ty)
        return ': '+ty+' = true := LinearDot.'+a+' (by decide +kernel)'
    out,n=re.subn(r': ([^:\n]+) = true := by decide \+kernel',step,ans)
    if not n or ':= by decide +kernel' in out:raise ValueError('No transformed check')
    return out

def revert(t,mode,digest):
    s=t.replace(': Array Nat := Array.mk [',': Array Nat := #[')
    a,s=s.split('def x : Array Nat := #[\n')
    raw,b=s.split(']\n',1)
    rhs=',\n'.join(thin(n) if mode=='literal' else n.removeprefix('expand ') for n in raw.split(',\n'))
    head=a+'def x : Array Nat := (#[\n'+rhs+'] : Array Nat).map expand\n'+b.split('theorem ',1)[0]
    name=re.search(r'^namespace (.*)$',head,re.M)[1]
    typ=re.search(r'^theorem proof : (.*) = true :=',t,re.M)[1]
    product=typ.startswith('productCheck ')
    split=product_split if product else unit_split
    head=re.sub(r'^import \w+\n','import '+('RectRows' if product else 'NumericRows')+'\n',head)
    base=head+f'theorem proof : {typ} = true := by decide +kernel\n#print axioms proof\nend {name}\n'
    for limit in [0,16,32,8]:
        old=split(base,limit) if limit else base
        if sha(old.encode())==digest:
            if render(old,mode)!=t:raise ValueError('Changed output '+name)
            return old
    raise ValueError('Changed packed inputs or statement '+name)

def restore(meta,src,folders):
    prev=json.loads(src)
    if sha(src)!=meta['new_manifest']:raise ValueError('Wrong source catalog')
    if len(meta['changed'])!=meta['module_count']:raise ValueError('Change count')
    for n,v in meta['changed'].items():
        paths=[d/(n+'.lean') for d in folders if (d/(n+'.lean')).exists()]
        t=paths[0].read_bytes()
        if any(p.read_bytes()!=t for p in paths):raise ValueError('Conflicting sources '+n)
        if prev['modules'][n]!={'source':sha(t),'bytes':len(t)}:raise ValueError(n)
        old=revert(t.decode(),v['mode'],v['original']).encode()
        prev['bytes']+=len(old)-len(t)
        prev['modules'][n]={'source':sha(old),'bytes':len(old)}
    out=(json.dumps(prev,indent=2,sort_keys=True)+'\n').encode()
    if sha(out)!=meta['old_manifest']:raise ValueError('Original manifest not reproduced')
    return out
