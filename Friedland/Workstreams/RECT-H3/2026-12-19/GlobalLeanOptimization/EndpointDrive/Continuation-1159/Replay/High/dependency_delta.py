"""Static Mathlib source-import closure of the two replaceable leaves.
Only on-disk olean bytes, not RSS, and not the actual whole H3 closure.
"""
from pathlib import Path
import re
import sys
root=Path(sys.argv[1])
old,new=map(Path,sys.argv[2:4])
search=[p for p in (root/'.lake/packages').iterdir() if p.is_dir()]
tok=re.compile(r'/-|-/|--[^\n]*|(?:public\s+|private\s+|meta\s+)*import(?:\s+all)?\s+([\w.]+)|\bprelude\b|\bmodule\b|[^\s]+')
def scan(file):
    out=[]
    comments=0
    for match in tok.finditer(file.read_text()):
        t=match[0]
        if t=='/-': comments+=1
        elif t=='-/': comments-=1
        elif comments or t.startswith('--'): continue
        elif match[1]: out.append(match[1])
        elif t in ('module','prelude'): continue
        else: break
    return out
def close(f):
    found={}
    todo=scan(f)
    missing=set()
    while todo:
        m=todo.pop()
        if m in found or m in missing: continue
        q=Path(*m.split('.'))
        src=next((p/q.with_suffix('.lean') for p in search if (p/q.with_suffix('.lean')).is_file()),None)
        if src is None:
            missing.add(m)
            continue
        p=next(p for p in search if (p/q.with_suffix('.lean'))==src)
        ob=p/'.lake/build/lib/lean'/q.with_suffix('.olean')
        found[m]=ob.stat().st_size if ob.is_file() else 0
        todo.extend(scan(src))
    return found,missing
a,am=close(old); b,bm=close(new)
for name,obj in [('old',a),('candidate',b),('old-only',{m:a[m] for m in a.keys()-b}),('candidate-only',{m:b[m] for m in b.keys()-a})]:
    print(name,len(obj),sum(obj.values()),'raw olean bytes')
    if '-only' in name:
        for k in sorted(obj): print(k,obj[k])
print('unresolved (nonpackage, e.g. Lean core):',sorted(am|bm))
