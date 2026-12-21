"""Preserve checked archived declarations verbatim; only split modules."""
from pathlib import Path
import hashlib
import re
import sys
source=Path(sys.argv[1])
dest=Path(sys.argv[2])
step=int(sys.argv[3])
s=source.read_text()
theorems=[m.start() for m in re.finditer(r'^theorem ',s,re.M)]
assert theorems
end=s.rindex('\nend RectangularH3.')
pre, tail=s[:theorems[0]],s[end:]
assert ('\nnamespace ' in pre) and ('\nnamespace ' not in s[theorems[0]:end])
parts=[s[x:y] for x,y in zip(theorems,theorems[1:]+[end])]
assert pre+''.join(parts)+tail==s
dest.mkdir(parents=True,exist_ok=True)
stem=source.stem
mods=[]
for j in range(0,len(parts),step):
    m=f'{stem}Part{j//step}v0005'
    payload=(f'import {mods[-1]}\n' if mods else '')+pre+''.join(parts[j:j+step])+tail
    (dest/(m+'.lean')).write_text(payload)
    mods.append(m)
(dest/(stem+'.lean')).write_text(''.join(f'import {m}\n' for m in mods))
(dest/'proof.modules').write_text('\n'.join(mods+[stem])+'\n')
assert hashlib.sha256(source.read_bytes()).hexdigest()==hashlib.sha256(s.encode()).hexdigest()
