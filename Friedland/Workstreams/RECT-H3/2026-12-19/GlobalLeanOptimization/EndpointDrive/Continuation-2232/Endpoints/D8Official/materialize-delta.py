#!/usr/bin/env python3
from pathlib import Path
from hashlib import file_digest
import os,shutil
B=Path(__file__).resolve().parent.parent
W=Path(__file__).resolve().parent
D=B/'h3-publish-2232/PaperD8'
out=W/'delta-regular'; out.mkdir(exist_ok=True)
def digest(p):
 with Path(p).open('rb') as f:return file_digest(f,'sha256').hexdigest()
def copy(src,dst,h):
 assert digest(src)==h,(src,'producer hash changed')
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists(): assert digest(dst)==h,(dst,'existing delta differs')
 else:
  try:os.link(src,dst)
  except OSError:shutil.copyfile(src,dst)
 assert not dst.is_symlink() and digest(dst)==h
 return h
def emit(rows,n,src,h):
 dst=out/(n.replace('.','/')+'.olean')
 rows.append((n,str(src),copy(src,dst,h)))
 for suffix in ['.private','.server']:
  x=Path(str(src)+suffix)
  if x.is_file(): rows.append((n+suffix,str(x),copy(x,Path(str(dst)+suffix),digest(x))))
rows=[]
for line in (W/'STATIC-PATH-AUDIT.tsv').read_text().splitlines():
 t=line.split('\t')
 if t[0]=='D8_NAME_CONFLICT_UNRESOLVED': assert t[1]=='Coverage',t
 if t[0]=='D8_ADDITIVE_OBJECT':
  assert t[1]!='Coverage',t
  emit(rows,t[1],Path(t[2]),t[3])
def add_final(n):
 receipt=D/'log'/(n+'.accepted')
 obs={}
 for l in receipt.read_text().splitlines():
  h,f=l.split(None,1);assert digest(D/f)==h,(receipt,f);obs[f]=h
 fname='obj/'+n+'.olean'
 emit(rows,n,D/fname,obs[fname])
if '--final' in __import__('sys').argv:
 for name in ['D8Blocks2232','D8Plateau2232']:
  add_final(name)
(W/'DELTA-REGULAR.tsv').write_text(''.join('\t'.join(x)+'\n' for x in rows))
print(len(rows),'regular-object or companion records; Coverage not copied')
