"""Exact source-only top-level partition of existing literal receiver arrays.
No arithmetic values changed; every array component read back against the
original literal before writing the source."""
from pathlib import Path
import re,json
def top_items(t):
 assert t.startswith('#[') and t.endswith(']')
 body=t[2:-1];start=0;depth=0;out=[]
 for i,ch in enumerate(body):
  if ch=='[':depth+=1
  elif ch==']':depth-=1
  elif ch==',' and depth==0:
   out.append(body[start:i]);start=i+1
 assert depth==0;out.append(body[start:])
 assert '#['+','.join(out)+']'==t
 return out
def split(p, names):
 s=p.read_text()
 for name in names:
  pattern=r'^def '+name+r' : Array \((.+)\) := (#[^\n]+)$'
  m=re.search(pattern,s,flags=re.M);assert m,name
  t=m[2];arr=top_items(t);assert len(arr)==13
  new='def '+name+' (g : Owner) : '+m[1]+' :=\n  match g.val with\n'+''.join('  | '+str(i)+' => '+v+'\n' for i,v in enumerate(arr))+'  | _ => #[]'
  s=s[:m.start()]+new+s[m.end():]
  s=s.replace(name+'[g.val]!', '('+name+' g)')
  assert all(f'  | {i} => {v}\n' in s for i,v in enumerate(arr))
 p.write_text(s)
split(Path('FA1335ReceiverRowsData2039.lean'), ['newCountData','prefixData','rowData'])
split(Path('FA1335ReceiverRowsRecipes2039.lean'), ['pivotInvData'])
print('exact top-level per receiver partition: all 4 arrays, 13 components each')
