from collections import defaultdict, deque
from pathlib import Path, PurePosixPath as PP
from hashlib import sha256
import json, re, subprocess, sys, posixpath, os
home=Path(__file__).parent
repo=Path(os.environ.get('H3_CHECKOUT','.')).resolve()
ref="8b14b5d0642130d18c86c60b248c8e7b69089b52"
old="406860f29b06ae98dba887dbedf753496ea0803d"
base='Friedland/Workstreams/RECT-H3'
extras=[
 ('116b9c3815171b47dbf113d1e56a8a088a9d7eb4','Friedland/Research/2026-12-09/path-forest-rectangular'),
 ('621c4c378b9223bc8cee5d6d665a98631c12238d','Friedland/Research/2026-12-05/greedy-basis-conditioned-incidence'),
]
extra_index={}
for pin,folder in extras:
 extra_index[pin]=folder
integrated=base+'/2026-12-17/PaperProofFromH3-Integrated'
env=dict(os.environ,GIT_NO_LAZY_FETCH='1')
g=lambda *z:subprocess.check_output(['git','-C',str(repo),*z],env=env,stderr=subprocess.DEVNULL)
urlpat=re.compile(r'https://github\.com/miracleyacchi-lab/open-math-research/(blob|tree)/([\dabcdef]{7,40})/([^\s)\]>#]+)(#[^\s)\]>]*)?')
named=re.compile(r'(?<![\w.-])([\w.-]+\.(?:md|py|mjs|js|cpp|c|json|tsv|csv|log|txt))(?![\w.-])',re.I)
local=re.compile(r'\]\(([^\s)]+)\)')
exts={'.md','.py','.mjs','.js','.cpp','.c','.json','.csv','.tsv','.log','.txt'}
cache={}
byname={}
byp={}
allat={}
def index(commit):
 if commit in cache: return cache[commit]
 f=home/('idx-'+commit)
 if not f.exists():
  try: f.write_bytes(g('ls-tree','-r',commit,'--',base,*([extra_index[commit]] if commit in extra_index else [])))
  except subprocess.CalledProcessError: f.write_bytes(b'')
 m={}
 for row in (f.read_text() if commit not in extra_index else g('ls-tree','-r',commit,'--',base,extra_index[commit]).decode()).splitlines():
  tag,p=row.split('\t',1)
  m[p]=tag.split()[2]
 cache[commit]=m
 byname[commit]=defaultdict(list)
 for p in m: byname[commit][PP(p).name].append(p)
 return m
full={}
for line in g('ls-tree','-r',ref,'--',base).decode().splitlines():
 a,b=line.split('\t',1);full[b]=a.split()[2]
cache[ref]=full
byname[ref]=defaultdict(list)
for p in full: byname[ref][PP(p).name].append(p)
objects=home/'objects';objects.mkdir(exist_ok=True)
def read_many(entries):
 absent=[]
 order=[]
 for c,p in entries:
  m=index(c)
  if p in m and not (objects/m[p]).exists() and m[p] not in order: order.append(m[p])
 if order:
  r=subprocess.run(['git','-C',str(repo),'cat-file','--batch'],input=('\n'.join(order)+'\n').encode(),stdout=subprocess.PIPE,env=env,stderr=subprocess.DEVNULL,check=True).stdout
  start=0
  for expect in order:
   end=r.index(b'\n',start); tokens=r[start:end].decode().split();start=end+1
   assert tokens[0]==expect,(tokens,expect)
   if tokens[-1]=='missing': absent.append(expect);continue
   assert tokens[1]=='blob'
   n=int(tokens[2]); (objects/expect).write_bytes(r[start:start+n]); start+=n+1
 return absent
def get(c,p):
 oid=index(c).get(p)
 if not oid or not (objects/oid).exists(): return ''
 return (objects/oid).read_text(errors='replace')
def valid(p):return (p.startswith(base+'/') or any(p.startswith(x+'/') for _,x in extras)) and not any('/'+x+'/' in p for x in ('Lean','lean','.lake')) and (PP(p).suffix in exts or PP(p).name=='SHA256SUMS')
def normalize(c,p):
 if p in index(c): return(c,p)
 if p in full:return(ref,p)
def directory(c,p, broad=False):
 m=index(c) or full
 prefix=p.rstrip('/')+'/'
 return [(c if q in index(c) else ref,q) for q in m if q.startswith(prefix) and valid(q) and (broad or '/' not in q[len(prefix):])]
core=[(ref,integrated+'/'+p) for p in ['Main/PROOF.ja.md','Early/EARLY.md','Axes/PROOF.md','Third/ROW3.md','Axes13To24/PROOF.ja.md','Axes25To47/DISPATCH.ja.md','Large/PROOF.md','Main/STATUS.ja.md']]
roots=list(core)
for c,p in extras: roots.extend(directory(c,p))
roots += [(old,base+'/2026-12-16/complete-rectangular-h3/'+p) for p in ['PROOF.md','DEPENDENCIES.md']]
# Include the auditable new paper as well as the necessary frozen routes.
roots += [(ref,p) for p in full if '/2026-12-17/PaperProofFromH3-Integrated/' in p and p.endswith('.md')]
roots=list(dict.fromkeys(roots))
seen={}
edges={}
unresolved=set()
missing=set()
known_by_title={}
front=roots
canonical={}
aliases={}
for wave in range(32):
 front=[z for z in dict.fromkeys(front) if z not in seen]
 if not front: break
 absent=read_many(front)
 if absent:
  # Batch hydration if needed. GitHub supports requests by reachable object IDs.
  q=subprocess.run(['git','-C',str(repo),'fetch','--no-tags','--no-write-fetch-head','--no-auto-maintenance','origin','--stdin'],input=('\n'.join(absent)+'\n').encode(),stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,timeout=120)
  absent=read_many(front)
 missing.update(absent)
 nxt=[]
 for c,p in front:
  oid=index(c).get(p)
  if not oid or not (objects/oid).exists():continue
  seen[(c,p)]=oid
  if (p,oid) in canonical:
   aliases[(c,p)]=canonical[(p,oid)]
   continue
  canonical[(p,oid)]=(c,p)
  if not p.endswith('.md'):continue
  if PP(p).name.lower() in ('proof_trace.md','ledger.md','research_ledger.md','agents.md','archive.md'):continue
  s=get(c,p); parent=posixpath.dirname(p)
  def edge(z,raw):
   if z and valid(z[1]):
    edges.setdefault((c,p),{})[raw]=z
    nxt.append(z)
  # Preferred local copies preserve the selected source version.
  edge(normalize(c,parent+'/DEPENDENCIES.md'),'[same-directory dependency index]')
  # Supplement evidence where it exists; top-level names only, avoid bulk historical traces.
  if p.endswith('.md') and (p.endswith('/PROOF.md') or 'complete-rectangular-h3/' in p or '/ProofTrace/' in p):
   for fn in ('REPLAY.md','DEPENDENCIES.md','THEOREMS.json','SHA256SUMS'):
    edge(normalize(c,parent+'/'+fn),'[companion '+fn+']')
  used=[]
  for m in urlpat.finditer(s):
   kind,commit,loc,frag=m.groups()
   loc=loc.rstrip('.,;:')
   if not (loc.startswith(base+'/') or any(loc.startswith(z+'/') for _,z in extras)) or PP(loc).name.lower() in ('proof_trace.md','ledger.md','agents.md'): continue
   used.append(commit)
   if kind=='tree':
    found=[z for z in directory(commit,loc) if z[1].endswith('/PROOF.md') or z[1].endswith('/README.md') or z[1].endswith('/DEPENDENCIES.md')]
    if not found:unresolved.add(('explicit tree',c,p,m.group(0)))
    for i,z in enumerate(found):edge(z,m.group(0) if i==0 else m.group(0)+str(i))
   elif valid(loc):
    z=normalize(commit,loc)
    if not z:unresolved.add(('explicit pinned',c,p,m.group(0)))
    edge(z,m.group(0))
  for href in local.findall(s):
   if '://' in href or href.startswith('#'):continue
   stem=href.split('#',1)[0]
   loc=posixpath.normpath(posixpath.join(parent,stem))
   if valid(loc) and PP(loc).name.lower() not in ('proof_trace.md','ledger.md','agents.md'):
    z=normalize(c,loc)
    if not z:unresolved.add(('explicit relative',c,p,href))
    edge(z,href)
  if p.endswith('.md'):
   # Explicit dated paths in plain-text citations.
   for hit in re.findall(r'(?:2026-12-\d\d/)[\w./-]+\.(?:md|py|mjs|js|cpp|json|log|tsv|txt)\b',s):
    z=next((v for pin in (c,*used,ref) if (v:=normalize(pin,base+'/'+hit))),None)
    edge(z,hit)
   for fn in set(named.findall(s)):
    if fn in ('PROOF.md','README.md','LEDGER.md','DEPENDENCIES.md','REPLAY.md','SHA256SUMS'): continue
    # An existing same-directory file wins; names found in separate versions only if unique by path.
    z=normalize(c,parent+'/'+fn)
    if not z:
     choices=[q for q in byname[ref].get(fn,[]) if valid(q)] if PP(fn).suffix=='.md' else []
     if len(choices)==1 and (PP(fn).suffix=='.md' or not any('/2026-12-17/Lean' in x for x in choices)):
      z=next((v for pin in used if (v:=normalize(pin,choices[0])) and v[0]==pin),None) or normalize(c,choices[0])
    edge(z,fn)
 front=nxt
 print('wave',wave,'docs',sum(p.endswith('.md') for c,p in seen),'files',len(seen),'front',len(set(nxt)),'missing',len(missing),flush=True)
data={'ref':ref,'base':base,'core':[list(x) for x in core],'entries':[{'pin':c,'path':p,'oid':oid} for (c,p),oid in seen.items()], 'edges':[[c,p,x,d,q] for (c,p),dct in edges.items() for x,(d,q) in dct.items()], 'unresolved':sorted(unresolved),'missing':sorted(missing),'aliases':[[c,p,d,q] for (c,p),(d,q) in aliases.items()]}
(home/'graph-final.json').write_text(json.dumps(data,ensure_ascii=False))
