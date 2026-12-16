import os
import pathlib,re,collections,posixpath,json,sys
base=pathlib.Path(os.environ['H3_SOURCE']).resolve()
root='Friedland/Workstreams/RECT-H3/'
paths={p.relative_to(base).as_posix():p for p in (base/root).rglob('*') if p.is_file()}
dirs=collections.defaultdict(list)
for p in paths: dirs[posixpath.dirname(p)].append(p)
byname={d.rsplit('/',1)[-1]:d for d in dirs if re.search(r'/20\d\d-\d\d-\d\d/[^/]+$',d)}
names="""complete-rectangular-h3 four-row-interpolation-and-period-extension omitted-label-and-gale-displacement five-rows-and-third-width six-row-closure seven-eight-closure nine-ten-and-core-fans eleven-hundred-and-fourth-gap twelve-sixtyfive-and-seam-atlas all-first-axes-from-25 first-gap-and-widthfree-third second-gap-and-donor-packing-limits balanced-hessian-and-third-gap fortyeight-and-hall-windows inclusive-boundary-and-narrower-box complete-short-axis-and-unbounded-ratio-three""".split()
ignores={'LEDGER.md','PROOF_TRACE.md','REGRESSION.md','SHA256SUMS'}
def take(p):
 if posixpath.basename(p) not in ignores and "/chat-research-archive/" not in p and p not in seen: q.append(p)
def take_dir(d,all=False):
 for p in dirs[d]:
  if all or posixpath.basename(p) in ('PROOF.md','DEPENDENCIES.md','REPLAY.md'): take(p)
q=collections.deque(); seen=set(); tags={}; missing=set(); refs=set(); full=[]
for n in names: take_dir(byname[n],True)
while q:
 p=q.popleft()
 if p in seen:continue
 seen.add(p)
 f=paths[p]
 if f.suffix not in ('.md','.py','.js','.mjs','.cpp','.sh'): continue
 d=posixpath.dirname(p)
 s=f.read_text(errors='replace')
 def want(t):
  if t in paths:
   take(t)
   if not t.endswith('/DEPENDENCIES.md') and t.endswith('.md'):
    dp=posixpath.join(posixpath.dirname(t),'DEPENDENCIES.md')
    if dp in paths:take(dp)
  elif t in dirs and t not in [root.rstrip('/'),root+'2026-12-15',root+'2026-12-16']:take_dir(t)
 for ref,t in re.findall(r'https://github\.com/miracleyacchi-lab/open-math-research/(?:blob|tree)/([a-zA-Z0-9_\-]+)/([^()\s>`#]+)',s):
  if ref!='main':refs.add((ref,t))
  want(t)
  if t not in paths and t not in dirs and t.startswith(root) and not t.endswith(('/2026-12-15','/2026-12-16')):missing.add((p,ref,t))
 for dest in re.findall(r'\]\(([^)\s]+)\)',s):
  if ':' in dest or dest.startswith('#'):continue
  t=posixpath.normpath(posixpath.join(d,dest.split('#',1)[0]))
  want(t)
 # Plain-text names of papers/scripts in this packet or by exact globally unique uppercase names.
 words=set(re.findall(r'(?<![\w.-])[a-zA-Z0-9_][a-zA-Z0-9_.-]*(?![\w.-])',s))
 filewords={w for w in words if '.' in w}
 for t in dirs[d]:
  n=posixpath.basename(t)
  if n in filewords or (n.endswith('.md') and n[:-3].isupper() and n[:-3] in words):take(t)
 for n in words.intersection(byname):
  if f.name=='DEPENDENCIES.md': take_dir(byname[n])
 if f.name=='REPLAY.md':
  for t in dirs[d]:
   if pathlib.Path(t).suffix not in ('.md','.log','.check'):take(t)
gdirs=sorted({posixpath.dirname(p) for p in seen},key=lambda d:(d.rsplit('/',1)[-1] not in names,names.index(d.rsplit('/',1)[-1]) if d.rsplit('/',1)[-1] in names else 999,d))
proofs=[p for d in gdirs for p in sorted(dirs[d],key=lambda p:(posixpath.basename(p)!='PROOF.md',posixpath.basename(p) in ('DEPENDENCIES.md','REPLAY.md'),p)) if p in seen and p.endswith('.md')]
assets=[p for p in seen if not p.endswith('.md')]
print('dirs',len(gdirs),'md',len(proofs),'bytes',sum(paths[p].stat().st_size for p in proofs),'assets',len(assets),'asset bytes',sum(paths[p].stat().st_size for p in assets))
print('missing',len(missing))
pathlib.Path('graph.json').write_text(json.dumps(dict(dirs=gdirs,proofs=proofs,assets=sorted(assets),missing=sorted(missing),refs=sorted(refs)),indent=2))
