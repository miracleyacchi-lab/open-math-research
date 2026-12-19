"""Read-only Lean source triage for the published Phase 2 roots.
Reports source-header text and possible matching paths/logs; not a Lean parser or checker.
"""
import hashlib, re, subprocess, sys
from collections import defaultdict,Counter
ROOT='Friedland/Workstreams/RECT-H3'
REFS=['c47b148dbdaca0e5167b77da283095be52876767','9445f2db0e73e816ea7a2013cda402fdcaac96ba',
      '250ff5bd457571789a7a969407d3b3bed12a0b3d','d367950139538e540e52769a5f49dd9bf3ef0db7',
      '44444ad2b37ab88b1f32330e544027de08c1e8cb','32066b278cf308f941c30ba94b67afad085b5cc6']
def classify(p):
 return p.rsplit('/',1)[-1]
sources, logs, stems = defaultdict(list),defaultdict(list),defaultdict(set)
for ref in REFS:
 for raw in subprocess.check_output(['git','ls-tree','-rz',ref,'--',ROOT]).split(b'\0'):
  if not raw: continue
  meta,p=raw.decode().split('\t',1)
  _,kind,blob=meta.split()
  if kind!='blob': continue
  if p.endswith('.lean'):
   sources[blob].append((ref,p)); stems[classify(p)[:-5]].add(blob)
  elif re.search(r'\.log$',p): logs[classify(p)].append((ref,p,blob))
proc=subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def fetch(blob):
 proc.stdin.write((blob+'\n').encode());proc.stdin.flush()
 n=int(proc.stdout.readline().split()[-1]); b=proc.stdout.read(n);assert proc.stdout.read(1)==b'\n'
 return b
decl=re.compile(r'(?m)^[ \t]*(?:(?:private|protected|noncomputable|local)\s+)*(?:theorem|lemma|def|abbrev|example|axiom|opaque)\s+([^ \t:{(\[\n]+)')
goal=re.compile(r'\b(?:GridSpan|SpanAt|ComplexSpan|H3Exact|UpstreamH3|PaperRows)\b')
src_rx=re.compile(r'(?m)^[ \t]*import\s+([^\n]+)')
end_rx=re.compile(r'(?m)^[ \t]*(?:namespace |section(?:\s|$)|end(?:\s|$)|#print|theorem |lemma |private |def |abbrev )')
counts=Counter()
print('blob\tsha256\tpin\tpath\tdecl\tsource_header (NOT elaborated)\timports\tlog_candidates (NOT replay)')
for b,provs in sources.items():
 data=fetch(b); s=data.decode('utf8','replace')
 counts['blobs']+=1
 if not goal.search(s):continue
 # preserve offsets while masking nested Lean comments and string literals
 ss=list(s); i=0
 while i<len(s):
  j=i
  if s.startswith('--',i):
   j=s.find('\n',i); j=len(s) if j<0 else j
  elif s.startswith('/-',i):
   j=i+2; lev=1
   while j<len(s) and lev:
    if s.startswith('/-',j): lev+=1;j+=2
    elif s.startswith('-/',j): lev-=1;j+=2
    else:j+=1
  elif s[i]=='"':
   j=i+1
   while j<len(s):
    if s[j]=='\\':j+=2;continue
    if s[j]=='"':j+=1;break
    j+=1
   j=min(j,len(s))
  if j>i:
   ss[i:j]=[c if c=='\n' else ' ' for c in s[i:j]];i=j
  else:i+=1
 code=''.join(ss)
 is_any=False
 for m in decl.finditer(code):
  # no Lean type inference; scan depth to exclude default arguments, nat lets etc.
  depth=[]; colon=None; cut=None
  if m.group(1) in ('where','by'): continue
  for k in range(m.end(),min(len(s),m.start()+9000)):
   c=code[k]
   if not depth and code[k:k+2]==':=':
    tail=code[k+2:k+22].lstrip()
    if colon and (tail.startswith('by') or ';' not in code[k+2:k+300].split('\n')[0]):
     cut=k;break
   if c in '([{⟨':depth.append(c)
   elif c in ')]}⟩' and depth:depth.pop()
   elif not depth and c==':' and colon is None:colon=k
   if c=='\n' and not depth and k>m.end()+5 and end_rx.match(code,k+1):break
  if colon is None or cut is None: continue
  tail=code[colon:cut]
  if not goal.search(tail):continue
  counts['headers']+=1;is_any=True
  ref,p=provs[-1]; stem=classify(p)[:-5]
  mods=' '.join(src_rx.findall(code)).split()
  near=[]
  for l in (stem+'.log',stem+'.kernel.log',stem+'-replay.log'):
   near.extend(x[2][:12] for x in logs[l] if x[0]==ref and x[1].split('/')[4:6]==p.split('/')[4:6])
  if near:counts['headers with log filename candidates']+=1
  if any(len(stems[x])>1 for x in mods):counts['headers with ambiguous imported module basename']+=1
  print(b,hashlib.sha256(data).hexdigest(),ref,p,m.group(1),' '.join(s[m.start():cut].split()),' '.join(mods),','.join(sorted(set(near))),sep='\t')
 counts['blobs with headers']+=is_any
proc.stdin.close();proc.wait()
print(dict(counts),file=sys.stderr)
