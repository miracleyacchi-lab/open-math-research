import os
import pathlib,re,collections,posixpath,json,zipfile,hashlib
base=pathlib.Path(os.environ['H3_SOURCE']).resolve()
g=json.load(open('graph.json'))
D={d:f'ap{j+1:03}' for j,d in enumerate(g['dirs'])}
P={p:f'src{j+1:04}' for j,p in enumerate(g['proofs'])}
A=set(g['assets'])
Q=collections.defaultdict(list)
for p in P:Q[posixpath.dirname(p)].append(p)
dst=pathlib.Path('renderall');dst.mkdir(exist_ok=True)
m=['# Reading map {#reading-map}',
'''This appendix reproduces the archived component arguments of the assembled proof in Part I. The first sixteen packets follow the order of use in the theorem; the subsequent packets provide inherited lemmas and reproductions. Individual source headings and local numbering are retained. Inherited packets can mention open problems or exploratory arguments; these remarks are not hypotheses of the assembled theorem. Use the exact cited statements, not a stronger interpretation of a packet title.

For a case of the main theorem, start from the relevant row of the Part I partition and follow the matching packet below. PDF bookmarks identify packets; file headings identify the individual mathematical proofs. The **Files / Attachments panel** contains an exact reproducibility archive, with the original Markdown, executable sources, data and proof outputs. No repository access is needed to read the component arguments or retrieve those files. Where reproducing a finite certificate is desired, read the packet's `REPLAY.md` and run the listed commands from its directory. The coverage checks are not rank checks. An auxiliary differential rank check is not an ambient tensor rank check.

Each packet below is identified by its dated repository directory. The archive preserves those directory names. Exact source bytes are authoritative if line wrapping or typesetting changes the presentation.''']
for d in g['dirs'][:16]:m.append(f"- [{d.split('/')[-1]}](#{D[d]})")
for d in g['dirs']:
 m.extend((f"# {d.split('/')[-1]} {{#{D[d]}}}",f"Archive date: {d.split('/')[-2]}."))
 for p in Q[d]:
  s=(base/p).read_text(errors='strict')
  def link(mt):
   caption,u=mt.groups()
   cleaned=u.split('#',1)[0]
   gh=re.match(r'https://github\.com/miracleyacchi-lab/open-math-research/(?:blob|tree)/[^/]+/(.*)',cleaned)
   if gh:target=gh[1].rstrip('/')
   elif cleaned and not re.match(r'^[a-zA-Z]+:',cleaned):target=posixpath.normpath(posixpath.join(d,cleaned))
   else:return mt[0]
   if target in P:return f'[{caption}](#{P[target]})'
   if target in D:return f'[{caption}](#{D[target]})'
   if target in A:return f'{caption} (in the PDF attachment)'
   return mt[0]
  s=re.sub(r'\[([^\]\n]+)\]\(([^\s)]+)\)',link,s)
  # Demote original section hierarchy: packet > source file > local sections.
  fenced=False; out=[]
  for line in s.splitlines():
   if re.match(r'^\s*(?:```|~~~)',line):
    if not fenced: out.append('')
    out.append(line)
    if fenced: out.append('')
    fenced=not fenced
    continue
   if not fenced and (match:=re.match(r'^(#{1,6})(\s+.*)$',line)):line='#'*min(6,len(match[1])+2)+match[2]
   if not fenced:
    line=re.sub(r'[\u0000-\u0008\u000b-\u001f]','',line)
   out.append(line)
  m.append(f"## {posixpath.basename(p).replace('_',' ')} {{#{P[p]}}}\n\n"+'\n'.join(out))
m.extend(("# Four-row ordinary-capacity supplement {#four-endpoint}",pathlib.Path('FOUR_ORDINARY.md').read_text()))
(dst/'appendix.md').write_text('\n\n'.join(m))
manifest=[]
with zipfile.ZipFile(dst/'RECT-H3-replay.zip','w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 # Include every verification dependency and per-packet manifest for selected
 # journal directories, even if a program names a file dynamically.
 exact=set(P)|A
 for d in g['dirs']:
  exact.update(p.relative_to(base).as_posix() for p in (base/d).iterdir() if p.is_file())
 # Retain the navigation index as provenance, not as a proof dependency.
 exact.add('Friedland/Workstreams/RECT-H3/PROOF_TRACE.md')
 for p in sorted(exact):
  b=(base/p).read_bytes();z.writestr(p,b)
  manifest.append(f'{hashlib.sha256(b).hexdigest()}  {p}')
 z.writestr('FOUR_ORDINARY.md',pathlib.Path('FOUR_ORDINARY.md').read_bytes())
 z.writestr('SHA256SUMS','\n'.join(manifest)+'\n')
