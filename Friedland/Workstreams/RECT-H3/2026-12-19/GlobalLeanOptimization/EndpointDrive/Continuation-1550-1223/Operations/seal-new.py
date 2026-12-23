import collections,csv,hashlib,json,pathlib,subprocess,sys
r=pathlib.Path.cwd();d=r/'h3-publish-1550-1223';q=r/'h3-dispatch-2159'
def build():subprocess.run([sys.executable,str(d/'build-receipt-index.py')],check=True,stdout=sys.stderr)
build()
known={x['module'] for x in csv.DictReader((d/'METRICS.tsv').open(),delimiter='\t')}
pending=collections.defaultdict(list)
for l in (q/'events.jsonl').read_text().splitlines()[int((r/'h3-root-1550/BASE-EVENT-COUNT').read_text()):]:
 e=json.loads(l)
 if (e['status']=='accepted' or (e['status']=='already-accepted' and e['id'].endswith(('S3-CarryKOnly','S3-OriginalBothKOnly','S5-AtlasKOnly','RefinedKOnly','P50RecoveryKOnly')))) and 'fresh-selection' not in e['id'] and e['module'] not in known:
  if e['module'] not in pending[e['lane']]:pending[e['lane']].append(e['module'])
cat={'root':'Relink','early':'Relink','spine':'Recovery','minor':'Central','roster':'Central','local':'G9','alloc':'G9','centered':'Relink'}
for lane,mods in sorted(pending.items()):
 for k in range(0,len(mods),3):
  ns=mods[k:k+3]
  if len(ns)<3 and '--flush' not in sys.argv:continue
  n=f'{lane}-{1+len(list((d/"Seals").glob(f"{lane}-*.tar.gz"))):02}'
  subprocess.run([sys.executable,str(d/'Operations/make-seal.py'),n,*ns],check=True,stdout=sys.stderr)
  f=d/'Seals'/f'{n}.tar.gz';ix=d/'Seals'/f'{n}.parts.sha256';chunks=[]
  b=f.read_bytes()
  for j in range(0,len(b),230000):
   p=pathlib.Path(str(f)+f'.part-{j//230000:03}');p.write_bytes(b[j:j+230000]);rel=p.relative_to(d).as_posix()
   chunks.append(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {rel}');print(rel)
  ix.write_text('\n'.join(chunks)+'\n');print(ix.relative_to(d).as_posix())
  for m in ns: print(f'Verified/{cat[lane]}/{m}.lean')
build()
