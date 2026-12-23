#!/usr/bin/env python3
"""Restore exact pinned research members from immutable Git archives.
No Lean execution, no repository writes. Refuses mismatched existing files.
Usage: python restore_exact.py --index VERIF.tsv.gz --target TARGET.tsv --out NEW_DIR
TARGET.tsv columns: module, sha256 (object pin), optionally source_sha256.
For P50, create TARGET.tsv from original research rows of ACTUAL-FINAL-CLOSURE.tsv.
Only verified archive-member entries are used. Unresolved targets are reported;
receipt-pinned candidates require extraction/hash checking before promotion.
"""
import argparse,csv,gzip,hashlib,io,tarfile,re,subprocess,collections,pathlib,json,concurrent.futures
a=argparse.ArgumentParser();a.add_argument('--index',required=True);a.add_argument('--target',required=True);a.add_argument('--out',required=True);a.add_argument('--archive-index');a.add_argument('--receipt-index');a.add_argument('--cache');a.add_argument('--parts-index');opts=a.parse_args()
def rows(p):
 p=pathlib.Path(p); op=gzip.open if p.suffix=='.gz' else open
 with op(p,'rt',encoding='utf8') as f:return list(csv.DictReader(f,delimiter='\t'))
def sha(b):return hashlib.sha256(b).hexdigest()
R=pathlib.Path(opts.out);R.mkdir(parents=True,exist_ok=True)
C=pathlib.Path(opts.cache) if opts.cache else R/'archives';C.mkdir(parents=True,exist_ok=True)
base='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'
idx=collections.defaultdict(list)
for x in rows(opts.index):idx[x['sha256']].append(x)
rec=collections.defaultdict(list)
if opts.receipt_index:
 for x in rows(opts.receipt_index):rec[(x['module'],x['object_sha256'])].append(x)
arcs={x['archive']:x['sha256'] for x in rows(opts.archive_index)} if opts.archive_index else {}
parts=collections.defaultdict(dict)
if opts.parts_index:
 for x in rows(opts.parts_index):parts[(x['commit'],x['archive'])][x['part']]=x['sha256']
def get(ref,rel,allow404=False):
 if not re.fullmatch('[0-9a-f]{40}',ref):raise ValueError('unfixed commit: '+ref)
 p=pathlib.PurePosixPath(rel)
 if p.is_absolute() or '..' in p.parts:raise ValueError('bad remote path')
 c=C/ref/rel;c.parent.mkdir(exist_ok=True,parents=True)
 if c.is_file():return c.read_bytes()
 tmp=c.with_name(c.name+'.tmp')
 cmd=['curl','-fLsS','--retry','1','--max-time','90',base+ref+'/'+rel,'-o',str(tmp)]
 ret=subprocess.run(cmd,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
 if ret.returncode:
  if allow404 and b'404' in ret.stderr:return None
  raise RuntimeError(rel+': '+ret.stderr.decode(errors='replace'))
 tmp.rename(c);return c.read_bytes()
def unpack(ref,arc):
 if (ref,arc) in parts:
  data=[]
  for p,h in sorted(parts[(ref,arc)].items()):
   b=get(ref,p)
   if sha(b)!=h:raise ValueError('part mismatch '+p)
   data.append(b)
  b=b''.join(data)
  if arc in arcs and sha(b)!=arcs[arc]:raise ValueError('archive mismatch '+arc)
  return b
 # Probe specifically documented split manifest spellings; use fixed commit only.
 for mn in (arc.removesuffix('.tar.gz')+'.parts.sha256',arc+'.parts.sha256'):
  mf=get(ref,mn,True)
  if mf is None:continue
  def one(line):
   h,n=line.split(maxsplit=1);n=pathlib.PurePosixPath(n).name
   part=str(pathlib.PurePosixPath(arc).parent/n)
   b=get(ref,part)
   if sha(b)!=h:raise ValueError('part mismatch '+part)
   return b
  with concurrent.futures.ThreadPoolExecutor(4) as ex:data=list(ex.map(one,mf.decode().splitlines()))
  b=b''.join(data);break
 else:b=get(ref,arc)
 if arc in arcs and sha(b)!=arcs[arc]:raise ValueError('archive mismatch '+arc)
 return b
loaded={}; restore=[];fail=[]
def extract(ref,arc,member,name,pin):
 k=(ref,arc)
 if k not in loaded:loaded[k]=unpack(ref,arc)
 with tarfile.open(fileobj=io.BytesIO(loaded[k]),mode='r:*') as tar:
  if member:
   fs=[m for m in tar.getmembers() if m.isfile() and m.name==member]
  else:
   fs=[m for m in tar.getmembers() if m.isfile() and pathlib.PurePosixPath(m.name).name==name]
  for m in fs:
   b=tar.extractfile(m).read()
   if sha(b)!=pin:continue
   out=R/'objects'/name;out.parent.mkdir(exist_ok=True)
   if out.exists() and sha(out.read_bytes())!=pin:raise ValueError('existing mismatch '+str(out))
   if not out.exists():out.write_bytes(b)
   restore.append((name,pin,ref,arc,m.name,'exact'))
   return True
 return False
for x in rows(opts.target):
 n=x['module'];pin=x.get('sha256') or x.get('object_sha256') or x.get('expected_sha256')
 if x.get('kind') and x['kind']!='research':continue
 if not pin or not re.fullmatch('[0-9a-f]{64}',pin):raise ValueError(n)
 for ext,h in [('olean',pin),('lean',x.get('source_sha256'))]:
  if not h:continue
  name=n+'.'+ext; ok=False;errors=[]
  for v in idx[h]:
   try:
    if extract(v['fixed_commit'],v['remote_archive'],v['member'],name,h):ok=True;break
   except Exception as e:errors.append(str(e))
  if not ok:
   for v in rec[(n,pin)]:
    try:
     if extract(v['fixed_commit'],v['archive'],None,name,h):ok=True;break
    except Exception as e:errors.append(str(e))
  if not ok:fail.append((name,h,' | '.join(errors) or 'no verified candidate'))
def dump(path,header,d):
 with path.open('w',encoding='utf8',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(header);w.writerows(d)
dump(R/'RESTORED.tsv',['file','sha256','commit','archive','member','status'],restore)
dump(R/'UNRESOLVED.tsv',['file','sha256','reason'],fail)
print(json.dumps({'restored':len(restore),'unresolved':len(fail)},ensure_ascii=False))
if fail:raise SystemExit(2)
